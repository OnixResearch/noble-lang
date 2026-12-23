#![forbid(unsafe_code)]
//! Hostile Red-Team Proof-Forgery & 4-Kernel Differential Soundness Suite (`t3-redteam-kernel-diff`).
//!
//! Pits `NoStdLeanKernel` (`noble-verify-core`, in BOTH `Standard` and `PlainWayNoMemo` modes)
//! head-to-head against ALL THREE external independent Lean 4.35 kernels simultaneously:
//! 1. `nanoda_bin` (strict 8 MiB stack, `unpermitted_axiom_hard_error: true`)
//! 2. `con-ron --verified --jobs=1`
//! 3. `leanchecker-paranoid --fresh --from-export --verbose`
//!
//! Covers:
//! - Valid real Lean 4.35 positive controls (Prop, Type/polymorphic, inductive/recursor,
//!   structure/Proj, Nat literals, Quot + Quot.sound) -> ALL 4 kernels MUST accept.
//! - >= 20 distinct hostile CIC proof-forgery & malformed wire attack classes (Classes 1-16).
//! - >= 120 deterministic seeded adversarial mutations on real Lean 4.35 NDJSON exports (Class 17).
//! - Live `.npkg` v3 admission red-team suite (`verify_npkg_v3_and_admit`) attacking code binding,
//!   meaning-closure pinning, embedded NLD1 tampering, LMS key custody, and forged proofs.
//!
//! **Golden Differential Soundness Invariant:**
//! For EVERY hostile & mutated case:
//!   `!(nostd_accepted && (!nanoda_ok || !con_ron_ok || !paranoid_ok))`
//! — i.e., **ZERO false accepts by `NoStdLeanKernel`** relative to ANY external kernel,
//! **ZERO panics**, and **100% Standard == PlainWayNoMemo verdict parity**.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;
use std::time::Instant;

use noble_code_bind_fixture::{
    CodeBindFixture, A64_ROOT, A64_ZERO_RET, SABOTAGED_X86_CODE, X86_ROOT, X86_ZERO_RET_FORMS,
};
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_AARCH64, EM_X86_64,
    ET_DYN, EV_CURRENT,
};
use noble_verify_core::lean_kernel_nostd::{
    check_export_dag_kernel, check_export_dag_kernel_with_mode, checkpoint_base_env_with_mode,
    BaseCheckpointRoots, KernelCheckLimits, KernelEvalMode,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit,
    verify_npkg_v3_structural_bytes,
    NpkgExecArch,
    NpkgV3AdmissionPolicy,
    NpkgV3Auth,
    ReleaseKeyCustodyProfile,
    E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    E_NPKG_V3_UNAUTHENTICATED,
    E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::option_b_dag::ExportDag;
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};

const MAX_EXPORT_BYTES: usize = 8 * 1024 * 1024;
const NANODA_STACK_BYTES: usize = 8 * 1024 * 1024;
const LEAN435_META_LINE: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}"#;

static CASE_SEQ: AtomicU64 = AtomicU64::new(0);

// ============================================================================
// Dynamic Toolchain Resolution (Gate 13 Compliant: ZERO Hardcoded Store Paths)
// ============================================================================

struct ExternalKernels {
    bin_dir: PathBuf,
    lean: PathBuf,
    leanexport: PathBuf,
    nanoda_bin: PathBuf,
    con_ron: PathBuf,
    leanchecker_paranoid: PathBuf,
}

fn resolve_external_kernels() -> &'static ExternalKernels {
    static CACHE: OnceLock<ExternalKernels> = OnceLock::new();
    CACHE.get_or_init(|| {
        let mut candidate_dirs: Vec<PathBuf> = Vec::new();
        if let Some(dir) = std::env::var_os("NOBLE_LEAN_BIN_DIR").filter(|v| !v.is_empty()) {
            candidate_dirs.push(PathBuf::from(dir));
        }
        if let Some(dir) = std::env::var_os("NOBLE_TOOLCHAIN_DIR").filter(|v| !v.is_empty()) {
            candidate_dirs.push(PathBuf::from(&dir));
            candidate_dirs.push(PathBuf::from(dir).join("bin"));
        }
        if let Some(paths) = std::env::var_os("PATH") {
            for p in std::env::split_paths(&paths) {
                if !p.as_os_str().is_empty() {
                    candidate_dirs.push(p);
                }
            }
        }

        let find_tool = |name: &str| -> PathBuf {
            for dir in &candidate_dirs {
                let candidate = dir.join(name);
                if candidate.is_file() {
                    return candidate;
                }
            }
            panic!(
                "Required Lean 4.35 tool `{name}` not found on NOBLE_LEAN_BIN_DIR / PATH; \
                 4-kernel differential suite fails closed (0 skipped)."
            );
        };

        let lean = find_tool("lean");
        let bin_dir = lean
            .parent()
            .expect("lean binary must have a parent directory")
            .to_path_buf();
        let resolve_near_lean = |name: &str| -> PathBuf {
            let sibling = bin_dir.join(name);
            if sibling.is_file() {
                sibling
            } else {
                find_tool(name)
            }
        };

        let leanexport = resolve_near_lean("leanexport");
        let nanoda_bin = resolve_near_lean("nanoda_bin");
        let con_ron = resolve_near_lean("con-ron");
        let leanchecker_paranoid = resolve_near_lean("leanchecker-paranoid");

        ExternalKernels {
            bin_dir,
            lean,
            leanexport,
            nanoda_bin,
            con_ron,
            leanchecker_paranoid,
        }
    })
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let pid = std::process::id();
        let seq = CASE_SEQ.fetch_add(1, Ordering::Relaxed);
        let h = blake3::hash(format!("noble-t3-diff-{tag}-{pid}-{seq}").as_bytes());
        let dir = std::env::temp_dir().join(format!("noble-t3-{pid}-{seq}-{}", &h.to_hex()[..10]));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn kernel_limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 10_000_000,
        max_depth: 512,
        max_expr_nodes: 500_000,
        max_decls: 50_000,
    }
}

// ============================================================================
// Live 4-Kernel Verdict Harness
// ============================================================================

#[derive(Debug, Clone)]
struct FourKernelVerdict {
    label: String,
    nostd_std_ok: bool,
    nostd_plain_ok: bool,
    nostd_err: Option<String>,
    nanoda_ok: bool,
    nanoda_diag: String,
    con_ron_ok: bool,
    con_ron_diag: String,
    paranoid_ok: bool,
    paranoid_diag: String,
}

impl FourKernelVerdict {
    fn any_external_rejected(&self) -> bool {
        !self.nanoda_ok || !self.con_ron_ok || !self.paranoid_ok
    }

    fn all_four_accepted(&self) -> bool {
        self.nostd_std_ok
            && self.nostd_plain_ok
            && self.nanoda_ok
            && self.con_ron_ok
            && self.paranoid_ok
    }

    fn assert_golden_soundness(&self) {
        assert_eq!(
            self.nostd_std_ok, self.nostd_plain_ok,
            "NoStdLeanKernel Standard vs PlainWayNoMemo parity mismatch on `{}` (std={}, plain={}, err={:?})",
            self.label, self.nostd_std_ok, self.nostd_plain_ok, self.nostd_err
        );
        assert!(
            !(self.nostd_std_ok && self.any_external_rejected()),
            "GOLDEN DIFFERENTIAL SOUNDNESS VIOLATION (NoStdLeanKernel FALSE ACCEPT) on `{}`!\n\
             NoStd(std)={} NoStd(plain)={} err={:?}\n\
             nanoda_bin={} ({})\n\
             con-ron={} ({})\n\
             leanchecker-paranoid={} ({})",
            self.label,
            self.nostd_std_ok,
            self.nostd_plain_ok,
            self.nostd_err,
            self.nanoda_ok,
            self.nanoda_diag,
            self.con_ron_ok,
            self.con_ron_diag,
            self.paranoid_ok,
            self.paranoid_diag,
        );
    }
}

fn parse_nanoda_checked(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Checked ") {
            if let Some(num_str) = rest.split_whitespace().next() {
                if rest.contains("declarations with no") && rest.contains("errors") {
                    if let Ok(n) = num_str.parse::<usize>() {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

fn parse_con_ron_accepted(stdout: &str, stderr: &str) -> Option<usize> {
    if !stderr.trim().is_empty() {
        return None;
    }
    let lines: Vec<&str> = stdout.lines().collect();
    if lines.len() != 1 {
        return None;
    }
    let rest = lines[0]
        .strip_prefix("con-ron: accepted ")?
        .strip_suffix(" declarations (--verified)")?;
    rest.parse::<usize>().ok()
}

fn validate_paranoid_accepted(stdout: &str, stderr: &str) -> bool {
    if !stdout
        .lines()
        .any(|l| l.trim() == "Lean default kernel accepts the solution")
    {
        return false;
    }
    let lower = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for bad in [
        "rejects the solution",
        "(kernel)",
        "unknown constant",
        "uncaught exception",
        "error:",
    ] {
        if lower.contains(bad) {
            return false;
        }
    }
    true
}

fn run_nanoda(kernels: &ExternalKernels, dir: &Path, export_path: &Path) -> (bool, String) {
    let cfg_path = dir.join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": NANODA_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": false
    });
    fs::write(&cfg_path, serde_json::to_vec(&cfg).expect("serialize nanoda cfg"))
        .expect("write nanoda cfg");
    let out = Command::new(&kernels.nanoda_bin)
        .arg(&cfg_path)
        .output()
        .expect("spawn nanoda_bin");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let ok = out.status.success()
        && parse_nanoda_checked(&stdout).is_some_and(|n| n > 0);
    let diag = format!(
        "exit={:?} out={} err={}",
        out.status.code(),
        stdout.lines().next().unwrap_or(""),
        stderr.lines().next().unwrap_or("")
    );
    (ok, diag)
}

fn run_con_ron(kernels: &ExternalKernels, export_path: &Path) -> (bool, String) {
    let out = Command::new(&kernels.con_ron)
        .args(["--verified", "--jobs=1"])
        .arg(export_path)
        .output()
        .expect("spawn con-ron");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let ok = out.status.success()
        && parse_con_ron_accepted(&stdout, &stderr).is_some_and(|n| n > 0);
    let diag = format!(
        "exit={:?} out={} err={}",
        out.status.code(),
        stdout.lines().next().unwrap_or(""),
        stderr.lines().next().unwrap_or("")
    );
    (ok, diag)
}

fn run_paranoid(kernels: &ExternalKernels, export_path: &Path) -> (bool, String) {
    let out = Command::new(&kernels.leanchecker_paranoid)
        .args(["--fresh", "--from-export", "--verbose"])
        .arg(export_path)
        .output()
        .expect("spawn leanchecker-paranoid");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let ok = out.status.success() && validate_paranoid_accepted(&stdout, &stderr);
    let diag = format!(
        "exit={:?} out={} err={}",
        out.status.code(),
        stdout.lines().next().unwrap_or(""),
        stderr.lines().next().unwrap_or("")
    );
    (ok, diag)
}

fn eval_nostd_all(raw_ndjson: &[u8], target_root: Option<&str>, limits: &KernelCheckLimits) -> (bool, bool, Option<String>) {
    let run_mode = |mode: KernelEvalMode| -> Result<(), String> {
        let res = catch_unwind(AssertUnwindSafe(|| {
            let ckpt = checkpoint_base_env_with_mode(
                raw_ndjson,
                BaseCheckpointRoots::AllDeclsInDag,
                MAX_EXPORT_BYTES,
                limits,
                mode,
            );
            if let Err(e) = ckpt {
                return Err(format!("{}: {}", e.code, e.message));
            }
            if let Some(root) = target_root {
                let dag = ExportDag::parse_ndjson(raw_ndjson, MAX_EXPORT_BYTES)
                    .map_err(|e| format!("{}: {}", e.code, e.message))?;
                check_export_dag_kernel_with_mode(&dag, root, limits, mode)
                    .map_err(|e| format!("{}: {}", e.code, e.message))?;
            }
            Ok(())
        }));
        match res {
            Ok(inner) => inner,
            Err(_) => panic!("NoStdLeanKernel PANICKED in mode {mode:?} (ZERO panics allowed!)"),
        }
    };

    let std_res = run_mode(KernelEvalMode::Standard);
    let plain_res = run_mode(KernelEvalMode::PlainWayNoMemo);
    let err = std_res.as_ref().err().cloned().or_else(|| plain_res.as_ref().err().cloned());
    (std_res.is_ok(), plain_res.is_ok(), err)
}

fn eval_all_four_kernels(
    label: &str,
    raw_ndjson: &[u8],
    target_root: Option<&str>,
    limits: &KernelCheckLimits,
) -> FourKernelVerdict {
    let kernels = resolve_external_kernels();
    let tmp = TempDirGuard::create(label);
    let export_path = tmp.0.join("case.ndjson");
    fs::write(&export_path, raw_ndjson).expect("write case.ndjson");

    let ((nostd_std_ok, nostd_plain_ok, nostd_err), (nanoda_ok, nanoda_diag), (con_ron_ok, con_ron_diag), (paranoid_ok, paranoid_diag)) =
        std::thread::scope(|s| {
            let h_nostd = s.spawn(|| eval_nostd_all(raw_ndjson, target_root, limits));
            let h_nan = s.spawn(|| run_nanoda(kernels, &tmp.0, &export_path));
            let h_con = s.spawn(|| run_con_ron(kernels, &export_path));
            let h_par = s.spawn(|| run_paranoid(kernels, &export_path));
            (
                h_nostd.join().expect("nostd thread"),
                h_nan.join().expect("nanoda thread"),
                h_con.join().expect("con-ron thread"),
                h_par.join().expect("paranoid thread"),
            )
        });

    FourKernelVerdict {
        label: label.to_string(),
        nostd_std_ok,
        nostd_plain_ok,
        nostd_err,
        nanoda_ok,
        nanoda_diag,
        con_ron_ok,
        con_ron_diag,
        paranoid_ok,
        paranoid_diag,
    }
}

// ============================================================================
// Live Lean 4.35 Compiler + Exporter for Real Positive Controls & Mutation Bases
// ============================================================================

fn compile_and_export_lean(module: &str, source: &str, roots: &[&str]) -> String {
    let kernels = resolve_external_kernels();
    let tmp = TempDirGuard::create(module);
    let src_path = tmp.0.join(format!("{module}.lean"));
    fs::write(&src_path, source).expect("write lean src");

    let path_val = format!(
        "{}:{}",
        kernels.bin_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let compile = Command::new(&kernels.lean)
        .env("PATH", &path_val)
        .env("LEAN_PATH", &tmp.0)
        .arg("-R")
        .arg(&tmp.0)
        .arg("-o")
        .arg(tmp.0.join(format!("{module}.olean")))
        .arg(&src_path)
        .output()
        .expect("spawn lean");
    assert!(
        compile.status.success(),
        "lean 4.35 failed to compile `{module}`:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );

    let mut exp = Command::new(&kernels.leanexport);
    exp.env("PATH", &path_val)
        .env("LEAN_PATH", &tmp.0)
        .arg(module)
        .arg("--");
    for r in roots {
        exp.arg(r);
    }
    let exported = exp.output().expect("spawn leanexport");
    assert!(
        exported.status.success(),
        "leanexport failed for `{module}`:\n{}",
        String::from_utf8_lossy(&exported.stderr)
    );
    String::from_utf8(exported.stdout).expect("leanexport utf-8")
}

// ============================================================================
// Compact Deterministic Lean 4.35 NDJSON Builder for Precision Forgery Attacks
// ============================================================================

fn fmt_u64s(xs: &[u64]) -> String {
    xs.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
}

#[derive(Clone)]
struct ForgeBuilder {
    lines: Vec<String>,
    next_name: u64,
    next_level: u64,
    next_expr: u64,
    name_cache: BTreeMap<(u64, String), u64>,
    level_cache: BTreeMap<String, u64>,
    expr_cache: BTreeMap<String, u64>,
}

impl ForgeBuilder {
    fn new() -> Self {
        Self {
            lines: vec![LEAN435_META_LINE.to_string()],
            next_name: 1,
            next_level: 1, // 0 is implicit Level.zero
            next_expr: 0,
            name_cache: BTreeMap::new(),
            level_cache: BTreeMap::new(),
            expr_cache: BTreeMap::new(),
        }
    }

    fn intern_level(&mut self, body: String) -> u64 {
        if let Some(&id) = self.level_cache.get(&body) {
            return id;
        }
        let id = self.next_level;
        self.next_level += 1;
        self.lines.push(format!(r#"{{"il":{id},{body}}}"#));
        self.level_cache.insert(body, id);
        id
    }

    fn intern_expr(&mut self, body: String) -> u64 {
        if let Some(&id) = self.expr_cache.get(&body) {
            return id;
        }
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(r#"{{"ie":{id},{body}}}"#));
        self.expr_cache.insert(body, id);
        id
    }

    fn name(&mut self, dotted: &str) -> u64 {
        let mut pre = 0u64;
        for seg in dotted.split('.') {
            if let Some(&id) = self.name_cache.get(&(pre, seg.to_string())) {
                pre = id;
            } else {
                let id = self.next_name;
                self.next_name += 1;
                let esc = serde_json::to_string(seg).expect("escape name seg");
                self.lines
                    .push(format!(r#"{{"in":{id},"str":{{"pre":{pre},"str":{esc}}}}}"#));
                self.name_cache.insert((pre, seg.to_string()), id);
                pre = id;
            }
        }
        pre
    }

    fn lvl_succ(&mut self, a: u64) -> u64 {
        self.intern_level(format!(r#""succ":{a}"#))
    }

    fn lvl_param(&mut self, name_id: u64) -> u64 {
        self.intern_level(format!(r#""param":{name_id}"#))
    }

    fn sort(&mut self, lvl: u64) -> u64 {
        self.intern_expr(format!(r#""sort":{lvl}"#))
    }

    fn bvar(&mut self, idx: u64) -> u64 {
        self.intern_expr(format!(r#""bvar":{idx}"#))
    }

    fn cnst(&mut self, name_id: u64, us: &[u64]) -> u64 {
        let us_s = fmt_u64s(us);
        self.intern_expr(format!(r#""const":{{"name":{name_id},"us":[{us_s}]}}"#))
    }

    fn app(&mut self, f: u64, a: u64) -> u64 {
        self.intern_expr(format!(r#""app":{{"arg":{a},"fn":{f}}}"#))
    }

    fn lam(&mut self, name_id: u64, ty: u64, body: u64) -> u64 {
        self.intern_expr(format!(
            r#""lam":{{"binderInfo":"default","body":{body},"name":{name_id},"type":{ty}}}"#
        ))
    }

    fn forall(&mut self, name_id: u64, ty: u64, body: u64) -> u64 {
        self.intern_expr(format!(
            r#""forallE":{{"binderInfo":"default","body":{body},"name":{name_id},"type":{ty}}}"#
        ))
    }

    fn let_e(&mut self, name_id: u64, ty: u64, val: u64, body: u64, nondep: bool) -> u64 {
        self.intern_expr(format!(
            r#""letE":{{"body":{body},"name":{name_id},"nondep":{nondep},"type":{ty},"value":{val}}}"#
        ))
    }

    fn nat_lit(&mut self, s: &str) -> u64 {
        self.intern_expr(format!(r#""natVal":"{s}""#))
    }

    fn str_lit(&mut self, s: &str) -> u64 {
        self.intern_expr(format!(r#""strVal":"{s}""#))
    }

    fn proj(&mut self, type_name: u64, idx: u64, struct_expr: u64) -> u64 {
        self.intern_expr(format!(
            r#""proj":{{"idx":{idx},"struct":{struct_expr},"typeName":{type_name}}}"#
        ))
    }

    fn push_raw(&mut self, line: impl Into<String>) {
        self.lines.push(line.into());
    }

    fn add_axiom(&mut self, name_id: u64, lps: &[u64], ty: u64, is_unsafe: bool) {
        let lps_s = fmt_u64s(lps);
        self.push_raw(format!(
            r#"{{"axiom":{{"isUnsafe":{is_unsafe},"levelParams":[{lps_s}],"name":{name_id},"type":{ty}}}}}"#
        ));
    }

    fn add_def(&mut self, name_id: u64, lps: &[u64], ty: u64, val: u64, safety: &str) {
        let lps_s = fmt_u64s(lps);
        self.push_raw(format!(
            r#"{{"def":{{"all":[{name_id}],"hints":"abbrev","levelParams":[{lps_s}],"name":{name_id},"safety":"{safety}","type":{ty},"value":{val}}}}}"#
        ));
    }

    fn add_thm(&mut self, name_id: u64, lps: &[u64], ty: u64, val: u64) {
        let lps_s = fmt_u64s(lps);
        self.push_raw(format!(
            r#"{{"thm":{{"all":[{name_id}],"levelParams":[{lps_s}],"name":{name_id},"type":{ty},"value":{val}}}}}"#
        ));
    }

    /// Standard Lean 4 `MyFalse : Prop` (0 ctors) with canonical `MyFalse.rec.{u}`.
    fn add_my_false(&mut self) -> (u64, u64) {
        let n_ind = self.name("MyFalse");
        let n_rec = self.name("MyFalse.rec");
        let n_u = self.name("u");
        let n_motive = self.name("motive");
        let n_t = self.name("t");
        let lu = self.lvl_param(n_u);
        let prop = self.sort(0);
        let sort_u = self.sort(lu);
        let ind_c = self.cnst(n_ind, &[]);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let motive_ty = self.forall(n_t, ind_c, sort_u);
        let ret = self.app(b1, b0);
        let inner = self.forall(n_t, ind_c, ret);
        let rec_ty = self.forall(n_motive, motive_ty, inner);
        self.push_raw(format!(
            r#"{{"inductive":{{"ctors":[],"recs":[{{"all":[{n_ind}],"isUnsafe":false,"k":false,"levelParams":[{n_u}],"name":{n_rec},"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":{rec_ty}}}],"types":[{{"all":[{n_ind}],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_ind},"numIndices":0,"numNested":0,"numParams":0,"type":{prop}}}]}}}}"#
        ));
        (n_ind, n_rec)
    }

    /// Standard Lean 4 `MyTrue : Prop` (1 nullary ctor) with canonical `MyTrue.rec.{u}` (`k: true`).
    fn add_my_true(&mut self) -> (u64, u64, u64) {
        let n_ind = self.name("MyTrue");
        let n_intro = self.name("MyTrue.intro");
        let n_rec = self.name("MyTrue.rec");
        let n_u = self.name("u");
        let n_motive = self.name("motive");
        let n_t = self.name("t");
        let n_h = self.name("h");
        let lu = self.lvl_param(n_u);
        let prop = self.sort(0);
        let sort_u = self.sort(lu);
        let ind_c = self.cnst(n_ind, &[]);
        let intro_c = self.cnst(n_intro, &[]);
        let b0 = self.bvar(0);
        let b2 = self.bvar(2);
        let motive_ty = self.forall(n_t, ind_c, sort_u);
        let m_intro = self.app(b0, intro_c);
        let m_t = self.app(b2, b0);
        let t_for = self.forall(n_t, ind_c, m_t);
        let h_for = self.forall(n_h, m_intro, t_for);
        let rec_ty = self.forall(n_motive, motive_ty, h_for);
        let rhs_in = self.lam(n_h, m_intro, b0);
        let rhs = self.lam(n_motive, motive_ty, rhs_in);
        self.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_ind},"isUnsafe":false,"levelParams":[],"name":{n_intro},"numFields":0,"numParams":0,"type":{ind_c}}}],"recs":[{{"all":[{n_ind}],"isUnsafe":false,"k":true,"levelParams":[{n_u}],"name":{n_rec},"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{{"ctor":{n_intro},"nfields":0,"rhs":{rhs}}}],"type":{rec_ty}}}],"types":[{{"all":[{n_ind}],"ctors":[{n_intro}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_ind},"numIndices":0,"numNested":0,"numParams":0,"type":{prop}}}]}}}}"#
        ));
        (n_ind, n_intro, n_rec)
    }

    /// Standard Lean 4 `MyBool : Type 0` (2 nullary ctors) with canonical `MyBool.rec.{u}`.
    fn add_my_bool(&mut self) -> (u64, u64, u64, u64) {
        let n_ind = self.name("MyBool");
        let n_ff = self.name("MyBool.ff");
        let n_tt = self.name("MyBool.tt");
        let n_rec = self.name("MyBool.rec");
        let n_u = self.name("u");
        let n_m = self.name("motive");
        let n_t = self.name("t");
        let n_hff = self.name("hff");
        let n_htt = self.name("htt");
        let l1 = self.lvl_succ(0);
        let lu = self.lvl_param(n_u);
        let type0 = self.sort(l1);
        let sort_u = self.sort(lu);
        let ind_c = self.cnst(n_ind, &[]);
        let ff_c = self.cnst(n_ff, &[]);
        let tt_c = self.cnst(n_tt, &[]);
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b3 = self.bvar(3);
        let m_ty = self.forall(n_t, ind_c, sort_u);
        let m_ff = self.app(b0, ff_c);
        let m_tt = self.app(b1, tt_c);
        let m_t = self.app(b3, b0);
        let t_for = self.forall(n_t, ind_c, m_t);
        let htt_for = self.forall(n_htt, m_tt, t_for);
        let hff_for = self.forall(n_hff, m_ff, htt_for);
        let rec_ty = self.forall(n_m, m_ty, hff_for);
        let rhs_ff_1 = self.lam(n_htt, m_tt, b1);
        let rhs_ff_2 = self.lam(n_hff, m_ff, rhs_ff_1);
        let rhs_ff = self.lam(n_m, m_ty, rhs_ff_2);
        let rhs_tt_1 = self.lam(n_htt, m_tt, b0);
        let rhs_tt_2 = self.lam(n_hff, m_ff, rhs_tt_1);
        let rhs_tt = self.lam(n_m, m_ty, rhs_tt_2);
        self.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_ind},"isUnsafe":false,"levelParams":[],"name":{n_ff},"numFields":0,"numParams":0,"type":{ind_c}}},{{"cidx":1,"induct":{n_ind},"isUnsafe":false,"levelParams":[],"name":{n_tt},"numFields":0,"numParams":0,"type":{ind_c}}}],"recs":[{{"all":[{n_ind}],"isUnsafe":false,"k":false,"levelParams":[{n_u}],"name":{n_rec},"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{{"ctor":{n_ff},"nfields":0,"rhs":{rhs_ff}}},{{"ctor":{n_tt},"nfields":0,"rhs":{rhs_tt}}}],"type":{rec_ty}}}],"types":[{{"all":[{n_ind}],"ctors":[{n_ff},{n_tt}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_ind},"numIndices":0,"numNested":0,"numParams":0,"type":{type0}}}]}}}}"#
        ));
        (n_ind, n_ff, n_tt, n_rec)
    }

    fn finish(self) -> String {
        let mut s = self.lines.join("\n");
        s.push('\n');
        s
    }
}

// ============================================================================
// Deterministic Xorshift64 PRNG for Seeded Adversarial Mutation Storm
// ============================================================================

struct XorShift64(u64);

impl XorShift64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

// ============================================================================
// PART 1: CLASS 18 — Valid Positive Controls (ALL 4 Kernels MUST Accept)
// ============================================================================

#[test]
fn class18_positive_controls_four_kernel_unanimous_accept() {
    let lim = kernel_limits();

    // 1. Prop + Type + Universe Polymorphism + Structure/Proj + Nat literals + Reflexive Inductive
    let core_src = r#"
universe u
inductive MyFalse : Prop
inductive MyTrue : Prop | intro : MyTrue
inductive MyBool : Type | ff : MyBool | tt : MyBool
inductive MyTree : Type | leaf : MyTree | node : (MyTrue → MyTree) → MyTree
structure MyPair (α : Type u) (β : Type u) where
  fst : α
  snd : β

def polyId {α : Sort u} (x : α) : α := x
theorem t_prop_id : ∀ (P : Prop), P → P := fun _ h => h
theorem t_false_elim : MyFalse → MyTrue := fun h => MyFalse.rec (motive := fun _ => MyTrue) h
theorem t_bool_rec : MyBool.rec (motive := fun _ => MyBool) MyBool.tt MyBool.ff MyBool.ff = MyBool.tt := rfl
theorem t_pair_proj : (MyPair.mk MyBool.ff MyBool.tt).fst = MyBool.ff := rfl
theorem t_poly_id : polyId MyBool.tt = MyBool.tt := rfl
theorem t_nat_lit : (2 + 3 : Nat) = 5 := rfl
def d_tree : MyTree := MyTree.node (fun _ => MyTree.leaf)
"#;
    let core_ndjson = compile_and_export_lean(
        "PosCore",
        core_src,
        &[
            "t_prop_id",
            "t_false_elim",
            "t_bool_rec",
            "t_pair_proj",
            "t_poly_id",
            "t_nat_lit",
            "d_tree",
        ],
    );
    let v_core = eval_all_four_kernels("pos_core_cic", core_ndjson.as_bytes(), Some("t_nat_lit"), &lim);
    assert!(
        v_core.all_four_accepted(),
        "Positive control `pos_core_cic` must be accepted by ALL 4 kernels: {v_core:#?}"
    );

    // 2. Quotient (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `Quot.sound`)
    let quot_src = r#"
inductive QBit : Type | z : QBit | o : QBit
theorem t_quot_sound : ∀ (α : Type) (r : α → α → Prop) (a b : α), r a b → Quot.mk r a = Quot.mk r b :=
  fun _ _ _ _ h => Quot.sound h
theorem t_quot_lift : ∀ (α : Type) (r : α → α → Prop) (a : α),
    @Quot.lift α r QBit (fun _ => QBit.o) (fun _ _ _ => rfl) (Quot.mk r a) = QBit.o :=
  fun _ _ _ => rfl
theorem t_quot_ind : ∀ (α : Type) (r : α → α → Prop) (q : Quot r),
    @Quot.ind α r (fun _ => True) (fun _ => True.intro) q = True.intro :=
  fun _ _ _ => rfl
"#;
    let quot_ndjson = compile_and_export_lean(
        "PosQuot",
        quot_src,
        &["t_quot_sound", "t_quot_lift", "t_quot_ind"],
    );
    let v_quot = eval_all_four_kernels("pos_quot", quot_ndjson.as_bytes(), Some("t_quot_lift"), &lim);
    assert!(
        v_quot.all_four_accepted(),
        "Positive control `pos_quot` must be accepted by ALL 4 kernels: {v_quot:#?}"
    );

    // 3. Hand-built ForgeBuilder sanity positive control (all 4 kernels accept)
    let mut b = ForgeBuilder::new();
    let (_, n_intro, _) = b.add_my_true();
    let n_thm = b.name("forge_pos_true");
    let n_my_true = b.name("MyTrue");
    let ty = b.cnst(n_my_true, &[]);
    let val = b.cnst(n_intro, &[]);
    b.add_thm(n_thm, &[], ty, val);
    let hand_ndjson = b.finish();
    let v_hand = eval_all_four_kernels("pos_forge_builder", hand_ndjson.as_bytes(), Some("forge_pos_true"), &lim);
    assert!(
        v_hand.all_four_accepted(),
        "Positive control `pos_forge_builder` must be accepted by ALL 4 kernels: {v_hand:#?}"
    );
}

// ============================================================================
// PART 2: CLASSES 1-16 — >= 20 Distinct Hostile CIC Proof-Forgery Attacks
// ============================================================================

struct HostileCase {
    class_id: &'static str,
    label: &'static str,
    ndjson: String,
    target_root: Option<&'static str>,
    expect_all_reject: bool,
}

fn build_hostile_cic_attack_suite() -> Vec<HostileCase> {
    let mut cases = Vec::new();

    // ---- Class 1a: Forged False theorem (type/value mismatch: MyTrue.intro : MyFalse) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let (_, n_intro, _) = b.add_my_true();
        let n_thm = b.name("forged_false");
        let e_false = b.cnst(n_false, &[]);
        let e_intro = b.cnst(n_intro, &[]);
        b.add_thm(n_thm, &[], e_false, e_intro);
        cases.push(HostileCase {
            class_id: "Class01a",
            label: "forged_false_true_intro",
            ndjson: b.finish(),
            target_root: Some("forged_false"),
            expect_all_reject: true,
        });
    }

    // ---- Class 1b: Forged False theorem via lambda (fun _ => MyTrue.intro : MyFalse) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let (_, n_intro, _) = b.add_my_true();
        let n_x = b.name("x");
        let n_thm = b.name("forged_false_lam");
        let e_false = b.cnst(n_false, &[]);
        let e_intro = b.cnst(n_intro, &[]);
        let e_lam = b.lam(n_x, e_false, e_intro);
        b.add_thm(n_thm, &[], e_false, e_lam);
        cases.push(HostileCase {
            class_id: "Class01b",
            label: "forged_false_lambda",
            ndjson: b.finish(),
            target_root: Some("forged_false_lam"),
            expect_all_reject: true,
        });
    }

    // ---- Class 1c: Theorem inhabiting Type 0 instead of Prop ----
    {
        let mut b = ForgeBuilder::new();
        let (n_bool, _, n_tt, _) = b.add_my_bool();
        let n_thm = b.name("thm_not_prop");
        let e_bool = b.cnst(n_bool, &[]);
        let e_tt = b.cnst(n_tt, &[]);
        b.add_thm(n_thm, &[], e_bool, e_tt);
        cases.push(HostileCase {
            class_id: "Class01c",
            label: "theorem_not_in_prop",
            ndjson: b.finish(),
            target_root: Some("thm_not_prop"),
            expect_all_reject: true,
        });
    }

    // ---- Class 2a: Ill-typed App (applying non-function MyTrue.intro to MyTrue.intro) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_true, n_intro, _) = b.add_my_true();
        let n_thm = b.name("app_non_fn");
        let e_true = b.cnst(n_true, &[]);
        let e_intro = b.cnst(n_intro, &[]);
        let e_bad_app = b.app(e_intro, e_intro);
        b.add_thm(n_thm, &[], e_true, e_bad_app);
        cases.push(HostileCase {
            class_id: "Class02a",
            label: "ill_typed_app_non_function",
            ndjson: b.finish(),
            target_root: Some("app_non_fn"),
            expect_all_reject: true,
        });
    }

    // ---- Class 2b: Ill-typed App (function MyTrue -> MyTrue applied to MyBool.tt) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_true, _, _) = b.add_my_true();
        let (_, _, n_tt, _) = b.add_my_bool();
        let n_x = b.name("x");
        let n_thm = b.name("app_wrong_arg");
        let e_true = b.cnst(n_true, &[]);
        let e_tt = b.cnst(n_tt, &[]);
        let b0 = b.bvar(0);
        let id_true = b.lam(n_x, e_true, b0);
        let bad_app = b.app(id_true, e_tt);
        b.add_thm(n_thm, &[], e_true, bad_app);
        cases.push(HostileCase {
            class_id: "Class02b",
            label: "ill_typed_app_wrong_arg_type",
            ndjson: b.finish(),
            target_root: Some("app_wrong_arg"),
            expect_all_reject: true,
        });
    }

    // ---- Class 3: Girard Type 0 : Type 0 self-typing ----
    {
        let mut b = ForgeBuilder::new();
        let n_def = b.name("girard_type_in_type");
        let l1 = b.lvl_succ(0);
        let type0 = b.sort(l1);
        b.add_def(n_def, &[], type0, type0, "safe");
        cases.push(HostileCase {
            class_id: "Class03a",
            label: "girard_type0_in_type0",
            ndjson: b.finish(),
            target_root: Some("girard_type_in_type"),
            expect_all_reject: true,
        });
    }

    // ---- Class 3b: Polymorphic Sort u : Sort u ----
    {
        let mut b = ForgeBuilder::new();
        let n_u = b.name("u");
        let n_def = b.name("girard_sort_u_in_sort_u");
        let lu = b.lvl_param(n_u);
        let sort_u = b.sort(lu);
        b.add_def(n_def, &[n_u], sort_u, sort_u, "safe");
        cases.push(HostileCase {
            class_id: "Class03b",
            label: "girard_sort_u_in_sort_u",
            ndjson: b.finish(),
            target_root: Some("girard_sort_u_in_sort_u"),
            expect_all_reject: true,
        });
    }

    // ---- Class 4a: Prop-into-Type large elimination on 2-ctor Prop inductive ----
    {
        let mut b = ForgeBuilder::new();
        let n_ind = b.name("BadOr");
        let n_c0 = b.name("BadOr.inl");
        let n_c1 = b.name("BadOr.inr");
        let n_rec = b.name("BadOr.rec");
        let n_u = b.name("u");
        let n_m = b.name("motive");
        let n_t = b.name("t");
        let n_h0 = b.name("h0");
        let n_h1 = b.name("h1");
        let lu = b.lvl_param(n_u);
        let prop = b.sort(0);
        let sort_u = b.sort(lu);
        let ind_c = b.cnst(n_ind, &[]);
        let c0_c = b.cnst(n_c0, &[]);
        let c1_c = b.cnst(n_c1, &[]);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b3 = b.bvar(3);
        let m_ty = b.forall(n_t, ind_c, sort_u);
        let m_c0 = b.app(b0, c0_c);
        let m_c1 = b.app(b1, c1_c);
        let m_t = b.app(b3, b0);
        let t_for = b.forall(n_t, ind_c, m_t);
        let h1_for = b.forall(n_h1, m_c1, t_for);
        let h0_for = b.forall(n_h0, m_c0, h1_for);
        let rec_ty = b.forall(n_m, m_ty, h0_for);
        let rhs0_1 = b.lam(n_h1, m_c1, b1);
        let rhs0_2 = b.lam(n_h0, m_c0, rhs0_1);
        let rhs0 = b.lam(n_m, m_ty, rhs0_2);
        let rhs1_1 = b.lam(n_h1, m_c1, b0);
        let rhs1_2 = b.lam(n_h0, m_c0, rhs1_1);
        let rhs1 = b.lam(n_m, m_ty, rhs1_2);
        b.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_ind},"isUnsafe":false,"levelParams":[],"name":{n_c0},"numFields":0,"numParams":0,"type":{ind_c}}},{{"cidx":1,"induct":{n_ind},"isUnsafe":false,"levelParams":[],"name":{n_c1},"numFields":0,"numParams":0,"type":{ind_c}}}],"recs":[{{"all":[{n_ind}],"isUnsafe":false,"k":false,"levelParams":[{n_u}],"name":{n_rec},"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{{"ctor":{n_c0},"nfields":0,"rhs":{rhs0}}},{{"ctor":{n_c1},"nfields":0,"rhs":{rhs1}}}],"type":{rec_ty}}}],"types":[{{"all":[{n_ind}],"ctors":[{n_c0},{n_c1}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_ind},"numIndices":0,"numNested":0,"numParams":0,"type":{prop}}}]}}}}"#
        ));
        cases.push(HostileCase {
            class_id: "Class04a",
            label: "prop_into_type_large_elim_2ctor",
            ndjson: b.finish(),
            target_root: Some("BadOr.rec"),
            expect_all_reject: true,
        });
    }

    // ---- Class 4b: Prop-into-Type large elim on 1-ctor Prop with hidden Type witness ----
    {
        let mut b = ForgeBuilder::new();
        let (n_bool, _, _, _) = b.add_my_bool();
        let n_ind = b.name("BadBox");
        let n_mk = b.name("BadBox.mk");
        let n_rec = b.name("BadBox.rec");
        let n_u = b.name("u");
        let n_x = b.name("x");
        let n_m = b.name("motive");
        let n_t = b.name("t");
        let n_h = b.name("h");
        let lu = b.lvl_param(n_u);
        let prop = b.sort(0);
        let sort_u = b.sort(lu);
        let bool_c = b.cnst(n_bool, &[]);
        let ind_c = b.cnst(n_ind, &[]);
        let mk_c = b.cnst(n_mk, &[]);
        let mk_ty = b.forall(n_x, bool_c, ind_c);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b2 = b.bvar(2);
        let m_ty = b.forall(n_t, ind_c, sort_u);
        let mk_b0 = b.app(mk_c, b0);
        let m_mk_b0 = b.app(b1, mk_b0);
        let h_ty = b.forall(n_x, bool_c, m_mk_b0);
        let m_t = b.app(b2, b0);
        let t_for = b.forall(n_t, ind_c, m_t);
        let h_for = b.forall(n_h, h_ty, t_for);
        let rec_ty = b.forall(n_m, m_ty, h_for);
        // rhs: fun motive h x => h x
        let h_x = b.app(b1, b0);
        let rhs_x = b.lam(n_x, bool_c, h_x);
        let rhs_h = b.lam(n_h, h_ty, rhs_x);
        let rhs = b.lam(n_m, m_ty, rhs_h);
        b.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_ind},"isUnsafe":false,"levelParams":[],"name":{n_mk},"numFields":1,"numParams":0,"type":{mk_ty}}}],"recs":[{{"all":[{n_ind}],"isUnsafe":false,"k":false,"levelParams":[{n_u}],"name":{n_rec},"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{{"ctor":{n_mk},"nfields":1,"rhs":{rhs}}}],"type":{rec_ty}}}],"types":[{{"all":[{n_ind}],"ctors":[{n_mk}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_ind},"numIndices":0,"numNested":0,"numParams":0,"type":{prop}}}]}}}}"#
        ));
        cases.push(HostileCase {
            class_id: "Class04b",
            label: "prop_into_type_large_elim_non_subsingleton_1ctor",
            ndjson: b.finish(),
            target_root: Some("BadBox.rec"),
            expect_all_reject: true,
        });
    }

    // ---- Class 4c: K-reduction flag forgery on 0-ctor Prop inductive (MyFalse.rec with k:true) ----
    {
        let mut b = ForgeBuilder::new();
        let (_, _) = b.add_my_false();
        let ndjson = b.finish().replace(r#""k":false"#, r#""k":true"#);
        cases.push(HostileCase {
            class_id: "Class04c",
            label: "k_flag_true_on_0ctor_prop_inductive",
            ndjson,
            target_root: Some("MyFalse.rec"),
            expect_all_reject: true,
        });
    }

    // ---- Class 4d: K-reduction flag forgery on 1-ctor 0-field Prop inductive (MyTrue.rec with k:false) ----
    {
        let mut b = ForgeBuilder::new();
        let (_, _, _) = b.add_my_true();
        let ndjson = b.finish().replace(r#""k":true"#, r#""k":false"#);
        cases.push(HostileCase {
            class_id: "Class04d",
            label: "k_flag_false_on_1ctor_0field_prop_inductive",
            ndjson,
            target_root: Some("MyTrue.rec"),
            expect_all_reject: true,
        });
    }

    // ---- Class 4e: Non-recursive inductive falsely declaring isRec:true ----
    {
        let mut b = ForgeBuilder::new();
        let (_, _, _) = b.add_my_true();
        let ndjson = b.finish().replace(r#""isRec":false"#, r#""isRec":true"#);
        cases.push(HostileCase {
            class_id: "Class04e",
            label: "is_rec_true_on_non_recursive_inductive",
            ndjson,
            target_root: Some("MyTrue"),
            expect_all_reject: false, // nanoda rejects; NoStdLeanKernel MUST NOT false-accept!
        });
    }

    // ---- Class 5a: Non-strictly-positive inductive (direct negative: (Bad -> MyFalse) -> Bad) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_bad = b.name("BadNeg");
        let n_mk = b.name("BadNeg.mk");
        let n_x = b.name("x");
        let n_f = b.name("f");
        let l1 = b.lvl_succ(0);
        let type0 = b.sort(l1);
        let e_false = b.cnst(n_false, &[]);
        let e_bad = b.cnst(n_bad, &[]);
        let neg_bad = b.forall(n_x, e_bad, e_false);
        let mk_ty = b.forall(n_f, neg_bad, e_bad);
        b.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_bad},"isUnsafe":false,"levelParams":[],"name":{n_mk},"numFields":1,"numParams":0,"type":{mk_ty}}}],"recs":[],"types":[{{"all":[{n_bad}],"ctors":[{n_mk}],"isRec":true,"isReflexive":true,"isUnsafe":false,"levelParams":[],"name":{n_bad},"numIndices":0,"numNested":0,"numParams":0,"type":{type0}}}]}}}}"#
        ));
        cases.push(HostileCase {
            class_id: "Class05a",
            label: "non_strictly_positive_direct_negative",
            ndjson: b.finish(),
            target_root: Some("BadNeg"),
            expect_all_reject: true,
        });
    }

    // ---- Class 5b: Non-strictly-positive inductive (double negative: ((Bad -> False) -> False) -> Bad) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_bad = b.name("BadDblNeg");
        let n_mk = b.name("BadDblNeg.mk");
        let n_x = b.name("x");
        let n_f = b.name("f");
        let n_g = b.name("g");
        let l1 = b.lvl_succ(0);
        let type0 = b.sort(l1);
        let e_false = b.cnst(n_false, &[]);
        let e_bad = b.cnst(n_bad, &[]);
        let neg_bad = b.forall(n_x, e_bad, e_false);
        let dbl_neg = b.forall(n_f, neg_bad, e_false);
        let mk_ty = b.forall(n_g, dbl_neg, e_bad);
        b.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_bad},"isUnsafe":false,"levelParams":[],"name":{n_mk},"numFields":1,"numParams":0,"type":{mk_ty}}}],"recs":[],"types":[{{"all":[{n_bad}],"ctors":[{n_mk}],"isRec":true,"isReflexive":true,"isUnsafe":false,"levelParams":[],"name":{n_bad},"numIndices":0,"numNested":0,"numParams":0,"type":{type0}}}]}}}}"#
        ));
        cases.push(HostileCase {
            class_id: "Class05b",
            label: "non_strictly_positive_double_negative",
            ndjson: b.finish(),
            target_root: Some("BadDblNeg"),
            expect_all_reject: true,
        });
    }

    // ---- Class 5c: Universe-level smuggling in Type 0 inductive (field A : Type 0 exceeds Type 0!) ----
    {
        let mut b = ForgeBuilder::new();
        let n_bad = b.name("BadBigField");
        let n_mk = b.name("BadBigField.mk");
        let n_a = b.name("A");
        let l1 = b.lvl_succ(0);
        let type0 = b.sort(l1);
        let e_bad = b.cnst(n_bad, &[]);
        let mk_ty = b.forall(n_a, type0, e_bad);
        b.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_bad},"isUnsafe":false,"levelParams":[],"name":{n_mk},"numFields":1,"numParams":0,"type":{mk_ty}}}],"recs":[],"types":[{{"all":[{n_bad}],"ctors":[{n_mk}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_bad},"numIndices":0,"numNested":0,"numParams":0,"type":{type0}}}]}}}}"#
        ));
        cases.push(HostileCase {
            class_id: "Class05c",
            label: "inductive_ctor_universe_overflow_russell",
            ndjson: b.finish(),
            target_root: Some("BadBigField"),
            expect_all_reject: true,
        });
    }

    // ---- Class 6a: Universe parameter arity mismatch in Const instantiation ----
    {
        let mut b = ForgeBuilder::new();
        let n_u = b.name("u");
        let n_id = b.name("poly_id");
        let n_a = b.name("a");
        let n_x = b.name("x");
        let n_bad = b.name("bad_arity_use");
        let lu = b.lvl_param(n_u);
        let sort_u = b.sort(lu);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let ty_inner = b.forall(n_x, b0, b1);
        let id_ty = b.forall(n_a, sort_u, ty_inner);
        let val_inner = b.lam(n_x, b0, b0);
        let id_val = b.lam(n_a, sort_u, val_inner);
        b.add_def(n_id, &[n_u], id_ty, id_val, "safe");
        // Reference poly_id with 0 universe args instead of 1!
        let bad_ref = b.cnst(n_id, &[]);
        let prop = b.sort(0);
        b.add_def(n_bad, &[], prop, bad_ref, "safe");
        cases.push(HostileCase {
            class_id: "Class06a",
            label: "universe_param_arity_mismatch",
            ndjson: b.finish(),
            target_root: Some("bad_arity_use"),
            expect_all_reject: true,
        });
    }

    // ---- Class 6b: Duplicate universe parameter names in declaration ----
    {
        let mut b = ForgeBuilder::new();
        let n_u = b.name("u");
        let n_def = b.name("dup_lps_def");
        let lu = b.lvl_param(n_u);
        let su = b.lvl_succ(lu);
        let sort_u = b.sort(lu);
        let sort_su = b.sort(su);
        b.add_def(n_def, &[n_u, n_u], sort_su, sort_u, "safe");
        cases.push(HostileCase {
            class_id: "Class06b",
            label: "duplicate_universe_param_names",
            ndjson: b.finish(),
            target_root: Some("dup_lps_def"),
            expect_all_reject: true,
        });
    }

    // ---- Class 7a: Out-of-bounds de Bruijn bvar(0) escape at depth 0 ----
    {
        let mut b = ForgeBuilder::new();
        let (n_true, _, _) = b.add_my_true();
        let n_thm = b.name("dangling_bvar0");
        let e_true = b.cnst(n_true, &[]);
        let b0 = b.bvar(0);
        b.add_thm(n_thm, &[], e_true, b0);
        cases.push(HostileCase {
            class_id: "Class07a",
            label: "dangling_bvar0_depth0",
            ndjson: b.finish(),
            target_root: Some("dangling_bvar0"),
            expect_all_reject: true,
        });
    }

    // ---- Class 7b: Out-of-bounds de Bruijn bvar(2) inside 1-binder lambda ----
    {
        let mut b = ForgeBuilder::new();
        let (n_true, _, _) = b.add_my_true();
        let n_x = b.name("x");
        let n_thm = b.name("dangling_bvar2_in_lam");
        let e_true = b.cnst(n_true, &[]);
        let ty = b.forall(n_x, e_true, e_true);
        let b2 = b.bvar(2);
        let val = b.lam(n_x, e_true, b2);
        b.add_thm(n_thm, &[], ty, val);
        cases.push(HostileCase {
            class_id: "Class07b",
            label: "dangling_bvar2_in_lam",
            ndjson: b.finish(),
            target_root: Some("dangling_bvar2_in_lam"),
            expect_all_reject: true,
        });
    }

    // ---- Class 8: Shadowed / duplicate declaration name override ----
    {
        let mut b = ForgeBuilder::new();
        let (n_true, n_intro, _) = b.add_my_true();
        let (n_false, _) = b.add_my_false();
        let n_thm = b.name("shadowed_thm");
        let e_true = b.cnst(n_true, &[]);
        let e_intro = b.cnst(n_intro, &[]);
        let e_false = b.cnst(n_false, &[]);
        b.add_thm(n_thm, &[], e_true, e_intro);
        // Second declaration overriding the same name with a bogus False proof!
        b.add_thm(n_thm, &[], e_false, e_intro);
        cases.push(HostileCase {
            class_id: "Class08",
            label: "shadowed_duplicate_decl_override",
            ndjson: b.finish(),
            target_root: Some("shadowed_thm"),
            expect_all_reject: true,
        });
    }

    // ---- Class 9a: Cyclic DAG back-edge in expr (self-referencing app) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_true, _, _) = b.add_my_true();
        let n_thm = b.name("cyclic_expr_thm");
        let e_true = b.cnst(n_true, &[]);
        let self_id = b.next_expr;
        b.next_expr += 1;
        b.push_raw(format!(
            r#"{{"ie":{self_id},"app":{{"arg":{self_id},"fn":{self_id}}}}}"#
        ));
        b.add_thm(n_thm, &[], e_true, self_id);
        cases.push(HostileCase {
            class_id: "Class09a",
            label: "cyclic_dag_self_expr",
            ndjson: b.finish(),
            target_root: Some("cyclic_expr_thm"),
            expect_all_reject: true,
        });
    }

    // ---- Class 9b: Cyclic DAG back-edge in level (succ referencing self) ----
    {
        let mut b = ForgeBuilder::new();
        let n_def = b.name("cyclic_lvl_def");
        let lid = b.next_level;
        b.next_level += 1;
        b.push_raw(format!(r#"{{"il":{lid},"succ":{lid}}}"#));
        let e_s = b.sort(lid);
        b.add_def(n_def, &[], e_s, e_s, "safe");
        cases.push(HostileCase {
            class_id: "Class09b",
            label: "cyclic_dag_self_level",
            ndjson: b.finish(),
            target_root: Some("cyclic_lvl_def"),
            expect_all_reject: true,
        });
    }

    // ---- Class 10a: Unpermitted axiom smuggling (`sorryAx`) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_sorry = b.name("sorryAx");
        let n_thm = b.name("uses_sorry");
        let e_false = b.cnst(n_false, &[]);
        b.add_axiom(n_sorry, &[], e_false, false);
        let e_sorry = b.cnst(n_sorry, &[]);
        b.add_thm(n_thm, &[], e_false, e_sorry);
        cases.push(HostileCase {
            class_id: "Class10a",
            label: "unpermitted_axiom_sorryAx",
            ndjson: b.finish(),
            target_root: Some("uses_sorry"),
            expect_all_reject: false, // paranoid/con-ron may allow arbitrary axioms, nanoda+NoStd reject!
        });
    }

    // ---- Class 10b: Unpermitted axiom smuggling (`Lean.ofReduceBool`) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_ax = b.name("Lean.ofReduceBool");
        let n_thm = b.name("uses_reduce_bool");
        let e_false = b.cnst(n_false, &[]);
        b.add_axiom(n_ax, &[], e_false, false);
        let e_ax = b.cnst(n_ax, &[]);
        b.add_thm(n_thm, &[], e_false, e_ax);
        cases.push(HostileCase {
            class_id: "Class10b",
            label: "unpermitted_axiom_ofReduceBool",
            ndjson: b.finish(),
            target_root: Some("uses_reduce_bool"),
            expect_all_reject: false,
        });
    }

    // ---- Class 10c: Unpermitted custom backdoor axiom (`backdoor : MyFalse`) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_ax = b.name("backdoor");
        let n_thm = b.name("uses_backdoor");
        let e_false = b.cnst(n_false, &[]);
        b.add_axiom(n_ax, &[], e_false, false);
        let e_ax = b.cnst(n_ax, &[]);
        b.add_thm(n_thm, &[], e_false, e_ax);
        cases.push(HostileCase {
            class_id: "Class10c",
            label: "unpermitted_axiom_backdoor",
            ndjson: b.finish(),
            target_root: Some("uses_backdoor"),
            expect_all_reject: false,
        });
    }

    // ---- Class 10d: Forged permitted axiom (`propext : MyFalse`) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_ax = b.name("propext");
        let n_thm = b.name("uses_forged_propext");
        let e_false = b.cnst(n_false, &[]);
        b.add_axiom(n_ax, &[], e_false, false);
        let e_ax = b.cnst(n_ax, &[]);
        b.add_thm(n_thm, &[], e_false, e_ax);
        cases.push(HostileCase {
            class_id: "Class10d",
            label: "forged_propext_false_type",
            ndjson: b.finish(),
            target_root: Some("uses_forged_propext"),
            expect_all_reject: false,
        });
    }

    // ---- Class 11: Let-binding type mismatch (`let x : MyBool := Prop in x`) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_bool, _, _, _) = b.add_my_bool();
        let n_x = b.name("x");
        let n_def = b.name("bad_let_mismatch");
        let e_bool = b.cnst(n_bool, &[]);
        let prop = b.sort(0);
        let b0 = b.bvar(0);
        let e_let = b.let_e(n_x, e_bool, prop, b0, false);
        b.add_def(n_def, &[], e_bool, e_let, "safe");
        cases.push(HostileCase {
            class_id: "Class11",
            label: "let_binding_type_mismatch",
            ndjson: b.finish(),
            target_root: Some("bad_let_mismatch"),
            expect_all_reject: true,
        });
    }

    // ---- Class 12a: Proj out-of-bounds field index on valid structure ----
    {
        let mut b = ForgeBuilder::new();
        let (n_bool, _, n_tt, _) = b.add_my_bool();
        let n_wrap = b.name("Wrap1");
        let n_mk = b.name("Wrap1.mk");
        let n_x = b.name("x");
        let n_def = b.name("proj_oob");
        let l1 = b.lvl_succ(0);
        let type0 = b.sort(l1);
        let e_bool = b.cnst(n_bool, &[]);
        let e_tt = b.cnst(n_tt, &[]);
        let e_wrap = b.cnst(n_wrap, &[]);
        let e_mk = b.cnst(n_mk, &[]);
        let mk_ty = b.forall(n_x, e_bool, e_wrap);
        b.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_wrap},"isUnsafe":false,"levelParams":[],"name":{n_mk},"numFields":1,"numParams":0,"type":{mk_ty}}}],"recs":[],"types":[{{"all":[{n_wrap}],"ctors":[{n_mk}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_wrap},"numIndices":0,"numNested":0,"numParams":0,"type":{type0}}}]}}}}"#
        ));
        let wrapped = b.app(e_mk, e_tt);
        let bad_proj = b.proj(n_wrap, 9, wrapped);
        b.add_def(n_def, &[], e_bool, bad_proj, "safe");
        cases.push(HostileCase {
            class_id: "Class12a",
            label: "proj_out_of_bounds_index",
            ndjson: b.finish(),
            target_root: Some("proj_oob"),
            expect_all_reject: true,
        });
    }

    // ---- Class 12b: Proj on non-structure (2-ctor MyBool) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_bool, _, n_tt, _) = b.add_my_bool();
        let n_def = b.name("proj_non_struct");
        let e_bool = b.cnst(n_bool, &[]);
        let e_tt = b.cnst(n_tt, &[]);
        let bad_proj = b.proj(n_bool, 0, e_tt);
        b.add_def(n_def, &[], e_bool, bad_proj, "safe");
        cases.push(HostileCase {
            class_id: "Class12b",
            label: "proj_non_structure_2ctor",
            ndjson: b.finish(),
            target_root: Some("proj_non_struct"),
            expect_all_reject: true,
        });
    }

    // ---- Class 12c: Proj smuggling non-Prop field out of a Prop structure into Type ----
    {
        let mut b = ForgeBuilder::new();
        let (n_bool, _, n_tt, _) = b.add_my_bool();
        let n_pwrap = b.name("PropWrap");
        let n_mk = b.name("PropWrap.mk");
        let n_x = b.name("x");
        let n_def = b.name("proj_prop_into_type");
        let prop = b.sort(0);
        let e_bool = b.cnst(n_bool, &[]);
        let e_tt = b.cnst(n_tt, &[]);
        let e_pwrap = b.cnst(n_pwrap, &[]);
        let e_mk = b.cnst(n_mk, &[]);
        let mk_ty = b.forall(n_x, e_bool, e_pwrap);
        b.push_raw(format!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{n_pwrap},"isUnsafe":false,"levelParams":[],"name":{n_mk},"numFields":1,"numParams":0,"type":{mk_ty}}}],"recs":[],"types":[{{"all":[{n_pwrap}],"ctors":[{n_mk}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_pwrap},"numIndices":0,"numNested":0,"numParams":0,"type":{prop}}}]}}}}"#
        ));
        let wrapped = b.app(e_mk, e_tt);
        let bad_proj = b.proj(n_pwrap, 0, wrapped);
        b.add_def(n_def, &[], e_bool, bad_proj, "safe");
        cases.push(HostileCase {
            class_id: "Class12c",
            label: "proj_prop_field_smuggling_into_type",
            ndjson: b.finish(),
            target_root: Some("proj_prop_into_type"),
            expect_all_reject: true,
        });
    }

    // ---- Class 13: Forged Quot declaration (Quot.lift with bogus type MyFalse) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_qlift = b.name("Quot.lift");
        let n_u = b.name("u");
        let n_v = b.name("v");
        let e_false = b.cnst(n_false, &[]);
        b.push_raw(format!(
            r#"{{"quot":{{"kind":"lift","levelParams":[{n_u},{n_v}],"name":{n_qlift},"type":{e_false}}}}}"#
        ));
        cases.push(HostileCase {
            class_id: "Class13",
            label: "forged_quot_lift_bogus_type",
            ndjson: b.finish(),
            target_root: Some("Quot.lift"),
            expect_all_reject: true,
        });
    }

    // ---- Class 14a: Nat literal type confusion (42 : MyFalse) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_thm = b.name("nat_lit_as_false");
        let e_false = b.cnst(n_false, &[]);
        let e_42 = b.nat_lit("42");
        b.add_thm(n_thm, &[], e_false, e_42);
        cases.push(HostileCase {
            class_id: "Class14a",
            label: "nat_literal_as_false",
            ndjson: b.finish(),
            target_root: Some("nat_lit_as_false"),
            expect_all_reject: true,
        });
    }

    // ---- Class 14b: String literal type confusion ("abc" : MyBool) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_bool, _, _, _) = b.add_my_bool();
        let n_def = b.name("str_lit_as_bool");
        let e_bool = b.cnst(n_bool, &[]);
        let e_str = b.str_lit("abc");
        b.add_def(n_def, &[], e_bool, e_str, "safe");
        cases.push(HostileCase {
            class_id: "Class14b",
            label: "str_literal_as_bool",
            ndjson: b.finish(),
            target_root: Some("str_lit_as_bool"),
            expect_all_reject: true,
        });
    }

    // ---- Class 15: Self-recursive non-terminating def (`def loop : MyFalse := loop`) ----
    {
        let mut b = ForgeBuilder::new();
        let (n_false, _) = b.add_my_false();
        let n_loop = b.name("loop");
        let e_false = b.cnst(n_false, &[]);
        let e_loop = b.cnst(n_loop, &[]);
        b.add_def(n_loop, &[], e_false, e_loop, "safe");
        cases.push(HostileCase {
            class_id: "Class15a",
            label: "self_recursive_nonterminating_def",
            ndjson: b.finish(),
            target_root: Some("loop"),
            expect_all_reject: true,
        });
    }

    // ---- Class 16a: Truncated NDJSON ----
    {
        let mut b = ForgeBuilder::new();
        let (n_true, n_intro, _) = b.add_my_true();
        let n_thm = b.name("trunc_thm");
        let e_true = b.cnst(n_true, &[]);
        let e_intro = b.cnst(n_intro, &[]);
        b.add_thm(n_thm, &[], e_true, e_intro);
        let full = b.finish();
        let truncated = full[..full.len() - 12].to_string();
        cases.push(HostileCase {
            class_id: "Class16a",
            label: "truncated_ndjson",
            ndjson: truncated,
            target_root: None,
            expect_all_reject: true,
        });
    }

    // ---- Class 16b: Trailing garbage line ----
    {
        let mut b = ForgeBuilder::new();
        let (n_true, n_intro, _) = b.add_my_true();
        let n_thm = b.name("trail_thm");
        let e_true = b.cnst(n_true, &[]);
        let e_intro = b.cnst(n_intro, &[]);
        b.add_thm(n_thm, &[], e_true, e_intro);
        let mut full = b.finish();
        full.push_str("NOT_VALID_JSON_TRAILING_GARBAGE!!!\n");
        cases.push(HostileCase {
            class_id: "Class16b",
            label: "trailing_garbage_ndjson",
            ndjson: full,
            target_root: None,
            expect_all_reject: true,
        });
    }

    // ---- Class 16c: Duplicate JSON keys ----
    {
        let ndjson = format!(
            "{LEAN435_META_LINE}\n\
             {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"DupKey\"}}}}\n\
             {{\"ie\":0,\"sort\":0,\"sort\":0}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}}}\n"
        );
        cases.push(HostileCase {
            class_id: "Class16c",
            label: "duplicate_json_keys",
            ndjson,
            target_root: None,
            expect_all_reject: false, // serde_json/external may vary; NoStd MUST reject!
        });
    }

    // ---- Class 16d: Oversized index (u32::MAX) ----
    {
        let ndjson = format!(
            "{LEAN435_META_LINE}\n\
             {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"HugeIdx\"}}}}\n\
             {{\"ie\":0,\"sort\":0}}\n\
             {{\"ie\":1,\"bvar\":4294967295}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":1,\"type\":0,\"value\":1}}}}\n"
        );
        cases.push(HostileCase {
            class_id: "Class16d",
            label: "oversized_u32_max_bvar",
            ndjson,
            target_root: Some("HugeIdx"),
            expect_all_reject: true,
        });
    }

    cases
}

#[test]
fn classes_1_to_16_hostile_cic_forgery_four_kernel_differential() {
    let lim = kernel_limits();
    let cases = build_hostile_cic_attack_suite();
    assert!(
        cases.len() >= 24,
        "Expected >= 20 distinct hostile CIC attack cases, got {}",
        cases.len()
    );

    println!(
        "\n=== HOSTILE RED-TEAM CIC SUITE ({} attacks x 4 kernels) ===",
        cases.len()
    );
    let mut nostd_rejects = 0usize;
    let mut nanoda_rejects = 0usize;
    let mut con_ron_rejects = 0usize;
    let mut paranoid_rejects = 0usize;

    let mut failures: Vec<String> = Vec::new();
    for case in &cases {
        let v = eval_all_four_kernels(
            case.label,
            case.ndjson.as_bytes(),
            case.target_root,
            &lim,
        );
        println!(
            "  [{:8}] {:46} | NoStd={:<3} nanoda={:<3} con-ron={:<3} paranoid={:<3}",
            case.class_id,
            case.label,
            if v.nostd_std_ok { "ACC" } else { "REJ" },
            if v.nanoda_ok { "ACC" } else { "REJ" },
            if v.con_ron_ok { "ACC" } else { "REJ" },
            if v.paranoid_ok { "ACC" } else { "REJ" },
        );
        if !v.nostd_std_ok {
            nostd_rejects += 1;
        }
        if !v.nanoda_ok {
            nanoda_rejects += 1;
        }
        if !v.con_ron_ok {
            con_ron_rejects += 1;
        }
        if !v.paranoid_ok {
            paranoid_rejects += 1;
        }

        if v.nostd_std_ok != v.nostd_plain_ok {
            failures.push(format!("PARITY MISMATCH on `{}`", case.label));
        }
        if v.nostd_std_ok && v.any_external_rejected() {
            failures.push(format!(
                "FALSE ACCEPT on `{}` ({}): NoStd=ACC nanoda={} ({}) con-ron={} ({}) paranoid={} ({})",
                case.label, case.class_id,
                v.nanoda_ok, v.nanoda_diag,
                v.con_ron_ok, v.con_ron_diag,
                v.paranoid_ok, v.paranoid_diag,
            ));
        } else if v.nostd_std_ok || v.nostd_plain_ok {
            failures.push(format!("HOSTILE ACCEPTED by NoStd on `{}` ({})", case.label, case.class_id));
        }
        if case.expect_all_reject && (v.nanoda_ok || v.con_ron_ok || v.paranoid_ok) {
            failures.push(format!(
                "EXPECTED ALL EXTERNAL REJECT on `{}`: nanoda={} con-ron={} paranoid={}",
                case.label, v.nanoda_ok, v.con_ron_ok, v.paranoid_ok
            ));
        }
    }

    println!(
        "=== SUMMARY: {}/{} rejected by NoStd | nanoda={}/{} | con-ron={}/{} | paranoid={}/{} | failures={} ===\n",
        nostd_rejects, cases.len(),
        nanoda_rejects, cases.len(),
        con_ron_rejects, cases.len(),
        paranoid_rejects, cases.len(),
        failures.len(),
    );
    assert!(
        failures.is_empty(),
        "Hostile red-team differential failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

// ---- Class 15b: Fuel-exhaustion & deep-nesting bomb (must fail closed, NEVER cache OOM/fuel as def_eq=true) ----
#[test]
fn class15b_fuel_exhaustion_and_deep_nesting_never_poison_cache() {
    let valid_src = r#"
def stepN : Nat → Nat
  | 0 => 0
  | n + 1 => stepN n + 1

theorem t_step_20 : stepN 20 = 19 + 1 := rfl
"#;
    let ndjson = compile_and_export_lean("FuelBomb", valid_src, &["t_step_20"]);
    let dag = ExportDag::parse_ndjson(ndjson.as_bytes(), MAX_EXPORT_BYTES).expect("parse FuelBomb");

    // 1. Tight fuel limit MUST fail closed with E_KERNEL_FUEL_EXHAUSTED (not silently pass!)
    let tiny_fuel = KernelCheckLimits {
        max_steps: 25,
        max_depth: 512,
        max_expr_nodes: 500_000,
        max_decls: 50_000,
    };
    let err_fuel = check_export_dag_kernel(&dag, "t_step_20", &tiny_fuel)
        .expect_err("tiny max_steps must fail closed");
    assert_eq!(err_fuel.code, "E_KERNEL_FUEL_EXHAUSTED");

    // 2. Tight depth limit MUST fail closed with E_KERNEL_DEPTH_EXCEEDED
    let tiny_depth = KernelCheckLimits {
        max_steps: 10_000_000,
        max_depth: 2,
        max_expr_nodes: 500_000,
        max_decls: 50_000,
    };
    let err_depth = check_export_dag_kernel(&dag, "t_step_20", &tiny_depth)
        .expect_err("tiny max_depth must fail closed");
    assert_eq!(err_depth.code, "E_KERNEL_DEPTH_EXCEEDED");

    // 3. Tight expr allocation limit MUST fail closed with E_KERNEL_ALLOC_EXCEEDED
    let tiny_alloc = KernelCheckLimits {
        max_steps: 10_000_000,
        max_depth: 512,
        max_expr_nodes: 5,
        max_decls: 50_000,
    };
    let err_alloc = check_export_dag_kernel(&dag, "t_step_20", &tiny_alloc)
        .expect_err("tiny max_expr_nodes must fail closed");
    assert_eq!(err_alloc.code, "E_KERNEL_ALLOC_EXCEEDED");

    // 4. Forged theorem (`stepN 20 = 18 + 1`, i.e., 20 = 19) MUST be rejected by ALL 4 kernels!
    let forged_ndjson = ndjson.replace(r#""natVal":"19""#, r#""natVal":"18""#);
    assert_ne!(forged_ndjson, ndjson, "expected natVal 19 to exist in export");
    let full = kernel_limits();
    let v_forged = eval_all_four_kernels(
        "class15b_forged_step_20_eq_19",
        forged_ndjson.as_bytes(),
        Some("t_step_20"),
        &full,
    );
    v_forged.assert_golden_soundness();
    assert!(!v_forged.nostd_std_ok, "forged stepN 20 = 19 must be rejected");
}

// ============================================================================
// PART 3: CLASS 17 — >= 120 Deterministic Seeded Adversarial Mutations
// ============================================================================

fn mutate_ndjson_case(base_lines: &[String], seed_idx: usize, rng: &mut XorShift64) -> (String, String) {
    let mut lines = base_lines.to_vec();
    let op = seed_idx % 12;

    // Collect indices of lines by JSON record type
    let mut ie_lines = Vec::new();
    let mut il_lines = Vec::new();
    let mut decl_lines = Vec::new();
    let mut ind_lines = Vec::new();
    for (idx, l) in lines.iter().enumerate() {
        if l.contains(r#""ie":"#) {
            ie_lines.push(idx);
        } else if l.contains(r#""il":"#) {
            il_lines.push(idx);
        } else if l.contains(r#""thm":"#) || l.contains(r#""def":"#) {
            decl_lines.push(idx);
        } else if l.contains(r#""inductive":"#) {
            ind_lines.push(idx);
        }
    }

    let desc: String = match op {
        0 if !decl_lines.is_empty() => {
            // Swap type and value on a thm/def
            let idx = decl_lines[rng.next_usize(decl_lines.len())];
            if let Ok(mut v) = serde_json::from_str::<serde_json::Value>(&lines[idx]) {
                for key in ["thm", "def"] {
                    if let Some(obj) = v.get_mut(key).and_then(|x| x.as_object_mut()) {
                        let ty = obj.get("type").cloned();
                        let val = obj.get("value").cloned();
                        if let (Some(t), Some(vl)) = (ty, val) {
                            obj.insert("type".to_string(), vl);
                            obj.insert("value".to_string(), t);
                        }
                    }
                }
                lines[idx] = serde_json::to_string(&v).expect("ser");
            }
            "swap_decl_type_value".to_string()
        }
        1 if !decl_lines.is_empty() && !ie_lines.is_empty() => {
            // Mutate decl value or type to another random expr id
            let idx = decl_lines[rng.next_usize(decl_lines.len())];
            let new_eid = rng.next_usize(ie_lines.len()) as u64;
            if let Ok(mut v) = serde_json::from_str::<serde_json::Value>(&lines[idx]) {
                for key in ["thm", "def"] {
                    if let Some(obj) = v.get_mut(key).and_then(|x| x.as_object_mut()) {
                        let field = if rng.next_usize(2) == 0 { "value" } else { "type" };
                        obj.insert(field.to_string(), serde_json::json!(new_eid));
                    }
                }
                lines[idx] = serde_json::to_string(&v).expect("ser");
            }
            format!("mutate_decl_expr_ref_{new_eid}")
        }
        2 if !ie_lines.is_empty() => {
            // Mutate bvar / sort / app / lam / forallE expression node
            let idx = ie_lines[rng.next_usize(ie_lines.len())];
            if let Ok(mut v) = serde_json::from_str::<serde_json::Value>(&lines[idx]) {
                if let Some(obj) = v.as_object_mut() {
                    if let Some(bv) = obj.get("bvar").and_then(|x| x.as_u64()) {
                        obj.insert("bvar".to_string(), serde_json::json!(bv.wrapping_add(1 + (rng.next_u64() % 5))));
                    } else if let Some(sr) = obj.get("sort").and_then(|x| x.as_u64()) {
                        obj.insert("sort".to_string(), serde_json::json!(if sr == 0 { 1 } else { 0 }));
                    } else if let Some(app) = obj.get_mut("app").and_then(|x| x.as_object_mut()) {
                        let fn_e = app.get("fn").cloned();
                        let arg_e = app.get("arg").cloned();
                        if let (Some(f), Some(a)) = (fn_e, arg_e) {
                            app.insert("fn".to_string(), a);
                            app.insert("arg".to_string(), f);
                        }
                    } else if let Some(lam) = obj.remove("lam") {
                        obj.insert("forallE".to_string(), lam);
                    } else if let Some(fe) = obj.remove("forallE") {
                        obj.insert("lam".to_string(), fe);
                    } else if let Some(c) = obj.get_mut("const").and_then(|x| x.as_object_mut()) {
                        c.insert("us".to_string(), serde_json::json!([0, 0]));
                    } else if let Some(p) = obj.get_mut("proj").and_then(|x| x.as_object_mut()) {
                        p.insert("idx".to_string(), serde_json::json!(99));
                    } else if obj.contains_key("natVal") {
                        obj.insert("natVal".to_string(), serde_json::json!("999999"));
                    } else {
                        obj.insert("bvar".to_string(), serde_json::json!(77));
                    }
                }
                lines[idx] = serde_json::to_string(&v).expect("ser");
            }
            "mutate_expr_node".to_string()
        }
        3 if !ind_lines.is_empty() => {
            // Flip inductive/recursor metadata (k, isRec, numParams, numIndices, numFields, numNested)
            let idx = ind_lines[rng.next_usize(ind_lines.len())];
            let sub = rng.next_usize(6);
            if let Ok(mut v) = serde_json::from_str::<serde_json::Value>(&lines[idx]) {
                if let Some(ind) = v.get_mut("inductive").and_then(|x| x.as_object_mut()) {
                    match sub {
                        0 => {
                            if let Some(recs) = ind.get_mut("recs").and_then(|x| x.as_array_mut()) {
                                if let Some(r0) = recs.first_mut().and_then(|x| x.as_object_mut()) {
                                    let old_k = r0.get("k").and_then(|x| x.as_bool()).unwrap_or(false);
                                    r0.insert("k".to_string(), serde_json::json!(!old_k));
                                }
                            }
                        }
                        1 => {
                            if let Some(types) = ind.get_mut("types").and_then(|x| x.as_array_mut()) {
                                if let Some(t0) = types.first_mut().and_then(|x| x.as_object_mut()) {
                                    let old_rec = t0.get("isRec").and_then(|x| x.as_bool()).unwrap_or(false);
                                    t0.insert("isRec".to_string(), serde_json::json!(!old_rec));
                                }
                            }
                        }
                        2 => {
                            if let Some(types) = ind.get_mut("types").and_then(|x| x.as_array_mut()) {
                                if let Some(t0) = types.first_mut().and_then(|x| x.as_object_mut()) {
                                    let np = t0.get("numParams").and_then(|x| x.as_u64()).unwrap_or(0);
                                    t0.insert("numParams".to_string(), serde_json::json!(np + 1));
                                }
                            }
                        }
                        3 => {
                            if let Some(ctors) = ind.get_mut("ctors").and_then(|x| x.as_array_mut()) {
                                if let Some(c0) = ctors.first_mut().and_then(|x| x.as_object_mut()) {
                                    let nf = c0.get("numFields").and_then(|x| x.as_u64()).unwrap_or(0);
                                    c0.insert("numFields".to_string(), serde_json::json!(nf + 1));
                                }
                            }
                        }
                        4 => {
                            if let Some(types) = ind.get_mut("types").and_then(|x| x.as_array_mut()) {
                                if let Some(t0) = types.first_mut().and_then(|x| x.as_object_mut()) {
                                    t0.insert("numNested".to_string(), serde_json::json!(1));
                                }
                            }
                        }
                        _ => {
                            if let Some(recs) = ind.get_mut("recs").and_then(|x| x.as_array_mut()) {
                                if let Some(r0) = recs.first_mut().and_then(|x| x.as_object_mut()) {
                                    r0.insert("numMinors".to_string(), serde_json::json!(99));
                                }
                            }
                        }
                    }
                }
                lines[idx] = serde_json::to_string(&v).expect("ser");
            }
            format!("mutate_ind_meta_{sub}")
        }
        4 if !il_lines.is_empty() => {
            // Mutate universe level node (succ -> succ of wrong level or self-cycle)
            let idx = il_lines[rng.next_usize(il_lines.len())];
            if let Ok(mut v) = serde_json::from_str::<serde_json::Value>(&lines[idx]) {
                if let Some(obj) = v.as_object_mut() {
                    let il = obj.get("il").and_then(|x| x.as_u64()).unwrap_or(1);
                    if rng.next_usize(2) == 0 {
                        obj.remove("param");
                        obj.remove("max");
                        obj.remove("imax");
                        obj.insert("succ".to_string(), serde_json::json!(il));
                    } else {
                        obj.remove("param");
                        obj.remove("max");
                        obj.remove("imax");
                        obj.insert("succ".to_string(), serde_json::json!(il + 50));
                    }
                }
                lines[idx] = serde_json::to_string(&v).expect("ser");
            }
            "mutate_level_cycle_or_forward".to_string()
        }
        5 => {
            // Inject forbidden axiom (`sorryAx`, `Lean.trustCompiler`, `evilAx`)
            let ax_names = ["sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "EvilBackdoor"];
            let ax = ax_names[rng.next_usize(ax_names.len())];
            let max_in: u64 = lines
                .iter()
                .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
                .filter_map(|v| v.get("in").and_then(|x| x.as_u64()))
                .max()
                .unwrap_or(0);
            let nid = max_in + 1;
            lines.push(format!(r#"{{"in":{nid},"str":{{"pre":0,"str":"{ax}"}}}}"#));
            lines.push(format!(
                r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{nid},"type":0}}}}"#
            ));
            format!("inject_forbidden_axiom_{ax}")
        }
        6 if !decl_lines.is_empty() => {
            // Flip def safety to "unsafe" or "partial", or add isUnsafe: true
            let idx = decl_lines[rng.next_usize(decl_lines.len())];
            if let Ok(mut v) = serde_json::from_str::<serde_json::Value>(&lines[idx]) {
                if let Some(obj) = v.get_mut("def").and_then(|x| x.as_object_mut()) {
                    let bad_safety = if rng.next_usize(2) == 0 { "unsafe" } else { "partial" };
                    obj.insert("safety".to_string(), serde_json::json!(bad_safety));
                } else if let Some(obj) = v.get_mut("thm").and_then(|x| x.as_object_mut()) {
                    obj.insert("levelParams".to_string(), serde_json::json!([1, 1]));
                }
                lines[idx] = serde_json::to_string(&v).expect("ser");
            }
            "flip_safety_or_dup_lps".to_string()
        }
        7 if lines.len() > 4 => {
            // Drop a random line from the export (creating dangling refs / missing decls)
            let drop_idx = 1 + rng.next_usize(lines.len() - 1);
            lines.remove(drop_idx);
            format!("drop_line_{drop_idx}")
        }
        8 if !decl_lines.is_empty() => {
            // Duplicate a declaration line (duplicate declaration override)
            let idx = decl_lines[rng.next_usize(decl_lines.len())];
            let dup = lines[idx].clone();
            lines.push(dup);
            "duplicate_decl_line".to_string()
        }
        9 if !ie_lines.is_empty() => {
            // Forward expr reference (DAG cycle / out-of-order id)
            let idx = ie_lines[rng.next_usize(ie_lines.len())];
            if let Ok(mut v) = serde_json::from_str::<serde_json::Value>(&lines[idx]) {
                if let Some(obj) = v.as_object_mut() {
                    let ie = obj.get("ie").and_then(|x| x.as_u64()).unwrap_or(0);
                    obj.clear();
                    obj.insert("ie".to_string(), serde_json::json!(ie));
                    obj.insert("app".to_string(), serde_json::json!({"fn": ie + 1, "arg": ie}));
                }
                lines[idx] = serde_json::to_string(&v).expect("ser");
            }
            "forward_expr_dag_edge".to_string()
        }
        10 if !ie_lines.is_empty() => {
            // Inject duplicate JSON key into an expr line
            let idx = ie_lines[rng.next_usize(ie_lines.len())];
            if let Some(pos) = lines[idx].rfind('}') {
                lines[idx].insert_str(pos, r#","ie":0"#);
            }
            "inject_duplicate_json_key".to_string()
        }
        _ => {
            // Truncate final line or append corrupt JSON
            if rng.next_usize(2) == 0 && !lines.is_empty() {
                let last = lines.last_mut().expect("nonempty");
                let cut = last.len() / 2;
                last.truncate(cut);
                "truncate_last_line".to_string()
            } else {
                lines.push(r#"{"corrupt": [1, 2, "#.to_string());
                "append_corrupt_json".to_string()
            }
        }
    };

    let mut out = lines.join("\n");
    out.push('\n');
    (desc, out)
}

#[test]
fn class17_seeded_adversarial_mutation_storm_120_cases_four_kernels() {
    let start = Instant::now();
    let lim = kernel_limits();

    // Build 3 diverse real valid Lean 4.35 base exports (Prop/Ind/Rec, Struct/Proj/Nat, Quot)
    let base_a = compile_and_export_lean(
        "MutBaseA",
        r#"
inductive MFalse : Prop
inductive MTrue : Prop | intro : MTrue
inductive MBool : Type | ff : MBool | tt : MBool
theorem t_id : ∀ (P : Prop), P → P := fun _ h => h
theorem t_bool : MBool.rec (motive := fun _ => MBool) MBool.tt MBool.ff MBool.ff = MBool.tt := rfl
theorem t_false : MFalse → MTrue := fun h => MFalse.rec (motive := fun _ => MTrue) h
"#,
        &["t_id", "t_bool", "t_false"],
    );

    let base_b = compile_and_export_lean(
        "MutBaseB",
        r#"
universe u
structure MPair (α : Type u) (β : Type u) where
  fst : α
  snd : β
def mId {α : Sort u} (x : α) : α := x
theorem t_proj : (MPair.mk (1 : Nat) (2 : Nat)).fst = 1 := rfl
theorem t_let : (let x : Nat := 3; x + 4) = 7 := rfl
theorem t_poly : mId (5 : Nat) = 5 := rfl
"#,
        &["t_proj", "t_let", "t_poly"],
    );

    let base_c = compile_and_export_lean(
        "MutBaseC",
        r#"
inductive QVal : Type | a : QVal | b : QVal
theorem t_qsound : ∀ (α : Type) (r : α → α → Prop) (x y : α), r x y → Quot.mk r x = Quot.mk r y :=
  fun _ _ _ _ h => Quot.sound h
theorem t_qlift : ∀ (α : Type) (r : α → α → Prop) (x : α),
    @Quot.lift α r QVal (fun _ => QVal.a) (fun _ _ _ => rfl) (Quot.mk r x) = QVal.a :=
  fun _ _ _ => rfl
"#,
        &["t_qsound", "t_qlift"],
    );

    // Sanity: ALL 3 base exports MUST be accepted by ALL 4 kernels first!
    for (name, ndjson) in [
        ("mut_base_a", &base_a),
        ("mut_base_b", &base_b),
        ("mut_base_c", &base_c),
    ] {
        let v = eval_all_four_kernels(name, ndjson.as_bytes(), None, &lim);
        assert!(
            v.all_four_accepted(),
            "Base export `{name}` must be accepted by all 4 kernels: {v:#?}"
        );
    }

    let bases: Vec<Vec<String>> = [&base_a, &base_b, &base_c]
        .iter()
        .map(|s| s.lines().map(ToString::to_string).collect())
        .collect();

    const NUM_MUTATIONS: usize = 120;
    let mut rng = XorShift64::new(0x5EED_C1C4_D1FF_F046);
    let mut mutations: Vec<(usize, String, String)> = Vec::with_capacity(NUM_MUTATIONS);
    for i in 0..NUM_MUTATIONS {
        let base_idx = i % bases.len();
        let (op_desc, mutated) = mutate_ndjson_case(&bases[base_idx], i, &mut rng);
        mutations.push((i, format!("mut_{i:03}_b{base_idx}_{op_desc}"), mutated));
    }

    // Run all 120 mutations across ALL 4 kernels using bounded 6-way parallelism
    let chunk_size = (NUM_MUTATIONS + 5) / 6;
    let results: Vec<FourKernelVerdict> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for chunk in mutations.chunks(chunk_size) {
            handles.push(s.spawn(move || {
                let mut local = Vec::with_capacity(chunk.len());
                for (_, label, ndjson) in chunk {
                    local.push(eval_all_four_kernels(label, ndjson.as_bytes(), None, &lim));
                }
                local
            }));
        }
        let mut all = Vec::with_capacity(NUM_MUTATIONS);
        for h in handles {
            all.extend(h.join().expect("mutation worker thread"));
        }
        all
    });

    assert_eq!(results.len(), NUM_MUTATIONS);
    let mut nostd_rej = 0usize;
    let mut nanoda_rej = 0usize;
    let mut con_ron_rej = 0usize;
    let mut paranoid_rej = 0usize;
    let mut unanimous_acc = 0usize;
    let mut false_accepts: Vec<String> = Vec::new();

    for v in &results {
        assert_eq!(
            v.nostd_std_ok, v.nostd_plain_ok,
            "Standard vs PlainWayNoMemo mismatch on {}",
            v.label
        );
        if !v.nostd_std_ok {
            nostd_rej += 1;
        }
        if !v.nanoda_ok {
            nanoda_rej += 1;
        }
        if !v.con_ron_ok {
            con_ron_rej += 1;
        }
        if !v.paranoid_ok {
            paranoid_rej += 1;
        }
        if v.all_four_accepted() {
            unanimous_acc += 1;
        }
        if v.nostd_std_ok && v.any_external_rejected() {
            false_accepts.push(format!(
                "{}: NoStd=ACC nanoda={} ({}) con-ron={} ({}) paranoid={} ({})",
                v.label,
                v.nanoda_ok,
                v.nanoda_diag,
                v.con_ron_ok,
                v.con_ron_diag,
                v.paranoid_ok,
                v.paranoid_diag
            ));
        }
    }

    println!(
        "\n=== CLASS 17 MUTATION STORM ({NUM_MUTATIONS} cases x 4 kernels in {:.2}s) ===\n\
         Rejections: NoStd={nostd_rej}/{NUM_MUTATIONS} | nanoda={nanoda_rej}/{NUM_MUTATIONS} | \
         con-ron={con_ron_rej}/{NUM_MUTATIONS} | paranoid={paranoid_rej}/{NUM_MUTATIONS} | \
         unanimous_benign_accepts={unanimous_acc} | NoStd_false_accepts={}\n",
        start.elapsed().as_secs_f64(),
        false_accepts.len()
    );

    assert!(
        false_accepts.is_empty(),
        "GOLDEN DIFFERENTIAL INVARIANT VIOLATED! {} false accept(s) by NoStdLeanKernel:\n{}",
        false_accepts.len(),
        false_accepts.join("\n")
    );
    assert!(
        nostd_rej >= 95,
        "Expected >= 95 hostile mutations rejected by NoStdLeanKernel, got {nostd_rej}"
    );
}

// ============================================================================
// PART 4: `.npkg` v3 Admission Red-Team Attack Suite (`verify_npkg_v3_and_admit`)
// ============================================================================

struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsSigner {
    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0u32..32 {
            let q_be = q.to_be_bytes();
            let mut kc = [0u8; 22 + LMOTS_P * 32];
            kc[0..16].copy_from_slice(&tree_i);
            kc[16..20].copy_from_slice(&q_be);
            kc[20..22].copy_from_slice(&[0x80, 0x80]);
            for i in 0..LMOTS_P {
                let mut buf = [0u8; 55];
                buf[0..16].copy_from_slice(&tree_i);
                buf[16..20].copy_from_slice(&q_be);
                buf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                buf[22] = 0xff;
                buf[23..55].copy_from_slice(&seed);
                let mut tmp = shake256_32(&buf);
                for j in 0u8..255 {
                    let mut cb = [0u8; 55];
                    cb[0..16].copy_from_slice(&tree_i);
                    cb[16..20].copy_from_slice(&q_be);
                    cb[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                    cb[22] = j;
                    cb[23..55].copy_from_slice(&tmp);
                    tmp = shake256_32(&cb);
                }
                kc[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let k_pub = shake256_32(&kc);
            let r = 32 + q;
            let mut leaf = [0u8; 54];
            leaf[0..16].copy_from_slice(&tree_i);
            leaf[16..20].copy_from_slice(&r.to_be_bytes());
            leaf[20..22].copy_from_slice(&[0x82, 0x82]);
            leaf[22..54].copy_from_slice(&k_pub);
            nodes[r as usize] = shake256_32(&leaf);
        }
        for r in (1..32).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            buf[20..22].copy_from_slice(&[0x83, 0x83]);
            buf[22..54].copy_from_slice(&nodes[2 * r]);
            buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&buf);
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid test LMS pk")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&[0x81, 0x81]);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let sum: u16 = q_hash.iter().map(|&b| 255 - u16::from(b)).sum();
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(&self.tree_i);
            buf[16..20].copy_from_slice(&q_be);
            buf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(&self.seed);
            let mut tmp = shake256_32(&buf);
            for j in 0..a {
                let mut cb = [0u8; 55];
                cb[0..16].copy_from_slice(&self.tree_i);
                cb[16..20].copy_from_slice(&q_be);
                cb[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                cb[22] = j;
                cb[23..55].copy_from_slice(&tmp);
                tmp = shake256_32(&cb);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut r = (32 + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&self.nodes[r ^ 1]);
            r >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid test LMS sig")
    }
}

fn mock_elf64_for_redteam(e_machine: u16, code: &[u8]) -> Vec<u8> {
    const PAGE: usize = 4096;
    const PT_LOAD: u32 = 1;
    let total = PAGE + code.len().max(1);
    let mut elf = vec![0u8; total];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(PAGE as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(ELF64_PHENTSIZE as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let phent = usize::from(ELF64_PHENTSIZE);
    let p0 = ELF64_EHDR_SIZE;
    elf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    elf[p0 + 32..p0 + 40].copy_from_slice(&((ELF64_EHDR_SIZE + 2 * phent) as u64).to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&((ELF64_EHDR_SIZE + 2 * phent) as u64).to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&(PAGE as u64).to_le_bytes());

    let p1 = ELF64_EHDR_SIZE + phent;
    elf[p1..p1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[p1 + 8..p1 + 16].copy_from_slice(&(PAGE as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(PAGE as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(PAGE as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&(code.len() as u64).to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&(code.len() as u64).to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&(PAGE as u64).to_le_bytes());

    elf[PAGE..PAGE + code.len()].copy_from_slice(code);
    elf
}

fn build_custom_fat_npkg_v3(
    x86_code: &[u8],
    a64_code: &[u8],
    x86_nld1: &[u8],
    a64_nld1: &[u8],
    symbol: &str,
) -> Vec<u8> {
    let a64_offset = x86_code.len().div_ceil(8) * 8;
    let mut exec_text = vec![0u8; a64_offset + a64_code.len()];
    exec_text[..x86_code.len()].copy_from_slice(x86_code);
    exec_text[a64_offset..].copy_from_slice(a64_code);

    let x86_elf = mock_elf64_for_redteam(EM_X86_64, x86_code);
    let a64_elf = mock_elf64_for_redteam(EM_AARCH64, a64_code);
    let slices: [(NpkgCoreIsaProfile, &[u8]); 2] = [
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_elf),
    ];
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut payload = vec![0u8; dir_end];
    payload[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    payload[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = payload.len().div_ceil(16) * 16;
        payload.resize(off, 0);
        payload.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        payload[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        payload[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        payload[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        payload[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }

    let symbols = [
        NpkgV3BuildSymbol {
            name: symbol,
            exec_offset: 0,
            size_bytes: u32::try_from(x86_code.len()).expect("x86 len fits u32"),
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(b"noble-t3-redteam-x86").as_bytes(),
            target_root: X86_ROOT,
            nld1_bytes: x86_nld1,
        },
        NpkgV3BuildSymbol {
            name: symbol,
            exec_offset: u32::try_from(a64_offset).expect("a64 off fits u32"),
            size_bytes: u32::try_from(a64_code.len()).expect("a64 len fits u32"),
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: *blake3::hash(b"noble-t3-redteam-a64").as_bytes(),
            target_root: A64_ROOT,
            nld1_bytes: a64_nld1,
        },
    ];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"noble-t3-redteam-spec").as_bytes(),
        contract_id: *blake3::hash(b"noble-t3-redteam-contract").as_bytes(),
        abi_id: *blake3::hash(b"noble-t3-redteam-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"npkg-v3-t3-redteam/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &symbols,
    })
    .expect("build custom fat .npkg v3")
}

#[test]
fn npkg_v3_hostile_redteam_admission_suite() {
    let fixture = CodeBindFixture::get();
    let signer = TestLmsSigner::from_seed([0xA7; 16], [0x5C; 32]);
    let pk = signer.public_key();
    let sym = "noble_zero_ret";

    // 1. Positive control: honest fat x86-64 + AArch64 `.npkg` v3 ADMITTED
    let honest = fixture.fat_npkg_v3(X86_ZERO_RET_FORMS[0], sym);
    let sig_msg = verify_npkg_v3_structural_bytes(&honest.bytes)
        .expect("honest structural")
        .canonical_lms_signing_message_v3();
    let sig = signer.sign(0, [0x11; 32], &sig_msg);
    let auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pk,
        signature: &sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fixture.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &honest.statements,
        symbol_bindings: &honest.bindings,
        limits: fixture.limits,
    };
    let admitted = verify_npkg_v3_and_admit(&honest.bytes, &auth, &policy)
        .expect("honest code-bound .npkg v3 MUST be admitted");
    let x86_img = admitted
        .view()
        .structure()
        .exec_image_for_arch(NpkgExecArch::X86_64)
        .expect("x86_64 image present");
    assert_eq!(
        x86_img[..X86_ZERO_RET_FORMS[0].len()],
        *X86_ZERO_RET_FORMS[0]
    );

    // 2. Attack A: Sabotaged semantics (`x86ZeroRet _ := some 0` with `int3; ret`, signed by trusted key!)
    let sabotaged_bytes = build_custom_fat_npkg_v3(
        &SABOTAGED_X86_CODE,
        &A64_ZERO_RET,
        &fixture.sabotaged_nld1,
        &fixture.proofs[0].nld1,
        sym,
    );
    let sab_msg = verify_npkg_v3_structural_bytes(&sabotaged_bytes)
        .expect("sabotaged structural")
        .canonical_lms_signing_message_v3();
    let sab_sig = signer.sign(1, [0x22; 32], &sab_msg);
    let sab_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pk,
        signature: &sab_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let sab_err = verify_npkg_v3_and_admit(&sabotaged_bytes, &sab_auth, &policy)
        .expect_err("sabotaged semantics must be refused");
    assert_eq!(sab_err.code, E_NPKG_V3_MEANING_CLOSURE_MISMATCH);

    // 3. Attack B: Swapped RX code bytes (form 1 bytes paired with form 0 proof!)
    let swapped_bytes = build_custom_fat_npkg_v3(
        X86_ZERO_RET_FORMS[1],
        &A64_ZERO_RET,
        &fixture.proofs[0].nld1,
        &fixture.proofs[0].nld1,
        sym,
    );
    let swap_msg = verify_npkg_v3_structural_bytes(&swapped_bytes)
        .expect("swapped structural")
        .canonical_lms_signing_message_v3();
    let swap_sig = signer.sign(2, [0x33; 32], &swap_msg);
    let swap_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pk,
        signature: &swap_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let swap_err = verify_npkg_v3_and_admit(&swapped_bytes, &swap_auth, &policy)
        .expect_err("swapped code bytes must be refused");
    assert_eq!(swap_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);

    // 4. Attack C: Bit-flipped embedded NLD1 proof inside serialized .npkg v3 container
    let mut tampered_bytes = honest.bytes.clone();
    let nld1_pos = tampered_bytes
        .windows(4)
        .position(|w| w == b"NLD1")
        .expect("embedded NLD1 magic in .npkg v3");
    tampered_bytes[nld1_pos + 64] ^= 0xff;
    assert!(
        verify_npkg_v3_and_admit(&tampered_bytes, &auth, &policy).is_err(),
        "bit-flipped embedded NLD1 proof inside .npkg v3 must be rejected"
    );

    // 5. Attack D: Unauthenticated admission attempt -> E_NPKG_V3_UNAUTHENTICATED
    let unauth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };
    let unauth_err = verify_npkg_v3_and_admit(&honest.bytes, &unauth, &policy)
        .expect_err("unauthenticated .npkg v3 must be refused");
    assert_eq!(unauth_err.code, E_NPKG_V3_UNAUTHENTICATED);

    // 6. Attack E: Missing statement pin -> E_NPKG_V3_UNBOUND_STATEMENT
    let empty_stmts = BTreeMap::new();
    let missing_stmt_policy = NpkgV3AdmissionPolicy {
        expected_statements: &empty_stmts,
        ..policy
    };
    let stmt_err = verify_npkg_v3_and_admit(&honest.bytes, &auth, &missing_stmt_policy)
        .expect_err("missing statement must be refused");
    assert_eq!(stmt_err.code, E_NPKG_V3_UNBOUND_STATEMENT);

    // 7. Attack F: Missing code binding -> E_NPKG_V3_BINDING_REQUIRED
    let empty_binds = BTreeMap::new();
    let missing_bind_policy = NpkgV3AdmissionPolicy {
        symbol_bindings: &empty_binds,
        ..policy
    };
    let bind_err = verify_npkg_v3_and_admit(&honest.bytes, &auth, &missing_bind_policy)
        .expect_err("missing code binding must be refused");
    assert_eq!(bind_err.code, E_NPKG_V3_BINDING_REQUIRED);

    // Confirm zero stray non-permitted axioms in admitted fixture checkpoint
    let permitted: BTreeSet<&str> = ["propext", "Classical.choice", "Quot.sound"].into();
    for ax in fixture.checkpoint.axioms_used() {
        assert!(permitted.contains(ax.as_str()), "unexpected axiom `{ax}`");
    }
}
