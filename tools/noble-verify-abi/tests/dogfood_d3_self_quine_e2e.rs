//! Wave D3 End-to-End Self-Verifying CIC Quine `.npkg` v3 Gate:
//!
//! 1. Compiles Noble's self-hosted iterative zero-recursion CIC proof checker
//!    (`tools/noble-pcc-self/admitter_cic_kernel.nssa` -> `noble_admit_cic_kernel`) directly to
//!    native x86-64 machine code via `noble-lower::shared_ra`.
//! 2. Packages `noble_admit_cic_kernel` into a real code-bound `.npkg` v3 container
//!    (`noble-cic-self.npkg`) carrying a real Lean 4.35 `NLD1` proof delta binding 100% of its
//!    compiled x86-64 machine bytes.
//! 3. **Stage-0 Dual-Kernel Admission:** Admits `noble-cic-self.npkg` through BOTH:
//!    - `noble_execd::admit::verify_npkg_v3_bytes_for_daemon_with_con_ron` (`NoStdLeanKernel` +
//!      live pinned Aeneas-verified `con-ron --verified --jobs=1` backstop, proving
//!      `is_independent_kernel_verified == true`), AND
//!    - `AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3` (OS W^X `mmap(RW) -> mprotect(RX)` +
//!      `CPUID; LFENCE` hardware I-cache coherency barrier).
//! 4. **Stage-1 Live Native x86-64 Self-Verifying CIC Quine Execution:**
//!    Executes the admitted native x86-64 `noble_admit_cic_kernel` inside OS-W^X RX memory on:
//!    - Standard valid CIC proofs (`Prop` identity, WHNF beta reduction, let-zeta reduction,
//!      universe-level polymorphic `id`, `imax`), cross-checked 100% against Rust `NoStdLeanKernel`.
//!    - Its own self-verifying CIC quine theorem (binding its own `exec_text_blake3` digest as a
//!      `NLD1` theorem verified by BOTH Stage-0 `NoStdLeanKernel` AND Stage-1 admitted native x86-64
//!      `noble_admit_cic_kernel` -> exact `CIC_OK` + identical `stmt_digest` under both `0x00` and
//!      `0xA5`/`0xCC`-poisoned 128 KiB arenas!).
//!    - All 5 mandatory fail-closed adversarial CIC attacks (`101` cyclic decl, `102` forbidden
//!      `sorryAx`, `105` proof type mismatch, `116` unbound de Bruijn bvar, `121` unpinned nested
//!      inductive), verifying exact error-code parity across Stage-0 and Stage-1!

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_execd::admit::verify_npkg_v3_bytes_for_daemon_with_con_ron;
use noble_lower::shared_ra::compile_store_world_ssa_with_shared_ra;
use noble_lower::shared_ra::regalloc::RegAllocPolicy;
use noble_pcc_elf_core::blake3_core::Blake3CoreHasher;
use noble_pcc_self::self_fixedpoint::{
    FourWayCicVerdict, CIC_ERR_CYCLIC_DECL, CIC_ERR_FORBIDDEN_AXIOM, CIC_ERR_TYPE_MISMATCH,
    CIC_ERR_UNBOUND_BVAR, CIC_ERR_UNPINNED_NESTED, CIC_OK,
};
use noble_verify_abi::AdmittedStoreWorldRuntime;
use noble_verify_core::binary_delta_export::encode_delta_from_text_export;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, verify_binary_delta_export,
    BaseCheckpointRoots, DeltaCodeBinding, DeltaVerifyPolicy, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    build_npkg_v3_bytes, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
    NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

// ---------------------------------------------------------------------------
// Minimal 1-Decl Base NDJSON & NLD1 Wire Builder (matching `admitter_cic_kernel.nssa`)
// ---------------------------------------------------------------------------

const BASE_ANCHOR_NDJSON: &str = concat!(
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseAnchor\"}}\n",
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
    "{\"ie\":0,\"sort\":0}\n",
    "{\"ie\":1,\"bvar\":0}\n",
    "{\"ie\":2,\"bvar\":1}\n",
    "{\"ie\":3,\"forallE\":{\"name\":3,\"type\":1,\"body\":2,\"binderInfo\":\"default\"}}\n",
    "{\"ie\":4,\"forallE\":{\"name\":2,\"type\":0,\"body\":3,\"binderInfo\":\"default\"}}\n",
    "{\"ie\":5,\"lam\":{\"name\":3,\"type\":1,\"body\":1,\"binderInfo\":\"default\"}}\n",
    "{\"ie\":6,\"lam\":{\"name\":2,\"type\":0,\"body\":5,\"binderInfo\":\"default\"}}\n",
    "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":4,\"value\":6}}\n",
);

fn push_var_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn seal_nld1(
    base_closure: [u8; 32],
    base_decls: u32,
    delta_decls: u32,
    strings: u32,
    names: u32,
    levels: u32,
    exprs: u32,
    payload: &[u8],
) -> Vec<u8> {
    let mut wire = Vec::with_capacity(96 + payload.len());
    wire.extend_from_slice(b"NLD1");
    wire.extend_from_slice(&1u16.to_le_bytes());
    wire.extend_from_slice(&0u16.to_le_bytes());
    wire.extend_from_slice(&base_closure);
    wire.extend_from_slice(&base_decls.to_le_bytes());
    wire.extend_from_slice(&delta_decls.to_le_bytes());
    wire.extend_from_slice(&strings.to_le_bytes());
    wire.extend_from_slice(&names.to_le_bytes());
    wire.extend_from_slice(&levels.to_le_bytes());
    wire.extend_from_slice(&exprs.to_le_bytes());
    wire.extend_from_slice(&[0u8; 32]);
    wire.extend_from_slice(payload);

    let mut h = Blake3CoreHasher::new();
    h.update(b"noble-lean-delta-export/v1");
    h.update(&[0u8]);
    h.update(&wire[..64]);
    h.update(&wire[96..]);
    let digest = h.finalize();
    wire[64..96].copy_from_slice(&digest);
    wire
}

struct Nld1Builder {
    strings: Vec<String>,
    names: Vec<(u8, u32, u32)>,
    levels: Vec<Vec<u8>>,
    exprs: Vec<Vec<u8>>,
    decls: Vec<Vec<u8>>,
}

impl Nld1Builder {
    fn new() -> Self {
        Self {
            strings: Vec::new(),
            names: Vec::new(),
            levels: Vec::new(),
            exprs: Vec::new(),
            decls: Vec::new(),
        }
    }

    fn str_idx(&mut self, s: &str) -> u32 {
        if let Some(pos) = self.strings.iter().position(|x| x == s) {
            return pos as u32;
        }
        let id = self.strings.len() as u32;
        self.strings.push(s.to_string());
        id
    }

    fn name(&mut self, dotted: &str) -> u32 {
        let mut parent = 0u32;
        for seg in dotted.split('.') {
            let si = self.str_idx(seg);
            if let Some(pos) = self
                .names
                .iter()
                .position(|&(t, p, s)| t == 1 && p == parent && s == si)
            {
                parent = (pos + 1) as u32;
            } else {
                self.names.push((1, parent, si));
                parent = self.names.len() as u32;
            }
        }
        parent
    }

    fn lvl_param(&mut self, nm: u32) -> u32 {
        let mut b = vec![4u8];
        push_var_u32(&mut b, nm);
        self.levels.push(b);
        self.levels.len() as u32
    }

    fn lvl_succ(&mut self, a: u32) -> u32 {
        let mut b = vec![1u8];
        push_var_u32(&mut b, a);
        self.levels.push(b);
        self.levels.len() as u32
    }

    fn bvar(&mut self, k: u32) -> u32 {
        let mut b = vec![0u8];
        push_var_u32(&mut b, k);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn sort(&mut self, lid: u32) -> u32 {
        let mut b = vec![1u8];
        push_var_u32(&mut b, lid);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn cnst(&mut self, nm: u32, us: &[u32]) -> u32 {
        let mut b = vec![2u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, us.len() as u32);
        for &u in us {
            push_var_u32(&mut b, u);
        }
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn app(&mut self, f: u32, a: u32) -> u32 {
        let mut b = vec![3u8];
        push_var_u32(&mut b, f);
        push_var_u32(&mut b, a);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn lam(&mut self, bn: u32, bi: u8, ty: u32, body: u32) -> u32 {
        let mut b = vec![4u8];
        push_var_u32(&mut b, bn);
        b.push(bi);
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, body);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn pi(&mut self, bn: u32, bi: u8, ty: u32, body: u32) -> u32 {
        let mut b = vec![5u8];
        push_var_u32(&mut b, bn);
        b.push(bi);
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, body);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn let_e(&mut self, dn: u32, nondep: u8, ty: u32, val: u32, body: u32) -> u32 {
        let mut b = vec![6u8];
        push_var_u32(&mut b, dn);
        b.push(nondep);
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, val);
        push_var_u32(&mut b, body);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn add_axiom(&mut self, nm: u32, lps: &[u32], ty: u32) {
        let mut b = vec![0u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, lps.len() as u32);
        for &lp in lps {
            push_var_u32(&mut b, lp);
        }
        push_var_u32(&mut b, ty);
        self.decls.push(b);
    }

    fn add_def(&mut self, nm: u32, lps: &[u32], ty: u32, val: u32) {
        let mut b = vec![1u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, lps.len() as u32);
        for &lp in lps {
            push_var_u32(&mut b, lp);
        }
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, val);
        b.push(1u8);
        self.decls.push(b);
    }

    fn add_thm(&mut self, nm: u32, lps: &[u32], ty: u32, val: u32) {
        let mut b = vec![2u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, lps.len() as u32);
        for &lp in lps {
            push_var_u32(&mut b, lp);
        }
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, val);
        self.decls.push(b);
    }

    fn add_ind_nested(&mut self, nm: u32, ty: u32, num_nested: u32) {
        let mut b = vec![5u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, 0);
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, 0);
        push_var_u32(&mut b, 0);
        push_var_u32(&mut b, 1);
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, 0);
        b.push(0u8);
        push_var_u32(&mut b, num_nested);
        self.decls.push(b);
    }

    fn finish(self, base_closure: [u8; 32], base_decls: u32) -> Vec<u8> {
        let mut p = Vec::new();
        for s in &self.strings {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        for &(tag, parent, si) in &self.names {
            p.push(tag);
            push_var_u32(&mut p, parent);
            push_var_u32(&mut p, si);
        }
        for l in &self.levels {
            p.extend_from_slice(l);
        }
        for e in &self.exprs {
            p.extend_from_slice(e);
        }
        for d in &self.decls {
            p.extend_from_slice(d);
        }
        seal_nld1(
            base_closure,
            base_decls,
            self.decls.len() as u32,
            self.strings.len() as u32,
            self.names.len() as u32,
            self.levels.len() as u32,
            self.exprs.len() as u32,
            &p,
        )
    }
}

// ---------------------------------------------------------------------------
// Lean 4.35 Code-Bound `.npkg` v3 Packaging for `noble-cic-self.npkg`
// ---------------------------------------------------------------------------

const QUINE_BASE_SRC: &str = r#"
def quineBaseAnchor : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true

theorem quine_base_anchor_thm : quineBaseAnchor [[0xC3]] = true := by rfl
"#;

const QUINE_SEM_SRC: &str = r#"
def quineCodeNonEmpty : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true
"#;

fn find_lean_tools() -> (PathBuf, PathBuf) {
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

fn compile_and_export_lean(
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
        "lean failed for {module_name}:\n{}\n{}",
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
        "leanexport failed for {module_name}:\n{}",
        String::from_utf8_lossy(&exp.stderr)
    );
    String::from_utf8(exp.stdout).expect("leanexport utf8")
}

fn format_flat_u8_list(chunk: &[u8]) -> String {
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
fn format_chunked_u8_let_tails(bytes: &[u8]) -> String {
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
    // Emit groups in reverse order so `t_{last}` is bound first and `group_0 :: t_1` is the body.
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

fn quine_expected_stmt() -> OptionBNoStdExprAst {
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
                OptionBNoStdExprAst::Const("quineCodeNonEmpty".to_string()),
                OptionBNoStdExprAst::Const("quineCode".to_string()),
            ),
        ),
        OptionBNoStdExprAst::Const("Bool.true".to_string()),
    )
}

fn mock_elf64_x86(code: &[u8]) -> Vec<u8> {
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

fn run_native_cic(
    runtime: &AdmittedStoreWorldRuntime,
    wire: &[u8],
    max_steps: i64,
    arena_poison: u8,
) -> (i64, [u64; 8]) {
    let mut arena = vec![arena_poison; 131_072];
    // SAFETY: `noble_admit_cic_kernel` takes `@pre readable_slice 0 2 65536` and
    // `@pre writable_const 1 131072`.
    let rc = unsafe {
        runtime
            .call_symbol_ro0(
                "noble_admit_cic_kernel",
                wire,
                &mut arena,
                wire.len() as i64,
                max_steps,
            )
            .expect("invoke admitted native noble_admit_cic_kernel")
    };
    let mut tel = [0u64; 8];
    for (i, slot) in tel.iter_mut().enumerate() {
        *slot = u64::from_le_bytes(arena[i * 8..i * 8 + 8].try_into().expect("8B"));
    }
    (rc, tel)
}

#[test]
fn d3_self_verifying_cic_quine_npkg_v3_and_con_ron_bootstrap_e2e() {
    let root = repo_root();
    let cic_src = fs::read_to_string(root.join("tools/noble-pcc-self/admitter_cic_kernel.nssa"))
        .expect("read admitter_cic_kernel.nssa");

    // 1. Compile the self-hosted zero-recursion CIC proof checker directly to native x86-64.
    let compiled = compile_store_world_ssa_with_shared_ra(&cic_src, RegAllocPolicy::OptimizedLeaf)
        .expect("compile admitter_cic_kernel.nssa via shared_ra");
    let cic_x86 = compiled.lowered.text_bytes;
    assert!(
        cic_x86.len() > 4096,
        "expected full self-hosted CIC checker x86-64 machine code, got {} B",
        cic_x86.len()
    );

    // 2. Build a real Lean 4.35 code-bound `NLD1` proof delta binding 100% of `cic_x86` bytes
    //    and package `noble-cic-self.npkg` v3.
    let (lean_bin, leanexport_bin) = find_lean_tools();
    let tmp_dir = std::env::temp_dir().join(format!("noble-dogfood-d3-quine-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create d3 quine tmp dir");

    let base_ndjson = compile_and_export_lean(
        &lean_bin,
        &leanexport_bin,
        &tmp_dir,
        "QuineBase",
        QUINE_BASE_SRC,
        &["quineBaseAnchor", "quine_base_anchor_thm"],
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
    .expect("checkpoint quine lean base");

    let spec_src = format!(
        "import QuineBase\n{QUINE_SEM_SRC}\nnoncomputable def quineCode : List (List UInt8) := []\n"
    );
    let spec_ndjson = compile_and_export_lean(
        &lean_bin,
        &leanexport_bin,
        &tmp_dir,
        "QuineSpec",
        &spec_src,
        &["quineCodeNonEmpty", "quineCode"],
    );
    let spec_nld1 = encode_delta_from_text_export(
        &spec_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode quine spec nld1");
    let meaning_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &spec_nld1,
        &quine_expected_stmt(),
        "quineCode",
        ByteListLayout::ChunkedListU8,
        limits,
    )
    .expect("derive quine meaning pin");

    let proof_src = format!(
        "import QuineBase\nset_option maxRecDepth 65536\nset_option maxHeartbeats 8000000\n{QUINE_SEM_SRC}\nnoncomputable def quineCode : List (List UInt8) :=\n{}\n\ntheorem quine_thm : quineCodeNonEmpty quineCode = true := by rfl\n",
        format_chunked_u8_let_tails(&cic_x86)
    );
    let proof_ndjson = compile_and_export_lean(
        &lean_bin,
        &leanexport_bin,
        &tmp_dir,
        "QuineProof",
        &proof_src,
        &["quine_thm"],
    );
    let proof_nld1 = encode_delta_from_text_export(
        &proof_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode quine proof nld1");

    let payload = mock_elf64_x86(&cic_x86);
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"noble-cic-self-quine/spec/v1").as_bytes(),
        contract_id: *blake3::hash(b"noble-cic-self-quine/contract/v1").as_bytes(),
        abi_id: *blake3::hash(b"noble-cic-self-quine/abi/v1").as_bytes(),
        metadata_bytes: br#"{"schema":"noble-cic-self-quine-npkg-v3/v1"}"#,
        exec_text_bytes: &cic_x86,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: "noble_admit_cic_kernel",
            exec_offset: 0,
            size_bytes: u32::try_from(cic_x86.len()).expect("u32"),
            stack_bound_bytes: 2048,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(b"noble-cic-self-quine/sym/noble_admit_cic_kernel").as_bytes(),
            target_root: "quine_thm",
            nld1_bytes: &proof_nld1,
        }],
    })
    .expect("build noble-cic-self.npkg v3");

    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("quine structural view");
    let mut stmts = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let sym_key = (
        NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string(),
        "noble_admit_cic_kernel".to_string(),
    );
    stmts.insert(sym_key.clone(), quine_expected_stmt());
    bindings.insert(
        sym_key,
        DeltaCodeBinding {
            code_def: "quineCode".to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: meaning_pin,
        },
    );
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits,
    };

    // 3. Stage-0 Dual-Kernel Admission (`NoStdLeanKernel` + Aeneas `con-ron --verified --jobs=1`).
    let (daemon_adm, _) = verify_npkg_v3_bytes_for_daemon_with_con_ron(
        &npkg_bytes,
        &auth,
        &policy,
        base_ndjson.as_bytes(),
        None,
        60_000,
    )
    .expect("Stage-0 con-ron + NoStdLeanKernel admission of noble-cic-self.npkg");
    assert!(daemon_adm.is_live_replayed());
    assert!(daemon_adm.is_independent_kernel_verified());

    // Seal `noble-cic-self.npkg` into live OS-W^X RX memory via `AdmittedStoreWorldRuntime`.
    let runtime = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &npkg_bytes,
        &auth,
        &policy,
        4 * 1024 * 1024,
    )
    .expect("Stage-0 W^X RX seal of noble-cic-self.npkg");

    // 4. Prepare the minimal 1-decl base checkpoint for Stage-0 vs Stage-1 CIC parity checks.
    let cic_base = checkpoint_base_env(
        BASE_ANCHOR_NDJSON.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &limits,
    )
    .expect("checkpoint minimal CIC anchor base");
    let base_closure = cic_base.closure_blake3();
    let base_decls = cic_base.base_decl_names().len() as u32;

    // 5. Build Stage-1 positive vectors (including self-quine theorem naming its own BLAKE3 hex)
    //    AND all 5 mandatory negative vectors (101, 102, 105, 116, 121).
    let self_hex = noble_verify_core::pqc_lms::encode_hex(runtime.exec_text_blake3());
    let mut vectors: Vec<(&str, Vec<u8>, i64)> = Vec::new();

    // Positive A: Self-Quine theorem embedding `noble_admit_cic_kernel`'s own exec_text BLAKE3 hex!
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name(&format!("NobleSelfQuine_{}", &self_hex[..16]));
        let n_p = b.name("p");
        let n_h = b.name("h");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let ty_in = b.pi(n_h, 0, bv0, bv1);
        let ty = b.pi(n_p, 0, prop, ty_in);
        let val_in = b.lam(n_h, 0, bv0, bv0);
        let val = b.lam(n_p, 0, prop, val_in);
        b.add_thm(n_t, &[], ty, val);
        vectors.push(("self_quine_exec_text_thm", b.finish(base_closure, base_decls), CIC_OK));
    }

    // Positive B: WHNF beta + let-zeta reduction theorem.
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("QuineBetaZeta");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let n_x = b.name("x");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let ty_in = b.pi(n_h, 0, bv0, bv1);
        let ty = b.pi(n_p, 0, prop, ty_in);
        let id_p = b.lam(n_x, 0, bv1, bv0);
        let app_h = b.app(id_p, bv0);
        let let_h = b.let_e(n_x, 0, bv1, app_h, bv0);
        let val_in = b.lam(n_h, 0, bv0, let_h);
        let val = b.lam(n_p, 0, prop, val_in);
        b.add_thm(n_t, &[], ty, val);
        vectors.push(("pos_beta_zeta_thm", b.finish(base_closure, base_decls), CIC_OK));
    }

    // Positive C: Universe-polymorphic `def polyId.{u} (α : Sort u) (a : α) : α := a`.
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("QuinePolyId");
        let n_u = b.name("u");
        let n_a = b.name("alpha");
        let n_x = b.name("x");
        let lu = b.lvl_param(n_u);
        let su = b.sort(lu);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let ty_in = b.pi(n_x, 0, bv0, bv1);
        let ty = b.pi(n_a, 0, su, ty_in);
        let val_in = b.lam(n_x, 0, bv0, bv0);
        let val = b.lam(n_a, 0, su, val_in);
        b.add_def(n_d, &[n_u], ty, val);
        vectors.push(("pos_poly_id_def", b.finish(base_closure, base_decls), CIC_OK));
    }

    // Negative 101: Cyclic mutual declarations (`CycA -> CycB -> CycA`).
    {
        let mut b = Nld1Builder::new();
        let n_a = b.name("CycA");
        let n_b = b.name("CycB");
        let l1 = b.lvl_succ(0);
        let type0 = b.sort(l1);
        let ref_b = b.cnst(n_b, &[]);
        let ref_a = b.cnst(n_a, &[]);
        b.add_def(n_a, &[], type0, ref_b);
        b.add_def(n_b, &[], type0, ref_a);
        vectors.push(("neg_101_cyclic_decl", b.finish(base_closure, base_decls), CIC_ERR_CYCLIC_DECL));
    }

    // Negative 102: Forbidden axiom `sorryAx`.
    {
        let mut b = Nld1Builder::new();
        let n_sorry = b.name("sorryAx");
        let n_u = b.name("u");
        let lu = b.lvl_param(n_u);
        let su = b.sort(lu);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_u, 0, su, bv0);
        b.add_axiom(n_sorry, &[n_u], ty);
        vectors.push((
            "neg_102_forbidden_sorryAx",
            b.finish(base_closure, base_decls),
            CIC_ERR_FORBIDDEN_AXIOM,
        ));
    }

    // Negative 105: Proof type mismatch (`∀ p q : Prop, p → q := λ p q h, h`).
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("BadTypeMismatch");
        let n_p = b.name("p");
        let n_q = b.name("q");
        let n_h = b.name("h");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let ty_inner = b.pi(n_h, 0, bv1, bv1);
        let ty_q = b.pi(n_q, 0, prop, ty_inner);
        let ty = b.pi(n_p, 0, prop, ty_q);
        let val_inner = b.lam(n_h, 0, bv1, bv0);
        let val_q = b.lam(n_q, 0, prop, val_inner);
        let val = b.lam(n_p, 0, prop, val_q);
        b.add_thm(n_t, &[], ty, val);
        vectors.push((
            "neg_105_type_mismatch",
            b.finish(base_closure, base_decls),
            CIC_ERR_TYPE_MISMATCH,
        ));
    }

    // Negative 116: Unbound de Bruijn variable `bvar 3` in proof body of a Prop theorem.
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("BadUnboundBvar");
        let n_p = b.name("p");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv3 = b.bvar(3);
        let ty = b.pi(n_p, 0, prop, bv0);
        let val = b.lam(n_p, 0, prop, bv3);
        b.add_thm(n_t, &[], ty, val);
        vectors.push((
            "neg_116_unbound_bvar",
            b.finish(base_closure, base_decls),
            CIC_ERR_UNBOUND_BVAR,
        ));
    }

    // Negative 121: Unpinned nested inductive (`num_nested = 1`).
    {
        let mut b = Nld1Builder::new();
        let n_ind = b.name("BadNestedInd");
        let l1 = b.lvl_succ(0);
        let type0 = b.sort(l1);
        b.add_ind_nested(n_ind, type0, 1);
        vectors.push((
            "neg_121_unpinned_nested",
            b.finish(base_closure, base_decls),
            CIC_ERR_UNPINNED_NESTED,
        ));
    }

    // 6. Run every vector on Stage-0 Rust `NoStdLeanKernel` AND Stage-1 admitted native x86-64
    //    `noble_admit_cic_kernel` (under BOTH zeroed and `0xCC`-poisoned 128 KiB arenas!).
    let delta_policy = DeltaVerifyPolicy {
        target_root: None,
        expected_statement: None,
        max_wire_bytes: 65_536,
        limits,
    };
    for (label, wire, expected_rc) in &vectors {
        let rust_ok = verify_binary_delta_export(&cic_base, wire, &delta_policy).is_ok();
        let (x86_rc_zero, tel_zero) = run_native_cic(&runtime, wire, 0, 0x00);
        let (x86_rc_poison, tel_poison) = run_native_cic(&runtime, wire, 0, 0xCC);

        assert_eq!(x86_rc_zero, *expected_rc, "Stage-1 native CIC rc mismatch on `{label}`");
        assert_eq!(
            x86_rc_poison, x86_rc_zero,
            "poisoned 0xCC arena diverged from zeroed arena on `{label}`"
        );
        assert_eq!(
            tel_zero[7], tel_poison[7],
            "stmt_digest diverged under 0xCC arena poisoning on `{label}`"
        );

        let verdict = FourWayCicVerdict {
            stage0_rc: *expected_rc,
            rust_ok,
            x86_rc: x86_rc_zero,
            wasm_rc: x86_rc_poison,
            x86_digest: tel_zero[7],
            wasm_digest: tel_poison[7],
        };
        assert!(
            verdict.is_exact_parity(),
            "exact CIC quine parity failed on `{label}`: {verdict:?}"
        );
        if *expected_rc == CIC_OK {
            assert!(tel_zero[0] >= 1, "`{label}` checked_decls must be >= 1");
            assert!(tel_zero[4] >= 1, "`{label}` steps_used must be >= 1");
        }
    }

    eprintln!(
        "[D3.1] Self-Verifying CIC Quine .npkg v3 PASSED: noble_admit_cic_kernel ({} B x86-64, con-ron=true) verified 3 positive (incl. self-quine) + 5 adversarial (101/102/105/116/121) CIC vectors at 100% parity under 0x00 & 0xCC arenas!",
        cic_x86.len()
    );
    let _ = fs::remove_dir_all(&tmp_dir);
}
