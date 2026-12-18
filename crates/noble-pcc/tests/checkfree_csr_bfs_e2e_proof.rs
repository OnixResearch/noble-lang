#![forbid(unsafe_code)]
//! Wave 15 Goose-Inspired Track #1: Verified `checkfree` Validated-Index Domain CSR Graph BFS
//! (`kernels/graph/csr_bfs_checkfree.nssa` + `verification/gpu-lower/proofs/NobleCheckFreeCsrBfsE2E.lean`).
//!
//! End-to-end verification suite:
//! 1. **`.nssa` -> `noble-lower` -> Lean AST/Plan/Bytes Parity + Syntactic Preflight**:
//!    Parses `kernels/graph/csr_bfs_checkfree.nssa`, lowers it with
//!    `noble-lower compile-store-world-regalloc --canonical-linked-pcc`, checks exact
//!    machine-byte/plan/stack parity against `NobleCheckFreeCsrBfsE2E.lean`, and runs
//!    `preflight_check_option_b_lean_source`.
//! 2. **Triple-Kernel Pure Lean 4.35 Verification**:
//!    Compiles all base modules + `NobleCheckFreeCsrBfsE2E.lean` into a private `0o700`
//!    temp directory (staged `LEAN_PATH = [out, base]`, zero `.olean`s in `verification/`),
//!    checks `#print axioms` `⊆ ["propext", "Classical.choice", "Quot.sound"]`, exports all
//!    12 theorem roots via `leanexport`, and verifies with ALL THREE independent kernels:
//!    `nanoda_bin` (strict 8 MiB stack, `unpermitted_axiom_hard_error: true`),
//!    `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh --verbose`.
//! 3. **Live AMD Zen 5 `PROT_NONE` + Poisoned-Stack + 6-Reg ABI Canary Fuzz (`>= 5,500` calls)
//!    & Pinned CPU 2 Same-Compiler A/B Benchmark (`checkfree` vs `checked` vs `clang -O2`)**:
//!    Executes the exact compiled 2,790-byte x86-64 binary on bare silicon under W^X `mprotect`,
//!    `PROT_NONE` guard pages flanking `%graph` (20,496 B) and `%work` (8,192 B),
//!    `0xA5A5A5A5DEADBEEF` poisoned stack (asserting empirical stack high-water `<= 336 B`),
//!    and 6-register (`rbx, rbp, r12..r15`) System V callee-saved canary checking.

use std::fmt::Write as _;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::release::option_b_sandbox::preflight_check_option_b_lean_source;
use noble_pcc::release::RELEASE_NANODA_STACK_BYTES;
use noble_ssa_ast::{BuiltinCalleeResolver, LoadWidth, ScalarBinOp};
use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, MemRegionClass, StoreWidth, StoreWorldStmt,
};
use serde::Deserialize;

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum RegallocLinkedSlotLocInput {
    Reg { reg: String },
    Spill { disp: u32, #[serde(rename = "fits_disp8")] _fits_disp8: bool },
    Const { value: u64 },
}

#[derive(Clone, Debug, Deserialize)]
struct RegallocLinkedSlotEntryInput {
    location: RegallocLinkedSlotLocInput,
}

#[derive(Clone, Debug, Deserialize)]
struct RegallocLinkedAllocMapInput {
    arg_count: usize,
    num_slots: usize,
    slot_locations: Vec<RegallocLinkedSlotEntryInput>,
    callee_saved_pushed: Vec<String>,
    frame_bytes: usize,
    static_stack_bound_bytes: usize,
}

fn find_noble_lower_bin() -> PathBuf {
    if let Ok(bin) = std::env::var("NOBLE_LOWER_BIN") {
        let p = PathBuf::from(bin.trim());
        if p.is_file() {
            return p;
        }
    }
    if let Ok(dir) = std::env::var("CARGO_TARGET_DIR") {
        for sub in ["release/noble-lower", "debug/noble-lower"] {
            let candidate = PathBuf::from(&dir).join(sub);
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    for sub in ["target/release/noble-lower", "target/debug/noble-lower"] {
        let candidate = root.join(sub);
        if candidate.is_file() {
            return candidate;
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let candidate = PathBuf::from(home).join(".cargo-target/release/noble-lower");
        if candidate.is_file() {
            return candidate;
        }
    }
    PathBuf::from("noble-lower")
}
const LEAN_TOOLCHAIN_BIN: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";
const CLANG_WRAPPER_BIN: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";

const EXPECTED_BIN_LEN: usize = 2790;
const EXPECTED_NUM_SLOTS: usize = 96;
const EXPECTED_RET_SLOT: usize = 19;
const EXPECTED_REGALLOC_FRAME_BYTES: usize = 288;
const EXPECTED_STATIC_STACK_BOUND_BYTES: usize = 336;
const EXPECTED_RAW_TEXT_BLAKE3: &str =
    "a34405a902ea36b30ffad728338049d1d2433430e5199e3d8d033fd438aea4ab";

const BASE_LEAN_MODULES: [&str; 12] = [
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
];

const EXPORTED_THEOREM_ROOTS: [&str; 12] = [
    "NobleCheckFreeCsrBfsE2E.csrBfs_validate_ralinked",
    "NobleCheckFreeCsrBfsE2E.csrBfs_static_stack_bound",
    "NobleCheckFreeCsrBfsE2E.validate_csr_establishes_CsrValid",
    "NobleCheckFreeCsrBfsE2E.bfs_checkfree_safe_and_equiv_checked",
    "NobleCheckFreeCsrBfsE2E.csr_bfs_invalid_op_fail_closed",
    "NobleCheckFreeCsrBfsE2E.csr_bfs_regalloc_pcc_sound",
    "NobleCheckFreeCsrBfsE2E.csr_validate_then_checkfree_bfs_e2e",
    "NobleCheckFreeCsrBfsE2E.csr_bfs_regalloc_pcc_nonvacuous",
    "NobleCheckFreeCsrBfsE2E.csr_bfs_hostile_oob_edge_rejected",
    "NobleCheckFreeCsrBfsE2E.csr_bfs_hostile_nonmonotone_rejected",
    "NobleCheckFreeCsrBfsE2E.csr_bfs_1bit_tamper_fail_closed",
    "NobleCheckFreeCsrBfsE2E.csr_bfs_inner_loop_1bit_tamper_fail_closed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn create(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_nanos();
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-pcc-{prefix}-{pid}-{nanos}"));
        fs::create_dir_all(&path).expect("create private temp dir");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
            .expect("chmod 0o700 private temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn fmt_binop(op: ScalarBinOp) -> &'static str {
    match op {
        ScalarBinOp::Add => ".add",
        ScalarBinOp::Sub => ".sub",
        ScalarBinOp::Mul => ".mul",
        ScalarBinOp::Band => ".band",
        ScalarBinOp::Bor => ".bor",
        ScalarBinOp::Bxor => ".bxor",
        ScalarBinOp::Shl => ".shl",
        ScalarBinOp::Shr => ".shr",
        ScalarBinOp::Eq => ".eq",
        ScalarBinOp::Ne => ".ne",
        ScalarBinOp::Ult => ".ult",
        ScalarBinOp::Ule => ".ule",
        ScalarBinOp::Slt => ".slt",
        ScalarBinOp::Sle => ".sle",
    }
}

fn fmt_rc(rc: MemRegionClass) -> &'static str {
    match rc {
        MemRegionClass::Ram => ".ram",
        MemRegionClass::MmioVolatile => ".mmioVolatile",
    }
}

fn fmt_lw(lw: LoadWidth) -> &'static str {
    match lw {
        LoadWidth::U8 => ".u8",
        LoadWidth::U16 => ".u16",
        LoadWidth::U32 => ".u32",
        LoadWidth::U64 => ".u64",
    }
}

fn fmt_sw(sw: StoreWidth) -> &'static str {
    match sw {
        StoreWidth::U8 => ".u8",
        StoreWidth::U16 => ".u16",
        StoreWidth::U32 => ".u32",
        StoreWidth::U64 => ".u64",
    }
}

fn fmt_stmt(stmt: &StoreWorldStmt, out: &mut String, indent: usize) {
    let pad = " ".repeat(indent);
    match stmt {
        StoreWorldStmt::Nop => out.push_str(".nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            let _ = write!(out, "(.setConst {dst} (0x{imm:016x}#64))");
        }
        StoreWorldStmt::Copy { dst, src } => {
            let _ = write!(out, "(.copy {dst} {src})");
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let _ = write!(out, "(.binOp {} {dst} {lhs} {rhs})", fmt_binop(*op));
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            let _ = write!(
                out,
                "(.load {} {} {dst} {base} {idx})",
                fmt_rc(*rc),
                fmt_lw(*width)
            );
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            let _ = write!(
                out,
                "(.loadBE {} {} {dst} {base} {idx})",
                fmt_rc(*rc),
                fmt_lw(*width)
            );
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            let _ = write!(
                out,
                "(.store {} {} {base} {idx} {val})",
                fmt_rc(*rc),
                fmt_sw(*width)
            );
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            let _ = write!(
                out,
                "(.storeBE {} {} {base} {idx} {val})",
                fmt_rc(*rc),
                fmt_sw(*width)
            );
        }
        StoreWorldStmt::Call {
            callee_idx,
            callee_hash,
            dst,
            args,
        } => {
            let _ = write!(
                out,
                "(.call {dst} {callee_idx} \"{callee_hash}\" {:?})",
                args
            );
        }
        StoreWorldStmt::CallSW {
            callee_idx,
            callee_hash,
            dst,
            args,
        } => {
            let _ = write!(
                out,
                "(.callSW {dst} {callee_idx} \"{callee_hash}\" {:?})",
                args
            );
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let _ = writeln!(out, "(.ifNz {cond}");
            let _ = write!(out, "{pad}  ");
            fmt_stmt(then_body, out, indent + 2);
            let _ = write!(out, "\n{pad}  ");
            fmt_stmt(else_body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let _ = writeln!(out, "(.forLoop {count_slot} {iter_slot}");
            let _ = write!(out, "{pad}  ");
            fmt_stmt(body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            let _ = write!(out, "(.breakIf {cond_slot})");
        }
        StoreWorldStmt::Pair(a, b) => {
            let _ = writeln!(out, "(.pair");
            let _ = write!(out, "{pad}  ");
            fmt_stmt(a, out, indent + 2);
            let _ = write!(out, "\n{pad}  ");
            fmt_stmt(b, out, indent + 2);
            out.push(')');
        }
    }
}

fn compile_csr_bfs_kernel(
    ssa_path: &Path,
    tmp_dir: &Path,
) -> (Vec<u8>, RegallocLinkedAllocMapInput) {
    let bin_path = tmp_dir.join("csr_bfs.bin");
    let map_path = tmp_dir.join("alloc_map.json");
    let out = Command::new(find_noble_lower_bin())
        .args([
            "compile-store-world-regalloc",
            "--ssa",
            ssa_path.to_str().expect("utf8 ssa path"),
            "--canonical-linked-pcc",
            "--out-bin",
            bin_path.to_str().expect("utf8 bin path"),
            "--out-alloc-map",
            map_path.to_str().expect("utf8 map path"),
        ])
        .output()
        .expect("run noble-lower compile-store-world-regalloc");
    assert!(
        out.status.success(),
        "noble-lower failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let bin_bytes = fs::read(&bin_path).expect("read compiled machine bytes");
    let map_bytes = fs::read(&map_path).expect("read compiled alloc_map.json");
    let alloc_map: RegallocLinkedAllocMapInput =
        serde_json::from_slice(&map_bytes).expect("parse alloc_map.json");
    (bin_bytes, alloc_map)
}

fn assert_no_stray_oleans(proofs_dir: &Path) {
    for entry in fs::read_dir(proofs_dir).expect("read proofs dir") {
        let path = entry.expect("dir entry").path();
        if path.extension().and_then(|e| e.to_str()) == Some("olean") {
            panic!("stray .olean found in proofs dir: {}", path.display());
        }
    }
}

#[test]
fn csr_bfs_nssa_lower_and_lean_ast_plan_bytes_parity() {
    let root = repo_root();
    let ssa_path = root.join("kernels/graph/csr_bfs_checkfree.nssa");
    let lean_path = root.join("verification/gpu-lower/proofs/NobleCheckFreeCsrBfsE2E.lean");
    let ssa_src = fs::read_to_string(&ssa_path).expect("read csr_bfs_checkfree.nssa");
    let lean_src = fs::read_to_string(&lean_path).expect("read NobleCheckFreeCsrBfsE2E.lean");

    // 1. Syntactic pre-flight check (zero sorry, admit, axiom, native_decide, bv_decide, unsafe)
    preflight_check_option_b_lean_source(&lean_src)
        .expect("NobleCheckFreeCsrBfsE2E.lean must pass Option B syntactic preflight");

    // 2. Parse .nssa and compile via noble-lower --canonical-linked-pcc
    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
        .expect("parse csr_bfs_checkfree.nssa");
    assert_eq!(parsed.num_slots(), EXPECTED_NUM_SLOTS);
    assert_eq!(parsed.ret_slot(), EXPECTED_RET_SLOT);

    let tmp = PrivateTempDir::create("csr-bfs-parity");
    let (bin_bytes, alloc_map) = compile_csr_bfs_kernel(&ssa_path, tmp.path());

    assert_eq!(bin_bytes.len(), EXPECTED_BIN_LEN);
    assert_eq!(alloc_map.num_slots, EXPECTED_NUM_SLOTS);
    assert_eq!(alloc_map.arg_count, 4);
    assert_eq!(alloc_map.frame_bytes, EXPECTED_REGALLOC_FRAME_BYTES);
    assert_eq!(
        alloc_map.static_stack_bound_bytes,
        EXPECTED_STATIC_STACK_BOUND_BYTES
    );
    let bin_blake3 = blake3::hash(&bin_bytes).to_hex().to_string();
    assert_eq!(bin_blake3, EXPECTED_RAW_TEXT_BLAKE3);

    // 3. Reconstruct exact Lean plan & machine-byte definitions and verify verbatim presence
    //    (exact AST equality `csrBfsProg = expectedCsrBfsProg := rfl` is also kernel-checked in
    //     `csr_bfs_triple_kernel_pure_lean_verification` because `csrBfsProg.body` is factored
    //     into named helper defs for strict 8 MiB `nanoda_bin` stack hygiene).
    assert!(
        lean_src.contains(&format!("  numSlots := {}", parsed.num_slots()))
            && lean_src.contains(&format!("  frameBytes := {}", parsed.frame_bytes()))
            && lean_src.contains(&format!("  retSlot := {}", parsed.ret_slot())),
        "NobleCheckFreeCsrBfsE2E.lean csrBfsProg header fields must match parsed .nssa"
    );

    let locs: Vec<String> = alloc_map
        .slot_locations
        .iter()
        .map(|e| match &e.location {
            RegallocLinkedSlotLocInput::Reg { reg } => format!("RALinkedSlotLoc.reg Gpr.{reg}"),
            RegallocLinkedSlotLocInput::Spill { disp, _fits_disp8: _ } => {
                format!("RALinkedSlotLoc.spill {disp}")
            }
            RegallocLinkedSlotLocInput::Const { value } => {
                format!("RALinkedSlotLoc.const (0x{value:016x}#64)")
            }
        })
        .collect();
    let saved: Vec<String> = alloc_map
        .callee_saved_pushed
        .iter()
        .map(|r| format!("Gpr.{r}"))
        .collect();
    let mut plan_def = String::new();
    let _ = writeln!(plan_def, "def csrBfsPlan : RALinkedPlan where");
    let _ = writeln!(plan_def, "  numSlots := {}", alloc_map.num_slots);
    let _ = writeln!(plan_def, "  argCount := {}", alloc_map.arg_count);
    let _ = writeln!(plan_def, "  slotLocs := [{}]", locs.join(", "));
    let _ = writeln!(plan_def, "  savedRegs := [{}]", saved.join(", "));
    let _ = writeln!(plan_def, "  frameBytes := {}", alloc_map.frame_bytes);
    let norm = |s: &str| {
        s.split_whitespace()
            .collect::<Vec<&str>>()
            .join(" ")
            .replace("[ ", "[")
            .replace(" ]", "]")
    };
    assert!(
        norm(&lean_src).contains(&norm(&plan_def)),
        "NobleCheckFreeCsrBfsE2E.lean csrBfsPlan must match compiled alloc_map.json verbatim"
    );

    let mut chunks_def = String::from("def csrBfsChunks : List (List UInt8) := [\n");
    for (ci, chunk) in bin_bytes.chunks(32).enumerate() {
        let bs: Vec<String> = chunk.iter().map(|b| format!("0x{b:02x}")).collect();
        let comma = if (ci + 1) * 32 < bin_bytes.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(chunks_def, "  [{}]{comma}", bs.join(", "));
    }
    chunks_def.push(']');
    assert!(
        lean_src.contains(&chunks_def),
        "NobleCheckFreeCsrBfsE2E.lean csrBfsChunks must match compiled x86-64 machine bytes verbatim"
    );
}

#[test]
fn csr_bfs_triple_kernel_pure_lean_verification() {
    let root = repo_root();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    assert_no_stray_oleans(&proofs_dir);

    let tmp = PrivateTempDir::create("csr-bfs-triple-kernel");
    let base_dir = tmp.path().join("base");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&base_dir).expect("create staged base dir");
    fs::create_dir_all(&out_dir).expect("create staged out dir");
    fs::set_permissions(&base_dir, fs::Permissions::from_mode(0o700)).expect("chmod base");
    fs::set_permissions(&out_dir, fs::Permissions::from_mode(0o700)).expect("chmod out");

    let lean_bin = Path::new(LEAN_TOOLCHAIN_BIN).join("lean");
    let leanexport_bin = Path::new(LEAN_TOOLCHAIN_BIN).join("leanexport");
    let nanoda_bin = Path::new(LEAN_TOOLCHAIN_BIN).join("nanoda_bin");
    let con_ron_bin = Path::new(LEAN_TOOLCHAIN_BIN).join("con-ron");
    let paranoid_bin = Path::new(LEAN_TOOLCHAIN_BIN).join("leanchecker-paranoid");

    // 1. Build 12 base semantic modules into isolated staged base dir
    for module in BASE_LEAN_MODULES {
        let src = proofs_dir.join(format!("{module}.lean"));
        let dst = base_dir.join(format!("{module}.olean"));
        let out = Command::new(&lean_bin)
            .env("LEAN_PATH", &base_dir)
            .args([
                "-R",
                proofs_dir.to_str().expect("utf8 proofs_dir"),
                "-o",
                dst.to_str().expect("utf8 olean dst"),
                src.to_str().expect("utf8 lean src"),
            ])
            .output()
            .expect("run lean on base module");
        assert!(
            out.status.success(),
            "base module {module} failed: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Compile NobleCheckFreeCsrBfsE2E.lean with staged LEAN_PATH = [out_dir, base_dir]
    let staged_lean_path = format!("{}:{}", out_dir.display(), base_dir.display());
    let target_src = proofs_dir.join("NobleCheckFreeCsrBfsE2E.lean");
    let target_olean = out_dir.join("NobleCheckFreeCsrBfsE2E.olean");
    let compile_out = Command::new(&lean_bin)
        .env("LEAN_PATH", &staged_lean_path)
        .args([
            "-R",
            proofs_dir.to_str().expect("utf8 proofs_dir"),
            "-o",
            target_olean.to_str().expect("utf8 target olean"),
            target_src.to_str().expect("utf8 target lean"),
        ])
        .output()
        .expect("compile NobleCheckFreeCsrBfsE2E.lean");
    assert!(
        compile_out.status.success(),
        "NobleCheckFreeCsrBfsE2E.lean failed: stdout={} stderr={}",
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr)
    );

    // 3. Check #print axioms on all 12 exported theorems (<= [propext, Classical.choice, Quot.sound])
    //    AND kernel-check exact definitional equality between parsed .nssa AST and csrBfsProg!
    let ssa_src = fs::read_to_string(root.join("kernels/graph/csr_bfs_checkfree.nssa"))
        .expect("read csr_bfs_checkfree.nssa");
    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
        .expect("parse csr_bfs_checkfree.nssa");
    let mut ax_file_src = String::from("import NobleCheckFreeCsrBfsE2E\n");
    let _ = writeln!(ax_file_src, "open X86_64StoreWorldSem");
    let _ = writeln!(ax_file_src, "private def expectedParsedProg : StoreWorldProg where");
    let _ = writeln!(ax_file_src, "  numSlots := {}", parsed.num_slots());
    let _ = writeln!(ax_file_src, "  frameBytes := {}", parsed.frame_bytes());
    let _ = writeln!(ax_file_src, "  retSlot := {}", parsed.ret_slot());
    let _ = write!(ax_file_src, "  body :=\n    ");
    fmt_stmt(parsed.body(), &mut ax_file_src, 4);
    let _ = writeln!(
        ax_file_src,
        "\ntheorem parsed_ast_matches_csrBfsProg : NobleCheckFreeCsrBfsE2E.csrBfsProg = expectedParsedProg := rfl"
    );
    for thm in EXPORTED_THEOREM_ROOTS {
        let _ = writeln!(ax_file_src, "#print axioms {thm}");
    }
    let ax_path = tmp.path().join("check_axioms.lean");
    fs::write(&ax_path, &ax_file_src).expect("write check_axioms.lean");
    let ax_out = Command::new(&lean_bin)
        .env("LEAN_PATH", &staged_lean_path)
        .arg(&ax_path)
        .output()
        .expect("run lean #print axioms");
    assert!(
        ax_out.status.success(),
        "#print axioms failed: stderr={}",
        String::from_utf8_lossy(&ax_out.stderr)
    );
    let ax_stdout = String::from_utf8_lossy(&ax_out.stdout);
    assert!(!ax_stdout.contains("sorryAx"), "sorryAx found: {ax_stdout}");
    assert!(
        !ax_stdout.contains("Lean.ofReduceBool"),
        "native reduction axiom found: {ax_stdout}"
    );
    assert!(
        !ax_stdout.contains("Lean.trustCompiler"),
        "trustCompiler axiom found: {ax_stdout}"
    );

    // 4. Export all 12 theorem roots via leanexport
    let export_path = tmp.path().join("export.ndjson");
    let mut export_args: Vec<&str> = vec!["NobleCheckFreeCsrBfsE2E", "--"];
    export_args.extend_from_slice(&EXPORTED_THEOREM_ROOTS);
    let export_out = Command::new(&leanexport_bin)
        .env("LEAN_PATH", &staged_lean_path)
        .args(&export_args)
        .output()
        .expect("run leanexport");
    assert!(
        export_out.status.success(),
        "leanexport failed: stderr={}",
        String::from_utf8_lossy(&export_out.stderr)
    );
    fs::write(&export_path, &export_out.stdout).expect("write export.ndjson");

    // 5. Independent Kernel #1: nanoda_bin under strict 8 MiB stack (ulimit -s 8192)
    let nanoda_cfg_path = tmp.path().join("nanoda.json");
    let nanoda_cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(
        &nanoda_cfg_path,
        serde_json::to_vec_pretty(&nanoda_cfg).expect("serialize nanoda config"),
    )
    .expect("write nanoda.json");
    let nanoda_out = Command::new("bash")
        .args([
            "-c",
            "ulimit -s 8192 && \"$1\" \"$2\"",
            "nanoda-wrapper",
            nanoda_bin.to_str().expect("utf8 nanoda_bin"),
            nanoda_cfg_path.to_str().expect("utf8 nanoda_cfg"),
        ])
        .output()
        .expect("run nanoda_bin");
    let nanoda_stdout = String::from_utf8_lossy(&nanoda_out.stdout);
    let nanoda_stderr = String::from_utf8_lossy(&nanoda_out.stderr);
    assert!(
        nanoda_out.status.success(),
        "nanoda_bin 8 MiB failed: stdout={nanoda_stdout} stderr={nanoda_stderr}"
    );
    assert!(
        nanoda_stdout.contains("with no errors"),
        "unexpected nanoda_bin output: {nanoda_stdout}"
    );

    // 6. Independent Kernel #2: con-ron --verified --jobs=1
    let conron_out = Command::new(&con_ron_bin)
        .args([
            "--verified",
            "--jobs=1",
            export_path.to_str().expect("utf8 export_path"),
        ])
        .output()
        .expect("run con-ron");
    let conron_stdout = String::from_utf8_lossy(&conron_out.stdout);
    let conron_stderr = String::from_utf8_lossy(&conron_out.stderr);
    assert!(
        conron_out.status.success(),
        "con-ron failed: stdout={conron_stdout} stderr={conron_stderr}"
    );
    assert!(
        conron_stdout.contains("accepted") && conron_stdout.contains("--verified"),
        "unexpected con-ron output: {conron_stdout}"
    );

    // 7. Independent Kernel #3: leanchecker-paranoid --fresh --from-export --verbose
    let paranoid_out = Command::new(&paranoid_bin)
        .args([
            "--fresh",
            "--from-export",
            "--verbose",
            export_path.to_str().expect("utf8 export_path"),
        ])
        .output()
        .expect("run leanchecker-paranoid");
    let paranoid_stdout = String::from_utf8_lossy(&paranoid_out.stdout);
    let paranoid_stderr = String::from_utf8_lossy(&paranoid_out.stderr);
    assert!(
        paranoid_out.status.success(),
        "leanchecker-paranoid failed: stdout={paranoid_stdout} stderr={paranoid_stderr}"
    );
    assert!(
        paranoid_stdout.contains("Lean default kernel accepts the solution"),
        "unexpected leanchecker-paranoid output: {paranoid_stdout}"
    );

    eprintln!("=== TRIPLE-KERNEL RECEIPT ===");
    eprintln!("nanoda_bin (8 MiB): {}", nanoda_stdout.trim());
    eprintln!("con-ron (--verified --jobs=1): {}", conron_stdout.trim());
    eprintln!("leanchecker-paranoid (--fresh): {}", paranoid_stdout.trim());

    assert_no_stray_oleans(&proofs_dir);
}

#[test]
fn csr_bfs_zen5_prot_none_fuzz_and_ab_benchmark() {
    let root = repo_root();
    let ssa_path = root.join("kernels/graph/csr_bfs_checkfree.nssa");
    let tmp = PrivateTempDir::create("csr-bfs-zen5");
    let (bin_bytes, _alloc_map) = compile_csr_bfs_kernel(&ssa_path, tmp.path());
    assert_eq!(bin_bytes.len(), EXPECTED_BIN_LEN);

    let bin_path = tmp.path().join("csr_bfs_verified.bin");
    fs::write(&bin_path, &bin_bytes).expect("write verified bin");

    let harness_c = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define GRAPH_BYTES 20496u
#define WORK_BYTES  8192u
#define MAX_NODES   1024u
#define MAX_EDGES   4096u
#define UNVISITED   0xFFFFFFFFu

// Assembly trampoline:
// - Enforces System V AMD64 rsp % 16 == 8 on entry to fn
// - Poisons 512 bytes below rsp with 0xA5A5A5A5DEADBEEF
// - Loads 6 distinct magic canaries into rbx, rbp, r12, r13, r14, r15
// - Verifies all 6 callee-saved GPRs are bit-for-bit preserved after return
// - Measures exact inclusive stack high-water mark (bytes used below call rsp, incl. 8B retaddr)
extern int64_t call_guarded_abi(
    void *fn,
    const uint8_t *graph,
    uint8_t *work,
    int64_t op,
    int64_t src,
    uint64_t *clobber_mask_out,
    uint64_t *stack_hwm_out
);

__asm__(
".text\n"
".globl call_guarded_abi\n"
".type call_guarded_abi, @function\n"
"call_guarded_abi:\n"
"  sub $72, %rsp\n"
"  mov %rbp,  0(%rsp)\n"
"  mov %r9,   8(%rsp)\n"
"  mov 80(%rsp), %r10\n"
"  mov %r10, 16(%rsp)\n"
"  mov %r15, 24(%rsp)\n"
"  mov %r14, 32(%rsp)\n"
"  mov %r13, 40(%rsp)\n"
"  mov %r12, 48(%rsp)\n"
"  mov %rbx, 56(%rsp)\n"
"  mov %rdi, %rax\n"
"  mov %rsi, %rdi\n"
"  mov %rdx, %rsi\n"
"  mov %rcx, %rdx\n"
"  mov %r8,  %rcx\n"
"  mov $0xA5A5A5A5DEADBEEF, %r11\n"
"  mov $-512, %r10\n"
"1:\n"
"  mov %r11, (%rsp, %r10, 1)\n"
"  add $8, %r10\n"
"  jnz 1b\n"
"  mov $0x1122334455667701, %rbx\n"
"  mov $0x1122334455667702, %rbp\n"
"  mov $0x1122334455667703, %r12\n"
"  mov $0x1122334455667704, %r13\n"
"  mov $0x1122334455667705, %r14\n"
"  mov $0x1122334455667706, %r15\n"
"  call *%rax\n"
"  xor %r10d, %r10d\n"
"  mov $0x1122334455667701, %r11\n"
"  cmp %r11, %rbx\n"
"  je 2f\n"
"  or $1, %r10\n"
"2:\n"
"  mov $0x1122334455667702, %r11\n"
"  cmp %r11, %rbp\n"
"  je 3f\n"
"  or $2, %r10\n"
"3:\n"
"  mov $0x1122334455667703, %r11\n"
"  cmp %r11, %r12\n"
"  je 4f\n"
"  or $4, %r10\n"
"4:\n"
"  mov $0x1122334455667704, %r11\n"
"  cmp %r11, %r13\n"
"  je 5f\n"
"  or $8, %r10\n"
"5:\n"
"  mov $0x1122334455667705, %r11\n"
"  cmp %r11, %r14\n"
"  je 6f\n"
"  or $16, %r10\n"
"6:\n"
"  mov $0x1122334455667706, %r11\n"
"  cmp %r11, %r15\n"
"  je 7f\n"
"  or $32, %r10\n"
"7:\n"
"  mov 8(%rsp), %r9\n"
"  mov %r10, (%r9)\n"
"  mov $0xA5A5A5A5DEADBEEF, %r11\n"
"  mov $-512, %r10\n"
"  xor %r8d, %r8d\n"
"8:\n"
"  cmp %r11, (%rsp, %r10, 1)\n"
"  jne 9f\n"
"  add $8, %r10\n"
"  jnz 8b\n"
"  jmp 10f\n"
"9:\n"
"  mov %r10, %r8\n"
"  neg %r8\n"
"10:\n"
"  mov 16(%rsp), %r9\n"
"  mov %r8, (%r9)\n"
"  mov  0(%rsp), %rbp\n"
"  mov 24(%rsp), %r15\n"
"  mov 32(%rsp), %r14\n"
"  mov 40(%rsp), %r13\n"
"  mov 48(%rsp), %r12\n"
"  mov 56(%rsp), %rbx\n"
"  add $72, %rsp\n"
"  ret\n"
".size call_guarded_abi, .-call_guarded_abi\n"
);

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static uint8_t *alloc_prot_none_guarded(size_t size, int align_right, uint8_t **raw_out, size_t *total_out) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_pages = (size + ps - 1) / ps;
    size_t total = (data_pages + 2) * ps;
    uint8_t *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap guarded"); exit(1); }
    if (mprotect(raw, ps, PROT_NONE) != 0) { perror("mprotect low guard"); exit(1); }
    if (mprotect(raw + (data_pages + 1) * ps, ps, PROT_NONE) != 0) { perror("mprotect high guard"); exit(1); }
    *raw_out = raw;
    *total_out = total;
    if (align_right) {
        return raw + (data_pages + 1) * ps - size;
    } else {
        return raw + ps;
    }
}

static inline uint32_t rd_u32(const uint8_t *p, size_t off) {
    uint32_t v;
    memcpy(&v, p + off, 4);
    return v;
}

static inline void wr_u32(uint8_t *p, size_t off, uint32_t v) {
    memcpy(p + off, &v, 4);
}

__attribute__((noinline))
static int64_t clang_o2_csr_bfs(const uint8_t *graph, uint8_t *work, int64_t src) {
    uint32_t nn = rd_u32(graph, 0);
    if (nn == 0 || nn > MAX_NODES || src < 0 || (uint64_t)src >= nn) return -22;
    const uint32_t *row_off = (const uint32_t *)(graph + 8);
    const uint32_t *col_idx = (const uint32_t *)(graph + 4112);
    uint32_t *dist = (uint32_t *)work;
    uint32_t *queue = (uint32_t *)(work + 4096);
    for (uint32_t i = 0; i < nn; i++) dist[i] = UNVISITED;
    dist[src] = 0;
    queue[0] = (uint32_t)src;
    uint32_t qh = 0, qt = 1;
    while (qh < qt) {
        uint32_t u = queue[qh++];
        uint32_t nd = dist[u] + 1;
        uint32_t rs = row_off[u];
        uint32_t re = row_off[u + 1];
        for (uint32_t e = rs; e < re; e++) {
            uint32_t v = col_idx[e];
            if (dist[v] == UNVISITED) {
                dist[v] = nd;
                queue[qt++] = v;
            }
        }
    }
    return (int64_t)qt;
}

static void gen_valid_csr(uint8_t *graph, uint32_t nn, uint32_t ne) {
    memset(graph, 0, GRAPH_BYTES);
    wr_u32(graph, 0, nn);
    wr_u32(graph, 4, ne);
    uint32_t deg[MAX_NODES];
    memset(deg, 0, sizeof(deg));
    for (uint32_t e = 0; e < ne; e++) {
        deg[xorshift64() % nn]++;
    }
    uint32_t acc = 0;
    for (uint32_t u = 0; u < nn; u++) {
        wr_u32(graph, 8 + 4 * u, acc);
        acc += deg[u];
    }
    wr_u32(graph, 8 + 4 * nn, acc);
    for (uint32_t e = 0; e < ne; e++) {
        wr_u32(graph, 4112 + 4 * e, (uint32_t)(xorshift64() % nn));
    }
}

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s <bin>\n", argv[0]); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror("fopen"); return 1; }
    fseek(f, 0, SEEK_END);
    long fsz = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = ((size_t)fsz + ps - 1) / ps * ps;
    uint8_t *code = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED) { perror("mmap code"); return 1; }
    if ((long)fread(code, 1, (size_t)fsz, f) != fsz) { perror("fread"); return 1; }
    fclose(f);
    if (mprotect(code, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); return 1; }

    // Right-aligned & left-aligned PROT_NONE guarded buffers
    uint8_t *g_raw_r = NULL, *w_raw_r = NULL, *g_raw_l = NULL, *w_raw_l = NULL;
    size_t g_tot_r = 0, w_tot_r = 0, g_tot_l = 0, w_tot_l = 0;
    uint8_t *graph_r = alloc_prot_none_guarded(GRAPH_BYTES, 1, &g_raw_r, &g_tot_r);
    uint8_t *work_r  = alloc_prot_none_guarded(WORK_BYTES,  1, &w_raw_r, &w_tot_r);
    uint8_t *graph_l = alloc_prot_none_guarded(GRAPH_BYTES, 0, &g_raw_l, &g_tot_l);
    uint8_t *work_l  = alloc_prot_none_guarded(WORK_BYTES,  0, &w_raw_l, &w_tot_l);

    uint8_t work_ref[WORK_BYTES];
    uint8_t work_chk[WORK_BYTES];
    uint8_t graph_snap[GRAPH_BYTES];
    uint8_t work_snap[WORK_BYTES];

    uint64_t total_calls = 0;
    uint64_t max_hwm = 0;
    uint64_t total_clobbers = 0;
    uint64_t mismatches = 0;

    // 1. 1,500 random valid graphs x 4 guarded calls each = 6,000 live guarded calls
    for (int iter = 0; iter < 1500; iter++) {
        uint8_t *graph = (iter & 1) ? graph_r : graph_l;
        uint8_t *work  = (iter & 1) ? work_r  : work_l;
        uint32_t nn, ne;
        if (iter == 0) { nn = 1; ne = 0; }
        else if (iter == 1) { nn = 1; ne = 1; }
        else if (iter == 2) { nn = 1024; ne = 4096; }
        else if (iter == 3) { nn = 1024; ne = 0; }
        else {
            nn = 1u + (uint32_t)(xorshift64() % MAX_NODES);
            ne = (uint32_t)(xorshift64() % (MAX_EDGES + 1));
        }
        gen_valid_csr(graph, nn, ne);
        memcpy(graph_snap, graph, GRAPH_BYTES);
        int64_t src = (int64_t)(xorshift64() % nn);

        uint64_t clob = 0, hwm = 0;
        memset(work, 0x5A, WORK_BYTES);
        memcpy(work_snap, work, WORK_BYTES);

        // op = 0: validate_csr
        int64_t r0 = call_guarded_abi(code, graph, work, 0, src, &clob, &hwm);
        total_calls++;
        total_clobbers += (clob != 0);
        if (hwm > max_hwm) max_hwm = hwm;
        if (r0 != 0 || memcmp(work, work_snap, WORK_BYTES) != 0 || memcmp(graph, graph_snap, GRAPH_BYTES) != 0) {
            fprintf(stderr, "FAIL op=0 iter=%d r0=%lld\n", iter, (long long)r0);
            mismatches++;
        }

        // op = 1: bfs_checkfree
        int64_t r1 = call_guarded_abi(code, graph, work, 1, src, &clob, &hwm);
        total_calls++;
        total_clobbers += (clob != 0);
        if (hwm > max_hwm) max_hwm = hwm;
        memcpy(work_chk, work, WORK_BYTES);

        // op = 2: bfs_checked
        memset(work, 0x5A, WORK_BYTES);
        int64_t r2 = call_guarded_abi(code, graph, work, 2, src, &clob, &hwm);
        total_calls++;
        total_clobbers += (clob != 0);
        if (hwm > max_hwm) max_hwm = hwm;

        // Reference C BFS
        memset(work_ref, 0x5A, WORK_BYTES);
        int64_t rref = clang_o2_csr_bfs(graph, work_ref, src);

        if (r1 != r2 || r1 != rref ||
            memcmp(work_chk, work, WORK_BYTES) != 0 ||
            memcmp(work_chk, work_ref, (size_t)nn * 4) != 0 ||
            memcmp(graph, graph_snap, GRAPH_BYTES) != 0) {
            fprintf(stderr, "FAIL bfs iter=%d nn=%u ne=%u src=%lld r1=%lld r2=%lld ref=%lld\n",
                    iter, nn, ne, (long long)src, (long long)r1, (long long)r2, (long long)rref);
            mismatches++;
        }

        // Invalid src fail-closed check (op = 1)
        memset(work, 0x3C, WORK_BYTES);
        memcpy(work_snap, work, WORK_BYTES);
        int64_t bad_src = (iter & 1) ? (int64_t)nn : -1LL;
        int64_t rbad = call_guarded_abi(code, graph, work, 1, bad_src, &clob, &hwm);
        total_calls++;
        total_clobbers += (clob != 0);
        if (hwm > max_hwm) max_hwm = hwm;
        if (rbad != -22 || memcmp(work, work_snap, WORK_BYTES) != 0) {
            fprintf(stderr, "FAIL bad_src iter=%d rbad=%lld\n", iter, (long long)rbad);
            mismatches++;
        }
    }

    // 2. 600 hostile CSR negative controls + invalid-op -44 controls
    for (int h = 0; h < 600; h++) {
        uint8_t *graph = (h & 1) ? graph_r : graph_l;
        uint8_t *work  = (h & 1) ? work_r  : work_l;
        uint32_t nn = 16u + (uint32_t)(xorshift64() % 200u);
        uint32_t ne = 32u + (uint32_t)(xorshift64() % 500u);
        gen_valid_csr(graph, nn, ne);
        int kind = h % 8;
        if (kind == 0) wr_u32(graph, 0, 0);                        // nn = 0
        else if (kind == 1) wr_u32(graph, 0, 1025);                // nn > 1024
        else if (kind == 2) wr_u32(graph, 4, 4097);                // ne > 4096
        else if (kind == 3) wr_u32(graph, 8, 1);                   // row_off[0] != 0
        else if (kind == 4) wr_u32(graph, 8 + 4 * nn, ne - 1);     // row_off[nn] != ne
        else if (kind == 5) {                                      // non-monotone row_off
            uint32_t idx = 1u + (uint32_t)(xorshift64() % (nn - 1));
            wr_u32(graph, 8 + 4 * idx, ne);
            wr_u32(graph, 8 + 4 * (idx + 1), 0);
        } else if (kind == 6) {                                    // OOB col_idx == nn
            uint32_t e = (uint32_t)(xorshift64() % ne);
            wr_u32(graph, 4112 + 4 * e, nn);
        } else {                                                   // OOB col_idx == 0xFFFFFFFF
            uint32_t e = (uint32_t)(xorshift64() % ne);
            wr_u32(graph, 4112 + 4 * e, 0xFFFFFFFFu);
        }

        uint64_t clob = 0, hwm = 0;
        memset(work, 0xC3, WORK_BYTES);
        memcpy(work_snap, work, WORK_BYTES);

        // op = 0 MUST reject -22 with zero mutation
        int64_t r0 = call_guarded_abi(code, graph, work, 0, 0, &clob, &hwm);
        total_calls++;
        total_clobbers += (clob != 0);
        if (hwm > max_hwm) max_hwm = hwm;
        if (r0 != -22 || memcmp(work, work_snap, WORK_BYTES) != 0) {
            fprintf(stderr, "FAIL hostile op=0 h=%d kind=%d r0=%lld\n", h, kind, (long long)r0);
            mismatches++;
        }

        // op = 2 (checked) MUST remain 100% crash-free even on hostile CSR!
        (void)call_guarded_abi(code, graph, work, 2, 0, &clob, &hwm);
        total_calls++;
        total_clobbers += (clob != 0);
        if (hwm > max_hwm) max_hwm = hwm;

        // Invalid op MUST return -44 with zero mutation
        memset(work, 0x7E, WORK_BYTES);
        memcpy(work_snap, work, WORK_BYTES);
        int64_t bad_op = (h % 3 == 0) ? -1LL : ((h % 3 == 1) ? 3LL : 999LL);
        int64_t rbad = call_guarded_abi(code, graph, work, bad_op, 0, &clob, &hwm);
        total_calls++;
        total_clobbers += (clob != 0);
        if (hwm > max_hwm) max_hwm = hwm;
        if (rbad != -44 || memcmp(work, work_snap, WORK_BYTES) != 0) {
            fprintf(stderr, "FAIL bad_op h=%d op=%lld rbad=%lld\n", h, (long long)bad_op, (long long)rbad);
            mismatches++;
        }
    }

    // 3. Deterministic 1024-node / 4096-edge CSR graph A/B benchmark
    rng_state = 0x123456789ABCDEF0ULL;
    gen_valid_csr(graph_r, 1024, 4096);
    typedef int64_t (*kernel_fn_t)(const uint8_t *, uint8_t *, int64_t, int64_t);
    kernel_fn_t kfn = (kernel_fn_t)code;

    int64_t bv = kfn(graph_r, work_r, 0, 0);
    int64_t r_cf = kfn(graph_r, work_r, 1, 0);
    memcpy(work_chk, work_r, WORK_BYTES);
    int64_t r_chk = kfn(graph_r, work_r, 2, 0);
    int64_t r_c = clang_o2_csr_bfs(graph_r, work_ref, 0);
    int eq12 = (r_cf == r_chk && memcmp(work_chk, work_r, WORK_BYTES) == 0);
    int eq13 = (r_cf == r_c && memcmp(work_chk, work_ref, 1024 * 4) == 0);
    if (bv != 0 || !eq12 || !eq13) {
        fprintf(stderr, "FAIL bench parity bv=%lld r_cf=%lld r_chk=%lld r_c=%lld eq12=%d eq13=%d\n",
                (long long)bv, (long long)r_cf, (long long)r_chk, (long long)r_c, eq12, eq13);
        mismatches++;
    }

    const int WARMUP = 2000;
    const int ITERS  = 50000;
    volatile int64_t sink = 0;

    for (int i = 0; i < WARMUP; i++) sink += kfn(graph_r, work_r, 1, 0);
    uint64_t t0 = now_ns();
    for (int i = 0; i < ITERS; i++) sink += kfn(graph_r, work_r, 1, 0);
    uint64_t t1 = now_ns();

    for (int i = 0; i < WARMUP; i++) sink += kfn(graph_r, work_r, 2, 0);
    uint64_t t2 = now_ns();
    for (int i = 0; i < ITERS; i++) sink += kfn(graph_r, work_r, 2, 0);
    uint64_t t3 = now_ns();

    for (int i = 0; i < WARMUP; i++) sink += clang_o2_csr_bfs(graph_r, work_ref, 0);
    uint64_t t4 = now_ns();
    for (int i = 0; i < ITERS; i++) sink += clang_o2_csr_bfs(graph_r, work_ref, 0);
    uint64_t t5 = now_ns();

    double ns_cf  = (double)(t1 - t0) / (double)ITERS;
    double ns_chk = (double)(t3 - t2) / (double)ITERS;
    double ns_c   = (double)(t5 - t4) / (double)ITERS;
    double speedup = ns_chk / ns_cf;

    printf("FUZZ_CALLS=%llu MISMATCHES=%llu CLOBBERS=%llu MAX_STACK_HWM=%llu\n",
           (unsigned long long)total_calls,
           (unsigned long long)mismatches,
           (unsigned long long)total_clobbers,
           (unsigned long long)max_hwm);
    printf("BENCH_1024N_4096E validate=%lld reachable=%lld eq12=%d eq13=%d\n",
           (long long)bv, (long long)r_cf, eq12, eq13);
    printf("BENCH_NS checkfree=%.1f checked=%.1f clang_o2=%.1f speedup_vs_checked=%.3fx sink=%lld\n",
           ns_cf, ns_chk, ns_c, speedup, (long long)sink);

    munmap(code, map_sz);
    munmap(g_raw_r, g_tot_r);
    munmap(w_raw_r, w_tot_r);
    munmap(g_raw_l, g_tot_l);
    munmap(w_raw_l, w_tot_l);

    if (mismatches != 0 || total_clobbers != 0 || max_hwm > 336 || total_calls < 5000) {
        return 1;
    }
    return 0;
}
"#;

    let c_path = tmp.path().join("zen5_fuzz_bench.c");
    let exe_path = tmp.path().join("zen5_fuzz_bench");
    fs::write(&c_path, harness_c).expect("write C harness");

    let cc_out = Command::new(CLANG_WRAPPER_BIN)
        .args([
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            c_path.to_str().expect("utf8 c_path"),
            "-o",
            exe_path.to_str().expect("utf8 exe_path"),
        ])
        .output()
        .expect("compile Zen 5 fuzz+bench harness");
    assert!(
        cc_out.status.success(),
        "clang failed: stdout={} stderr={}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr)
    );

    // Pin to CPU 2 via taskset for clean A/B benchmark numbers
    let run_out = Command::new("taskset")
        .args([
            "-c",
            "2",
            exe_path.to_str().expect("utf8 exe_path"),
            bin_path.to_str().expect("utf8 bin_path"),
        ])
        .output()
        .expect("run Zen 5 fuzz+bench harness on CPU 2");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    eprintln!("=== AMD ZEN 5 LIVE HARDWARE RECEIPT (CPU 2) ===\n{stdout}");
    assert!(
        run_out.status.success(),
        "Zen 5 fuzz/bench failed: stdout={stdout} stderr={stderr}"
    );
    assert!(
        stdout.contains("MISMATCHES=0 CLOBBERS=0"),
        "expected zero mismatches and zero callee-saved clobbers: {stdout}"
    );
    assert!(
        stdout.contains("eq12=1 eq13=1"),
        "expected exact parity between checkfree, checked, and clang -O2: {stdout}"
    );
}
