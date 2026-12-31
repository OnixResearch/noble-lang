use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use noble_tools::valence_bridge::MAX_GUARD_NSSA_BYTES;
use noble_verify_core::binary_delta_export::MAX_DELTA_WIRE_BYTES;
use noble_verify_core::lean_kernel_nostd::{BaseCheckpointRoots, KernelCheckLimits};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NPKG_MAX_FILE_BYTES};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_core::pqc_lms::encode_hex;
use serde::Deserialize;
use serde_json::json;

use super::common::*;
use super::schemas::align_up;

const STORE_LIVE_INDEX_SCHEMA_V1: &str = "noble-store-live-exec-index/v1";
const STORE_LIVE_RECEIPT_SCHEMA_V1: &str = "noble-store-live-exec-receipt/v1";
pub(crate) const STORE_LIVE_CODE_DEF: &str = "storeLiveCode";
pub(crate) const STORE_LIVE_TARGET_ROOT: &str = "store_live_code_thm";
pub(crate) const STORE_LIVE_MAX_EVAL_ITERS: u64 = 1_000_000;
pub(crate) const STORE_LIVE_MAX_BASE_NDJSON_BYTES: u64 = 64 * 1024 * 1024;

const STORE_LIVE_BASE_SRC: &str = r#"
def storeLiveBaseAnchor : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true

theorem store_live_base_anchor_thm : storeLiveBaseAnchor [[0xC3]] = true := by rfl
"#;

const STORE_LIVE_SEM_SRC: &str = r#"
def storeLiveCodeNonEmpty : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true
"#;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StoreLiveIndexEntry {
    schema: String,
    contract_id: String,
    spec_id: String,
    abi_id: String,
    ssa_blake3: String,
    fn_name: String,
    arity: usize,
    isa_profile: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    npkg_blake3: String,
    exec_bytes_len: usize,
    static_stack_bound_bytes: usize,
    base_closure_blake3: String,
    meaning_closure_blake3: String,
    target_root: String,
    code_def: String,
}

pub(crate) fn compute_store_live_identities(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
) -> Result<([u8; 32], [u8; 32], [u8; 32]), CliError> {
    noble_tools::rsi_store_loop::compute_store_world_4layer_identities(
        prog,
        None,
        b"x86_64-baseline\0sysv_amd64",
    )
    .map_err(|e| CliError::fail("E_STORE_IDENTITY", e))
}

fn store_live_kernel_limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 50_000_000,
        max_depth: 4096,
        max_expr_nodes: 4_000_000,
        max_decls: 100_000,
    }
}

fn store_live_expected_stmt(
    code_def: &str,
) -> noble_verify_core::option_b_dag::OptionBNoStdExprAst {
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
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
                OptionBNoStdExprAst::Const("storeLiveCodeNonEmpty".to_string()),
                OptionBNoStdExprAst::Const(code_def.to_string()),
            ),
        ),
        OptionBNoStdExprAst::Const("Bool.true".to_string()),
    )
}

fn find_lean_and_export_bins() -> Result<(PathBuf, PathBuf), CliError> {
    noble_tools::rsi_store_loop::find_lean_and_export_bins()
        .map_err(|msg| CliError::fail("E_STORE_LEAN_TOOLCHAIN_MISSING", msg))
}

fn compile_and_export_lean_module(
    lean_bin: &Path,
    leanexport_bin: &Path,
    work_dir: &Path,
    module_name: &str,
    src: &str,
    roots: &[&str],
) -> Result<String, CliError> {
    let lean_path = work_dir.join(format!("{module_name}.lean"));
    let olean_path = work_dir.join(format!("{module_name}.olean"));
    write_regular_file_checked(&lean_path, src.as_bytes())?;

    let lean_dir = lean_bin.parent().ok_or_else(|| {
        CliError::fail(
            "E_STORE_LEAN_TOOLCHAIN_MISSING",
            "lean binary path has no parent directory",
        )
    })?;
    let orig_path = env::var("PATH").unwrap_or_default();
    let combined_path = if orig_path.is_empty() {
        lean_dir.display().to_string()
    } else {
        format!("{}:{orig_path}", lean_dir.display())
    };

    let lean_out = Command::new(lean_bin)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .env("LEAN_PATH", work_dir)
        .env("PATH", &combined_path)
        .output()
        .map_err(|e| {
            CliError::fail(
                "E_STORE_LEAN_EXEC",
                format!("failed spawning `{}`: {e}", lean_bin.display()),
            )
        })?;
    ensure_cmd_output_ok(
        &lean_out,
        "E_STORE_LEAN_COMPILE",
        &format!(
            "lean failed compiling `{module_name}` ({})",
            lean_out.status
        ),
        true,
    )?;

    let mut cmd = Command::new(leanexport_bin);
    cmd.arg(module_name)
        .arg("--")
        .env("LEAN_PATH", work_dir)
        .env("PATH", &combined_path);
    for root in roots {
        cmd.arg(root);
    }
    let exp_out = cmd.output().map_err(|e| {
        CliError::fail(
            "E_STORE_LEANEXPORT_EXEC",
            format!("failed spawning `{}`: {e}", leanexport_bin.display()),
        )
    })?;
    ensure_cmd_output_ok(
        &exp_out,
        "E_STORE_LEANEXPORT_FAILED",
        &format!("leanexport failed for `{module_name}` ({})", exp_out.status),
        false,
    )?;
    String::from_utf8(exp_out.stdout).map_err(|e| {
        CliError::fail(
            "E_STORE_LEANEXPORT_UTF8",
            format!("leanexport output for `{module_name}` is not valid UTF-8: {e}"),
        )
    })
}

fn format_chunked_u8_let_tails_for_lean(bytes: &[u8]) -> String {
    noble_tools::rsi_store_loop::format_chunked_u8_let_tails_for_lean(bytes)
}

struct StoreLiveLeanBaseState {
    checkpoint: noble_verify_core::lean_kernel_nostd::BaseEnvCheckpoint,
    meaning_pin: [u8; 32],
    limits: KernelCheckLimits,
}

fn load_or_init_store_live_lean_base(
    store_dir: &Path,
    allow_build: bool,
) -> Result<StoreLiveLeanBaseState, CliError> {
    use noble_verify_core::lean_kernel_nostd::{
        checkpoint_base_env, derive_delta_meaning_closure_blake3,
    };
    use noble_verify_core::option_b_dag::ByteListLayout;
    use noble_verify_ext::encode_delta_from_text_export;

    let base_dir = store_dir.join("base");
    let base_ndjson_path = base_dir.join("store_exec_base.ndjson");
    let spec_nld1_path = base_dir.join("store_exec_spec.nld1");
    let base_olean_path = base_dir.join("StoreLiveBase.olean");

    reject_symlink_if_exists(&base_dir, "store base dir")?;
    reject_symlink_if_exists(&base_ndjson_path, "store base ndjson")?;
    reject_symlink_if_exists(&spec_nld1_path, "store spec nld1")?;
    reject_symlink_if_exists(&base_olean_path, "store base olean")?;

    let limits = store_live_kernel_limits();

    let (base_ndjson_bytes, spec_nld1_bytes) = if base_ndjson_path.is_file()
        && spec_nld1_path.is_file()
    {
        let b = read_regular_file_bounded(
            &base_ndjson_path,
            STORE_LIVE_MAX_BASE_NDJSON_BYTES,
            "cached Lean base NDJSON",
        )?;
        let s = read_regular_file_bounded(
            &spec_nld1_path,
            MAX_DELTA_WIRE_BYTES as u64,
            "cached Lean spec NLD1",
        )?;
        (b, s)
    } else {
        ensure_cli_ok(allow_build, "E_STORE_BASE_MISSING", || {
            format!(
                "cached Lean base artifacts missing under `{}` on warm cache lookup",
                base_dir.display()
            )
        })?;
        let (lean_bin, leanexport_bin) = find_lean_and_export_bins()?;
        fs::create_dir_all(&base_dir).map_err(|e| {
            CliError::fail(
                "E_STORE_IO",
                format!("failed creating `{}`: {e}", base_dir.display()),
            )
        })?;
        let work_dir = base_dir.join(format!(".build-base-{}", unique_ephemeral_tag()));
        fs::create_dir_all(&work_dir).map_err(|e| {
            CliError::fail(
                "E_STORE_IO",
                format!("failed creating `{}`: {e}", work_dir.display()),
            )
        })?;
        let build_res = (|| -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), CliError> {
            let base_ndjson = compile_and_export_lean_module(
                &lean_bin,
                &leanexport_bin,
                &work_dir,
                "StoreLiveBase",
                STORE_LIVE_BASE_SRC,
                &["storeLiveBaseAnchor", "store_live_base_anchor_thm"],
            )?;
            let cp = checkpoint_base_env(
                base_ndjson.as_bytes(),
                BaseCheckpointRoots::AllDeclsInDag,
                STORE_LIVE_MAX_BASE_NDJSON_BYTES as usize,
                &limits,
            )
            .map_err(|e| {
                CliError::fail(
                    "E_STORE_BASE_CHECKPOINT",
                    format!("failed checkpointing StoreLiveBase: {e}"),
                )
            })?;
            let spec_src = format!(
                    "import StoreLiveBase\n{STORE_LIVE_SEM_SRC}\ndef {STORE_LIVE_CODE_DEF} : List (List UInt8) := []\n"
                );
            let spec_ndjson = compile_and_export_lean_module(
                &lean_bin,
                &leanexport_bin,
                &work_dir,
                "StoreLiveSpec",
                &spec_src,
                &["storeLiveCodeNonEmpty", STORE_LIVE_CODE_DEF],
            )?;
            let spec_nld1 = encode_delta_from_text_export(
                &spec_ndjson,
                cp.base_decl_names(),
                cp.closure_blake3(),
            )
            .map_err(|e| {
                CliError::fail(
                    "E_STORE_SPEC_NLD1",
                    format!("failed encoding StoreLiveSpec NLD1: {e}"),
                )
            })?;
            let base_olean = read_regular_file_bounded(
                &work_dir.join("StoreLiveBase.olean"),
                STORE_LIVE_MAX_BASE_NDJSON_BYTES,
                "StoreLiveBase.olean",
            )?;
            Ok((base_ndjson.into_bytes(), spec_nld1, base_olean))
        })();
        let _ = fs::remove_dir_all(&work_dir);
        let (b_bytes, s_bytes, o_bytes) = build_res?;
        write_file_atomic_checked(&base_olean_path, &o_bytes)?;
        write_file_atomic_checked(&base_ndjson_path, &b_bytes)?;
        write_file_atomic_checked(&spec_nld1_path, &s_bytes)?;
        (b_bytes, s_bytes)
    };

    let checkpoint = checkpoint_base_env(
        &base_ndjson_bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        STORE_LIVE_MAX_BASE_NDJSON_BYTES as usize,
        &limits,
    )
    .map_err(|e| {
        CliError::fail(
            "E_STORE_BASE_CHECKPOINT",
            format!("failed checkpointing cached StoreLiveBase: {e}"),
        )
    })?;
    let meaning_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &spec_nld1_bytes,
        &store_live_expected_stmt(STORE_LIVE_CODE_DEF),
        STORE_LIVE_CODE_DEF,
        ByteListLayout::ChunkedListU8,
        limits,
    )
    .map_err(|e| {
        CliError::fail(
            "E_STORE_MEANING_PIN",
            format!("failed deriving meaning closure pin: {e}"),
        )
    })?;

    Ok(StoreLiveLeanBaseState {
        checkpoint,
        meaning_pin,
        limits,
    })
}

fn build_code_bound_nld1_for_exec_bytes(
    store_dir: &Path,
    base_state: &StoreLiveLeanBaseState,
    exec_bytes: &[u8],
) -> Result<Vec<u8>, CliError> {
    use noble_verify_ext::encode_delta_from_text_export;

    let (lean_bin, leanexport_bin) = find_lean_and_export_bins()?;
    let base_olean_src = store_dir.join("base").join("StoreLiveBase.olean");
    let work_dir = store_dir.join(format!(".tmp-proof-{}", unique_ephemeral_tag()));
    fs::create_dir_all(&work_dir).map_err(|e| {
        CliError::fail(
            "E_STORE_IO",
            format!("failed creating `{}`: {e}", work_dir.display()),
        )
    })?;

    let res = (|| -> Result<Vec<u8>, CliError> {
        if base_olean_src.is_file() {
            let olean_bytes = read_regular_file_bounded(
                &base_olean_src,
                STORE_LIVE_MAX_BASE_NDJSON_BYTES,
                "StoreLiveBase.olean",
            )?;
            write_regular_file_checked(&work_dir.join("StoreLiveBase.olean"), &olean_bytes)?;
        } else {
            let _ = compile_and_export_lean_module(
                &lean_bin,
                &leanexport_bin,
                &work_dir,
                "StoreLiveBase",
                STORE_LIVE_BASE_SRC,
                &["storeLiveBaseAnchor", "store_live_base_anchor_thm"],
            )?;
        }
        let lean_src = format!(
            "import StoreLiveBase\n\
             set_option maxRecDepth 65536\n\
             set_option maxHeartbeats 8000000\n\
             {STORE_LIVE_SEM_SRC}\n\
             noncomputable def {STORE_LIVE_CODE_DEF} : List (List UInt8) :=\n\
             {}\n\n\
             theorem {STORE_LIVE_TARGET_ROOT} : storeLiveCodeNonEmpty {STORE_LIVE_CODE_DEF} = true := by rfl\n",
            format_chunked_u8_let_tails_for_lean(exec_bytes)
        );
        let ndjson = compile_and_export_lean_module(
            &lean_bin,
            &leanexport_bin,
            &work_dir,
            "StoreLiveProof",
            &lean_src,
            &[STORE_LIVE_TARGET_ROOT],
        )?;
        encode_delta_from_text_export(
            &ndjson,
            base_state.checkpoint.base_decl_names(),
            base_state.checkpoint.closure_blake3(),
        )
        .map_err(|e| {
            CliError::fail(
                "E_STORE_NLD1_ENCODE",
                format!("failed encoding symbol NLD1 proof delta: {e}"),
            )
        })
    })();

    let _ = fs::remove_dir_all(&work_dir);
    res
}

pub(crate) fn build_static_x86_64_live_exec_elf(
    sealed_code: &[u8],
    args: [u64; 6],
) -> Result<(Vec<u8>, usize), CliError> {
    const VADDR: u64 = 0x0000_0000_0040_0000;
    const EHDR_LEN: usize = 64;
    const PHENT_LEN: usize = 56;
    const PH_COUNT: usize = 2;
    const ENTRY_OFF: usize = 0x100;
    const PT_LOAD: u32 = 1;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;
    const ET_EXEC: u16 = 2;
    const EM_X86_64: u16 = 62;

    const SENTINEL_RBX: u64 = 0x1111_2222_3333_4444;
    const SENTINEL_RBP: u64 = 0x2222_3333_4444_5555;
    const SENTINEL_R12: u64 = 0x3333_4444_5555_6666;
    const SENTINEL_R13: u64 = 0x4444_5555_6666_7777;
    const SENTINEL_R14: u64 = 0x5555_6666_7777_8888;
    const SENTINEL_R15: u64 = 0x6666_7777_8888_9999;

    if sealed_code.is_empty() {
        return Err(CliError::fail(
            "E_STORE_LIVE_EMPTY_CODE",
            "refusing to execute empty x86-64 machine code buffer",
        ));
    }

    let mut stub: Vec<u8> = Vec::with_capacity(256);
    // Align rsp to 16 bytes so `call` enters kernel with rsp % 16 == 8 (System V AMD64 ABI).
    stub.extend_from_slice(&[0x48, 0x83, 0xE4, 0xF0]);

    // Load System V AMD64 6 scalar arguments into rdi, rsi, rdx, rcx, r8, r9.
    let arg_opcodes: [([u8; 2], u64); 6] = [
        ([0x48, 0xBF], args[0]),
        ([0x48, 0xBE], args[1]),
        ([0x48, 0xBA], args[2]),
        ([0x48, 0xB9], args[3]),
        ([0x49, 0xB8], args[4]),
        ([0x49, 0xB9], args[5]),
    ];
    // Load all 6 arg registers + all 6 System V AMD64 callee-saved sentinels.
    let sentinel_opcodes: [([u8; 2], u64); 6] = [
        ([0x48, 0xBB], SENTINEL_RBX),
        ([0x48, 0xBD], SENTINEL_RBP),
        ([0x49, 0xBC], SENTINEL_R12),
        ([0x49, 0xBD], SENTINEL_R13),
        ([0x49, 0xBE], SENTINEL_R14),
        ([0x49, 0xBF], SENTINEL_R15),
    ];
    for (op, val) in arg_opcodes.into_iter().chain(sentinel_opcodes) {
        stub.extend_from_slice(&op);
        stub.extend_from_slice(&val.to_le_bytes());
    }

    // `call rel32` to the admitted kernel entry point.
    let call_stub_off = stub.len();
    stub.push(0xE8);
    stub.extend_from_slice(&[0u8; 4]);

    // Push [r15, r14, r13, r12, rbp, rbx, rax] so [rsp..rsp+56] = [rax, rbx, rbp, r12, r13, r14, r15].
    stub.extend_from_slice(&[0x41, 0x57]); // push r15
    stub.extend_from_slice(&[0x41, 0x56]); // push r14
    stub.extend_from_slice(&[0x41, 0x55]); // push r13
    stub.extend_from_slice(&[0x41, 0x54]); // push r12
    stub.push(0x55); // push rbp
    stub.push(0x53); // push rbx
    stub.push(0x50); // push rax

    // SYS_write(fd=1, buf=rsp, count=56)
    stub.extend_from_slice(&[0xB8, 0x01, 0x00, 0x00, 0x00]); // mov eax, 1
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1
    stub.extend_from_slice(&[0x48, 0x89, 0xE6]); // mov rsi, rsp
    stub.extend_from_slice(&[0xBA, 0x38, 0x00, 0x00, 0x00]); // mov edx, 56
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall

    // SYS_exit_group(status=0)
    stub.extend_from_slice(&[0xB8, 0xE7, 0x00, 0x00, 0x00]); // mov eax, 231
    stub.extend_from_slice(&[0x31, 0xFF]); // xor edi, edi
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall
    stub.extend_from_slice(&[0x0F, 0x0B]); // ud2

    let kernel_stub_rel = align_up(stub.len(), 16);
    stub.resize(kernel_stub_rel, 0x90);

    let rel_disp_usize = kernel_stub_rel
        .checked_sub(call_stub_off.saturating_add(5))
        .ok_or_else(|| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "call displacement underflow"))?;
    let rel_disp = i32::try_from(rel_disp_usize)
        .map_err(|_| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "call displacement exceeds i32"))?;
    stub[call_stub_off + 1..call_stub_off + 5].copy_from_slice(&rel_disp.to_le_bytes());

    let kernel_off = ENTRY_OFF.saturating_add(kernel_stub_rel);
    let total_len = kernel_off
        .checked_add(sealed_code.len())
        .ok_or_else(|| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "ELF length overflow"))?;
    let total_len_u64 = u64::try_from(total_len)
        .map_err(|_| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "ELF length exceeds u64"))?;

    let mut elf = vec![0u8; total_len];
    // ELF64 header
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(VADDR + ENTRY_OFF as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&(EHDR_LEN as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(EHDR_LEN as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(PHENT_LEN as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&(PH_COUNT as u16).to_le_bytes());

    // Phdr 0: PT_LOAD (PF_R | PF_X — strict W^X, never writable)
    let p0 = EHDR_LEN;
    elf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[p0 + 8..p0 + 16].copy_from_slice(&0u64.to_le_bytes());
    elf[p0 + 16..p0 + 24].copy_from_slice(&VADDR.to_le_bytes());
    elf[p0 + 24..p0 + 32].copy_from_slice(&VADDR.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&total_len_u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&total_len_u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    // Phdr 1: PT_GNU_STACK (PF_R | PF_W — non-executable stack)
    let p1 = EHDR_LEN + PHENT_LEN;
    elf[p1..p1 + 4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&16u64.to_le_bytes());

    elf[ENTRY_OFF..ENTRY_OFF + stub.len()].copy_from_slice(&stub);
    elf[kernel_off..kernel_off + sealed_code.len()].copy_from_slice(sealed_code);
    Ok((elf, kernel_off))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn execute_sealed_x86_64_live(
    store_dir: &Path,
    sealed_code: &[u8],
    expected_code_blake3: &[u8; 32],
    args: [u64; 6],
) -> Result<(u64, bool), CliError> {
    const EXPECTED_SENTINELS: [u64; 6] = [
        0x1111_2222_3333_4444,
        0x2222_3333_4444_5555,
        0x3333_4444_5555_6666,
        0x4444_5555_6666_7777,
        0x5555_6666_7777_8888,
        0x6666_7777_8888_9999,
    ];

    let (elf_bytes, kernel_off) = build_static_x86_64_live_exec_elf(sealed_code, args)?;
    let embedded_slice = elf_bytes
        .get(kernel_off..kernel_off + sealed_code.len())
        .ok_or_else(|| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "kernel slice OOB in ELF"))?;
    if blake3::hash(embedded_slice).as_bytes() != expected_code_blake3 {
        return Err(CliError::fail(
            "E_STORE_LIVE_SEALED_MISMATCH",
            "ELF embedded machine code diverged from SealPermit-sealed RX digest",
        ));
    }

    let run_dir = store_dir.join("run");
    let elf_path = noble_tools::rsi_store_loop::write_ephemeral_exec_elf_tagged(
        &run_dir,
        ".exec",
        &elf_bytes,
        "E_NOBLE_SYMLINK_REJECTED",
        "E_STORE_IO",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))?;

    let output_res = Command::new(&elf_path).output();
    let _ = fs::remove_file(&elf_path);

    let output = output_res.map_err(|e| {
        CliError::fail(
            "E_STORE_LIVE_EXEC_FAILED",
            format!("failed executing live x86-64 ELF: {e}"),
        )
    })?;
    if !output.status.success() {
        return Err(CliError::fail(
            "E_STORE_LIVE_EXEC_CRASH",
            format!("live x86-64 kernel exited abnormally: {}", output.status),
        ));
    }
    if output.stdout.len() != 56 {
        return Err(CliError::fail(
            "E_STORE_LIVE_EXEC_OUTPUT",
            format!(
                "expected 56 bytes from live x86-64 kernel runner, got {} bytes",
                output.stdout.len()
            ),
        ));
    }

    let read_u64_le = |off: usize| -> Result<u64, CliError> {
        let slice = output.stdout.get(off..off + 8).ok_or_else(|| {
            CliError::fail("E_STORE_LIVE_EXEC_OUTPUT", "truncated u64 in runner output")
        })?;
        let mut arr = [0u8; 8];
        arr.copy_from_slice(slice);
        Ok(u64::from_le_bytes(arr))
    };

    let live_result = read_u64_le(0)?;
    let mut callee_saved_ok = true;
    for (idx, expected) in EXPECTED_SENTINELS.iter().enumerate() {
        let observed = read_u64_le(8 + idx * 8)?;
        if observed != *expected {
            callee_saved_ok = false;
        }
    }
    if !callee_saved_ok {
        return Err(CliError::fail(
            "E_STORE_LIVE_CALLEE_CLOBBER",
            "live x86-64 kernel clobbered one or more System V AMD64 callee-saved registers",
        ));
    }
    Ok((live_result, callee_saved_ok))
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn execute_sealed_x86_64_live(
    _store_dir: &Path,
    _sealed_code: &[u8],
    _expected_code_blake3: &[u8; 32],
    _args: [u64; 6],
) -> Result<(u64, bool), CliError> {
    Err(CliError::fail(
        "E_STORE_LIVE_UNSUPPORTED_ARCH",
        "live native x86-64 execution requires a Linux x86_64 host",
    ))
}

pub(crate) struct StoreLiveExecOutcome {
    pub(crate) cache_hit: bool,
    pub(crate) fn_name: String,
    pub(crate) arity: usize,
    pub(crate) ssa_blake3_hex: String,
    pub(crate) spec_id_hex: String,
    pub(crate) contract_id_hex: String,
    pub(crate) abi_id_hex: String,
    pub(crate) artifact_blake3: String,
    pub(crate) exec_text_blake3: String,
    pub(crate) actual_npkg_blake3: String,
    pub(crate) base_closure_blake3: String,
    pub(crate) meaning_closure_blake3: String,
    pub(crate) exec_bytes_len: usize,
    pub(crate) static_stack_bound_bytes: usize,
    pub(crate) isa_profile: String,
    pub(crate) verus_witness_count: usize,
    pub(crate) live_result: u64,
    pub(crate) reference_result: u64,
    pub(crate) callee_saved_ok: bool,
    pub(crate) blob_path: PathBuf,
    pub(crate) index_path: PathBuf,
    pub(crate) elapsed_ms: f64,
}

pub(crate) fn run_store_live_exec_core(
    store_dir: &Path,
    kernel_path: &Path,
    exec_args: [u64; 6],
) -> Result<StoreLiveExecOutcome, CliError> {
    use noble_lower::flat_eval::eval_store_world_ast_flat_regions;
    use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
    use noble_ssa_ast::parse_store_world_ssa;
    use noble_verify_core::lean_kernel_nostd::DeltaCodeBinding;
    use noble_verify_core::npkg_core::NpkgFatLayoutMode;
    use noble_verify_core::npkg_v3_core::{
        enforce_single_executable_container_magic, stage_and_seal_exec_port_with_permit,
        verify_npkg_v3_and_admit_integrity_only, NpkgV3AdmissionPolicy, NpkgV3Auth,
    };
    use noble_verify_core::option_b_dag::ByteListLayout;
    use noble_verify_core::ports::{ExecMemoryPort, SimulatedWxMemoryPort, WxPageState};
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

    let started = Instant::now();

    // Step 1: Parse `.nssa` via `noble-ssa-ast` (`parse_store_world_ssa`) and compute
    // alpha-normalized `ssa_blake3`, `spec_id`, `contract_id`, and `abi_id`.
    let nssa_bytes = read_regular_file_bounded(kernel_path, MAX_GUARD_NSSA_BYTES, ".nssa kernel")?;
    let source = String::from_utf8(nssa_bytes).map_err(|e| {
        CliError::fail(
            "E_SW_PARSE",
            format!(".nssa kernel is not valid UTF-8: {e}"),
        )
    })?;
    let prog = parse_store_world_ssa(&source).map_err(|e| {
        cli_coded_err(
            "E_SW_PARSE",
            "failed parsing .nssa kernel",
            &e.code,
            &e.message,
        )
    })?;
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() || !prog.sw_imports().is_empty()
    {
        return Err(CliError::fail(
            "E_STORE_LIVE_UNSUPPORTED_KERNEL",
            format!(
                "kernel `{}` contains external callees; `noble store exec-live` requires a self-contained leaf .nssa kernel",
                prog.fn_name()
            ),
        ));
    }
    let arity = prog.arity();
    if arity > 6 {
        return Err(CliError::fail(
            "E_STORE_LIVE_ARITY",
            format!(
                "kernel `{}` arity {arity} exceeds System V AMD64 6-register scalar limit",
                prog.fn_name()
            ),
        ));
    }

    let (spec_id, contract_id, abi_id) = compute_store_live_identities(&prog)?;
    let ssa_blake3_hex = prog.ssa_blake3().to_string();
    let spec_id_hex = encode_hex(&spec_id);
    let contract_id_hex = encode_hex(&contract_id);
    let abi_id_hex = encode_hex(&abi_id);

    reject_symlink_if_exists(store_dir, "store dir")?;
    let blobs_dir = store_dir.join("blobs");
    let index_dir = store_dir.join("index");
    let blob_path = blobs_dir.join(format!("{contract_id_hex}.npkg"));
    let index_path = index_dir.join(format!("{contract_id_hex}.json"));
    reject_symlink_if_exists(&blobs_dir, "store blobs dir")?;
    reject_symlink_if_exists(&index_dir, "store index dir")?;
    reject_symlink_if_exists(&blob_path, "store .npkg blob")?;
    reject_symlink_if_exists(&index_path, "store index entry")?;

    let index_exists = index_path.exists();
    let blob_exists = blob_path.exists();

    // Step 2: Check CAS store (`<store-dir>/blobs/<contract_id>.npkg` + `index/<contract_id>.json`).
    let (cache_hit, index_entry, base_state) = if index_exists || blob_exists {
        ensure_cli_ok(index_exists, "E_STORE_INDEX_MISSING", || {
            format!(
                "orphaned CAS blob `{}` without matching index `{}` (refusing silent recompile)",
                blob_path.display(),
                index_path.display()
            )
        })?;
        ensure_cli_ok(blob_exists, "E_STORE_BLOB_MISSING", || {
            format!(
                "CAS index `{}` references missing blob `{}` (refusing silent recompile)",
                index_path.display(),
                blob_path.display()
            )
        })?;

        // Warm path (early-cutoff reuse): skip compilation completely, verify index + blob pins!
        let idx_raw = read_regular_file_bounded(&index_path, MAX_MANIFEST_FILE_BYTES, "CAS index")?;
        let entry: StoreLiveIndexEntry = serde_json::from_slice(&idx_raw).map_err(|e| {
            CliError::fail(
                "E_STORE_INDEX_TAMPERED",
                format!("invalid CAS index JSON `{}`: {e}", index_path.display()),
            )
        })?;
        let StoreLiveIndexEntry {
            ref schema,
            contract_id: ref idx_contract_id,
            spec_id: ref idx_spec_id,
            abi_id: ref idx_abi_id,
            ssa_blake3: ref idx_ssa_blake3,
            fn_name: ref _idx_fn_name,
            arity: idx_arity,
            isa_profile: ref idx_isa_profile,
            artifact_blake3: ref _idx_artifact_blake3,
            exec_text_blake3: ref _idx_exec_text_blake3,
            npkg_blake3: ref _idx_npkg_blake3,
            exec_bytes_len: _idx_exec_bytes_len,
            static_stack_bound_bytes: _idx_stack,
            base_closure_blake3: ref idx_base_closure,
            meaning_closure_blake3: ref idx_meaning_closure,
            target_root: ref idx_target_root,
            code_def: ref idx_code_def,
        } = entry;

        if schema != STORE_LIVE_INDEX_SCHEMA_V1
            || idx_contract_id != &contract_id_hex
            || idx_spec_id != &spec_id_hex
            || idx_abi_id != &abi_id_hex
            || idx_ssa_blake3 != &ssa_blake3_hex
            || idx_arity != arity
            || idx_isa_profile != NpkgCoreIsaProfile::X86_64Baseline.as_str()
            || idx_target_root != STORE_LIVE_TARGET_ROOT
            || idx_code_def != STORE_LIVE_CODE_DEF
        {
            return Err(CliError::fail(
                "E_STORE_INDEX_TAMPERED",
                "CAS index identity fields disagree with alpha-normalized .nssa contract",
            ));
        }

        let base_state = load_or_init_store_live_lean_base(store_dir, false)?;
        ensure_cli_ok(
            encode_hex(&base_state.checkpoint.closure_blake3()) == *idx_base_closure,
            "E_STORE_BASE_TAMPERED",
            || "cached Lean base closure digest disagrees with CAS index".to_string(),
        )?;
        ensure_cli_ok(
            encode_hex(&base_state.meaning_pin) == *idx_meaning_closure,
            "E_STORE_MEANING_TAMPERED",
            || "cached Lean meaning closure digest disagrees with CAS index".to_string(),
        )?;

        (true, entry, base_state)
    } else {
        // Cold path: compile `.nssa` -> x86-64 via `noble-lower`, build real `.npkg` v3 with
        // Lean 4.35 `NLD1` code-bound proof, verify Bao + Verus, and persist atomically!
        let art = compile_store_world_ssa_regalloc(&source, None).map_err(|e| {
            cli_coded_err(
                "E_STORE_LOWER_FAILED",
                "noble-lower regalloc compilation failed",
                &e.code,
                &e.message,
            )
        })?;
        if art.text_bytes.is_empty() {
            return Err(CliError::fail(
                "E_STORE_LOWER_EMPTY",
                "noble-lower emitted empty x86-64 text section",
            ));
        }
        let text_len_u32 = u32::try_from(art.text_bytes.len())
            .map_err(|_| CliError::fail("E_STORE_LOWER_SIZE", "compiled text_bytes exceeds u32"))?;
        let stack_bound_u32 = u32::try_from(art.static_stack_bound_bytes).map_err(|_| {
            CliError::fail("E_STORE_LOWER_SIZE", "static_stack_bound_bytes exceeds u32")
        })?;

        let base_state = load_or_init_store_live_lean_base(store_dir, true)?;
        let nld1_bytes =
            build_code_bound_nld1_for_exec_bytes(store_dir, &base_state, &art.text_bytes)?;

        let metadata_json = json!({
            "schema": "noble-store-live-npkg-v3/v1",
            "fn_name": art.fn_name,
            "arity": arity,
            "ssa_blake3": ssa_blake3_hex,
            "spec_id": spec_id_hex,
            "contract_id": contract_id_hex,
            "abi_id": abi_id_hex,
            "static_stack_bound_bytes": art.static_stack_bound_bytes,
        });
        let metadata_bytes = serde_json::to_vec(&metadata_json)
            .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;

        let build_syms = [NpkgV3BuildSymbol {
            name: art.fn_name.as_str(),
            exec_offset: 0,
            size_bytes: text_len_u32,
            stack_bound_bytes: stack_bound_u32,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id,
            target_root: STORE_LIVE_TARGET_ROOT,
            nld1_bytes: &nld1_bytes,
        }];
        let raw_npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: &metadata_bytes,
            exec_text_bytes: &art.text_bytes,
            payload_bytes: &art.elf_bytes,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &build_syms,
        })
        .map_err(|e| {
            CliError::fail(
                "E_STORE_NPKG_BUILD",
                format!("failed building .npkg v3 container: {e}"),
            )
        })?;

        // Bao stream + Verus Store-First gate before persisting into CAS.
        let verified_bao_bytes = verify_bao_stream_roundtrip(&raw_npkg_bytes)?;
        let raw_hash = *blake3::hash(&raw_npkg_bytes).as_bytes();
        let bao_match = *blake3::hash(&verified_bao_bytes).as_bytes() == raw_hash;
        noble_verified_cores::store_core::check_store_first_execution_admitted(
            true, bao_match, true, false,
        )
        .map_err(|e| {
            CliError::fail(
                "E_STORE_FIRST_VERUS",
                format!("Verus check_store_first_execution_admitted failed: {e:?}"),
            )
        })?;

        let built_view = verify_npkg_v3_structural_bytes(&raw_npkg_bytes)
            .map_err(|e| CliError::fail(e.code, format!("built .npkg v3 invalid: {e}")))?;

        let entry = StoreLiveIndexEntry {
            schema: STORE_LIVE_INDEX_SCHEMA_V1.to_string(),
            contract_id: contract_id_hex.clone(),
            spec_id: spec_id_hex.clone(),
            abi_id: abi_id_hex.clone(),
            ssa_blake3: ssa_blake3_hex.clone(),
            fn_name: art.fn_name.clone(),
            arity,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string(),
            artifact_blake3: encode_hex(built_view.artifact_blake3()),
            exec_text_blake3: encode_hex(built_view.exec_text_blake3()),
            npkg_blake3: encode_hex(&raw_hash),
            exec_bytes_len: art.text_bytes.len(),
            static_stack_bound_bytes: art.static_stack_bound_bytes,
            base_closure_blake3: encode_hex(&base_state.checkpoint.closure_blake3()),
            meaning_closure_blake3: encode_hex(&base_state.meaning_pin),
            target_root: STORE_LIVE_TARGET_ROOT.to_string(),
            code_def: STORE_LIVE_CODE_DEF.to_string(),
        };

        write_file_atomic_checked(&blob_path, &raw_npkg_bytes)?;
        let idx_bytes = serde_json::to_vec_pretty(&entry)
            .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
        write_file_atomic_checked(&index_path, &idx_bytes)?;

        (false, entry, base_state)
    };

    // Step 3: Always load `.npkg` v3 bytes FROM DISK (`<store-dir>/blobs/<contract_id>.npkg`) and
    // verify fail-closed through `noble-verify-core`'s typed `.npkg` v3 admission + linear
    // `SealPermit` W^X funnel (`stage_and_seal_exec_port_with_permit`).
    let npkg_bytes =
        read_regular_file_bounded(&blob_path, NPKG_MAX_FILE_BYTES, "stored .npkg v3 blob")?;
    let actual_npkg_blake3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    if actual_npkg_blake3 != index_entry.npkg_blake3 {
        return Err(CliError::fail(
            "E_STORE_BLOB_TAMPERED",
            format!(
                "stored .npkg v3 blob `{}` failed BLAKE3 integrity check (expected {}, got {})",
                blob_path.display(),
                index_entry.npkg_blake3,
                actual_npkg_blake3
            ),
        ));
    }
    enforce_single_executable_container_magic(&npkg_bytes).map_err(|e| {
        CliError::fail(
            e.code,
            format!("single-container magic enforcement failed: {e}"),
        )
    })?;
    let structural = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        CliError::fail(
            e.code,
            format!("stored .npkg v3 structural verification failed: {e}"),
        )
    })?;

    let expected_artifact_b3 = decode_hex32_strict(&index_entry.artifact_blake3).map_err(|e| {
        CliError::fail(
            "E_STORE_INDEX_TAMPERED",
            format!("invalid index artifact_blake3: {e}"),
        )
    })?;
    let expected_exec_text_b3 =
        decode_hex32_strict(&index_entry.exec_text_blake3).map_err(|e| {
            CliError::fail(
                "E_STORE_INDEX_TAMPERED",
                format!("invalid index exec_text_blake3: {e}"),
            )
        })?;
    if structural.spec_id() != &spec_id
        || structural.contract_id() != &contract_id
        || structural.abi_id() != &abi_id
        || structural.artifact_blake3() != &expected_artifact_b3
        || structural.exec_text_blake3() != &expected_exec_text_b3
    {
        return Err(CliError::fail(
            "E_STORE_BLOB_TAMPERED",
            "stored .npkg v3 header digests disagree with alpha-normalized contract or CAS index",
        ));
    }

    let sym_key = (index_entry.isa_profile.clone(), index_entry.fn_name.clone());
    let mut expected_statements = BTreeMap::new();
    let mut symbol_bindings = BTreeMap::new();
    let mut expected_symbol_spec_ids = BTreeMap::new();
    expected_statements.insert(
        sym_key.clone(),
        store_live_expected_stmt(STORE_LIVE_CODE_DEF),
    );
    expected_symbol_spec_ids.insert(sym_key.clone(), spec_id);
    symbol_bindings.insert(
        sym_key,
        DeltaCodeBinding {
            code_def: STORE_LIVE_CODE_DEF.to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: base_state.meaning_pin,
        },
    );

    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(expected_exec_text_b3),
        expected_artifact_blake3: Some(expected_artifact_b3),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &base_state.checkpoint,
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: base_state.limits,
    };

    let admitted =
        verify_npkg_v3_and_admit_integrity_only(&npkg_bytes, &auth, &policy).map_err(|e| {
            CliError::fail(
                e.code,
                format!("fail-closed .npkg v3 CIC replay & code-binding admission failed: {e}"),
            )
        })?;
    let verus_witness_count = admitted.verus_genesis_witness_count();
    let permit = admitted.mint_integrity_seal_permit().map_err(|e| {
        CliError::fail(
            e.code,
            format!("failed minting linear SealPermit from admitted .npkg v3: {e}"),
        )
    })?;
    let native_img = admitted
        .view()
        .structure()
        .native_exec_image()
        .map_err(|e| {
            CliError::fail(
                e.code,
                format!("failed extracting host-ISA exec image from admitted .npkg v3: {e}"),
            )
        })?;

    let pool_cap = align_up(native_img.len().max(4096), 4096).saturating_mul(2);
    let mut wx_port = SimulatedWxMemoryPort::new(pool_cap);
    let sealed = stage_and_seal_exec_port_with_permit(&mut wx_port, &permit, native_img.as_ref())
        .map_err(|e| {
        CliError::fail(
            e.code,
            format!("linear SealPermit W^X RX sealing failed: {e}"),
        )
    })?;
    let region_state = wx_port
        .region_state(sealed.region_id())
        .map_err(|e| CliError::fail(e.code, format!("W^X region state query failed: {e}")))?;
    if region_state != WxPageState::RxClean
        || sealed.icache_flush_witness().code_blake3() != sealed.code_blake3()
        || &sealed.code_blake3() != permit.exec_image_blake3()
    {
        return Err(CliError::fail(
            "E_STORE_WX_SEAL_MISMATCH",
            "sealed RX region failed W^X RxClean / IcacheFlushWitness / SealPermit parity check",
        ));
    }
    let sealed_bytes = wx_port
        .read_sealed_bytes(sealed.region_id())
        .map_err(|e| CliError::fail(e.code, format!("failed reading sealed RX bytes: {e}")))?;

    // Step 4: Execute the admitted, sealed x86-64 machine bytes LIVE on host hardware and verify
    // 100% parity against the `NobleMemSem` / Rust reference interpreter!
    let (live_result, callee_saved_ok) =
        execute_sealed_x86_64_live(store_dir, sealed_bytes, &sealed.code_blake3(), exec_args)?;

    let reference_result = eval_store_world_ast_flat_regions(
        &prog,
        &exec_args[..arity],
        &mut [],
        STORE_LIVE_MAX_EVAL_ITERS,
    )
    .map_err(|e| {
        CliError::fail(
            e.code,
            format!("NobleMemSem reference interpreter evaluation failed: {e}"),
        )
    })?;

    ensure_cli_ok(
        live_result == reference_result,
        "E_STORE_LIVE_PARITY_MISMATCH",
        || {
            format!(
                "live x86-64 result ({live_result}) != NobleMemSem reference result ({reference_result})"
            )
        },
    )?;

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    Ok(StoreLiveExecOutcome {
        cache_hit,
        fn_name: index_entry.fn_name,
        arity,
        ssa_blake3_hex,
        spec_id_hex,
        contract_id_hex,
        abi_id_hex,
        artifact_blake3: index_entry.artifact_blake3,
        exec_text_blake3: index_entry.exec_text_blake3,
        actual_npkg_blake3,
        base_closure_blake3: index_entry.base_closure_blake3,
        meaning_closure_blake3: index_entry.meaning_closure_blake3,
        exec_bytes_len: sealed_bytes.len(),
        static_stack_bound_bytes: index_entry.static_stack_bound_bytes,
        isa_profile: index_entry.isa_profile,
        verus_witness_count,
        live_result,
        reference_result,
        callee_saved_ok,
        blob_path,
        index_path,
        elapsed_ms,
    })
}

pub(crate) fn cmd_store_exec_live(args: &[String]) -> Result<(), CliError> {
    let mut store_dir: Option<PathBuf> = None;
    let mut kernel_path: Option<PathBuf> = None;
    let mut arg_slots: [Option<u64>; 6] = [None; 6];

    let format = {
        let [a0, a1, a2, a3, a4, a5] = &mut arg_slots;
        let flags = vec![
            (
                "--store-dir",
                CliFlagTarget::path("a directory path", &mut store_dir),
            ),
            (
                "--kernel",
                CliFlagTarget::path("a .nssa file path", &mut kernel_path),
            ),
            (
                "--arg0",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a0,
                },
            ),
            (
                "--arg1",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a1,
                },
            ),
            (
                "--arg2",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a2,
                },
            ),
            (
                "--arg3",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a3,
                },
            ),
            (
                "--arg4",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a4,
                },
            ),
            (
                "--arg5",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a5,
                },
            ),
        ];
        let CliParseOutcome::Parsed(f) = parse_cli_flags(
            args,
            "noble store exec-live",
            flags,
            CliPositionalPath::None,
        )?
        else {
            println!(
                "usage: noble store exec-live --store-dir <DIR> --kernel <PATH.nssa> [--arg0 <u64>] [--arg1 <u64>] [--arg2 <u64>] [--arg3 <u64>] [--arg4 <u64>] [--arg5 <u64>] [--json]"
            );
            return Ok(());
        };
        f
    };

    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store exec-live` requires `--store-dir <DIR>`"))?;
    let kernel_path = kernel_path.ok_or_else(|| {
        CliError::usage("`noble store exec-live` requires `--kernel <PATH.nssa>`")
    })?;
    let exec_args: [u64; 6] = [
        arg_slots[0].unwrap_or(0),
        arg_slots[1].unwrap_or(0),
        arg_slots[2].unwrap_or(0),
        arg_slots[3].unwrap_or(0),
        arg_slots[4].unwrap_or(0),
        arg_slots[5].unwrap_or(0),
    ];

    let out = run_store_live_exec_core(&store_dir, &kernel_path, exec_args)?;
    let passed_args: Vec<u64> = exec_args[..out.arity].to_vec();
    let payload = json!({
        "schema": STORE_LIVE_RECEIPT_SCHEMA_V1,
        "ok": true,
        "cache_hit": out.cache_hit,
        "compilation_skipped": out.cache_hit,
        "fn_name": out.fn_name,
        "arity": out.arity,
        "ssa_blake3": out.ssa_blake3_hex,
        "spec_id": out.spec_id_hex,
        "contract_id": out.contract_id_hex,
        "abi_id": out.abi_id_hex,
        "artifact_blake3": out.artifact_blake3,
        "exec_text_blake3": out.exec_text_blake3,
        "npkg_blake3": out.actual_npkg_blake3,
        "exec_bytes_len": out.exec_bytes_len,
        "static_stack_bound_bytes": out.static_stack_bound_bytes,
        "isa_profile": out.isa_profile,
        "admission_semantics_class": "integrity_byte_binding_only",
        "wx_sealed_with_permit": true,
        "wx_icache_witness_verified": true,
        "verus_genesis_witness_count": out.verus_witness_count,
        "args": passed_args,
        "live_result": out.live_result,
        "reference_result": out.reference_result,
        "parity_ok": true,
        "callee_saved_ok": out.callee_saved_ok,
        "store_dir": store_dir.display().to_string(),
        "store_blob_path": out.blob_path.display().to_string(),
        "store_index_path": out.index_path.display().to_string(),
        "elapsed_ms": out.elapsed_ms,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE EXEC-LIVE PASS: fn={} cache_hit={} exec_bytes={} B live={} ref={} parity_ok=true ({:.2} ms)",
                out.fn_name,
                out.cache_hit,
                out.exec_bytes_len,
                out.live_result,
                out.reference_result,
                out.elapsed_ms,
            );
            println!("  contract_id     : {}", out.contract_id_hex);
            println!("  artifact_blake3 : {}", out.artifact_blake3);
            println!("  store_blob_path : {}", out.blob_path.display());
        }
    }
    Ok(())
}
