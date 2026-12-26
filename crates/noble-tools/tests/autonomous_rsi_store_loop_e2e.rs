#![forbid(unsafe_code)]
//! E2E Tests for the Closed Autonomous Verified Store-Optimization Loop
//! (`noble store optimize-loop` + ChaosControl DST Pre-Falsification + Lean 4.35 `.npkg` v3
//! + Stage-0 Admission + Live Atomic W^X Hot-Swap on x86-64 Silicon).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_embed::stage1_store_boot::{Stage1ElfPvhSummary, Stage1TcbRole};
use noble_tools::rsi_store_loop::{
    dispatch_cas_elf_pvh_gate_batch, parse_stage1_tcb_role, run_autonomous_rsi_store_loop,
    verify_autonomous_rsi_receipt_blake3, AutonomousRsiLoopConfig, AutonomousRsiLoopReceipt,
    AUTONOMOUS_RSI_LOOP_SCHEMA_V1, MIN_RSI_DST_VECTOR_COUNT,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn fresh_temp_store_dir(tag: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!(
        "noble-autonomous-rsi-loop-e2e-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp store dir");
    dir
}

#[test]
fn autonomous_rsi_store_loop_cic_policy_gate_closed_loop_with_mutant_kill() {
    let root = repo_root();
    let kernel_path = root.join("kernels/verify/tcb_cic_policy_gate.nssa");
    let store_dir = fresh_temp_store_dir("cic-policy-gate");

    let mut cfg = AutonomousRsiLoopConfig::new(
        kernel_path.clone(),
        Stage1TcbRole::CicPolicyGate,
        store_dir.clone(),
    );
    cfg.inject_mutant = true;

    let receipt =
        run_autonomous_rsi_store_loop(&cfg).expect("closed autonomous RSI loop on cic_policy_gate");

    // 1. Receipt schema & cryptographic self-digest integrity.
    assert_eq!(receipt.schema, AUTONOMOUS_RSI_LOOP_SCHEMA_V1);
    assert_eq!(receipt.role, "cic_policy_gate");
    assert_eq!(receipt.symbol_name, "cic_policy_gate_exec");
    assert_eq!(receipt.kernel_fn_name, "tcb_cic_policy_gate");
    assert!(
        verify_autonomous_rsi_receipt_blake3(&receipt),
        "receipt_blake3 self-check must pass"
    );

    // 2. Spec/Impl separation: spec_id is strictly immutable across the loop.
    assert!(receipt.spec_id_preserved);
    assert_eq!(receipt.spec_id, receipt.spec_id_before);
    assert_eq!(receipt.spec_id_before, receipt.spec_id_after);
    assert_eq!(receipt.spec_id.len(), 64);

    // 3. ChaosControl DST pre-falsifier killed the hostile mutant BEFORE Lean 4.35.
    assert!(receipt.dst_mutant_injected);
    assert!(receipt.dst_mutant_killed);
    assert!(receipt.dst_mutant_lean_skipped);
    assert_eq!(receipt.dst_shrunk_counterexample_len, 1);
    assert!(
        receipt.dst_mutant_kill_us < 50_000,
        "ChaosControl DST mutant kill must be < 50 ms (got {} us)",
        receipt.dst_mutant_kill_us
    );
    let mutant_verdict = receipt
        .dst_mutant_verdict
        .as_ref()
        .expect("mutant verdict present");
    assert!(mutant_verdict.dst_falsified);
    assert!(!mutant_verdict.lean_invoked);
    let cx = mutant_verdict
        .counterexample
        .as_ref()
        .expect("shrunk counterexample witness present");
    assert_eq!(cx.shrunk_vector_count, 1);
    assert!(cx.original_vector_count >= MIN_RSI_DST_VECTOR_COUNT);
    assert_ne!(cx.expected_rc, cx.actual_rc);
    assert_eq!(cx.counterexample_blake3.len(), 64);

    // 4. Valid optimized regalloc candidate survived >= 128 DST vectors and invoked Lean 4.35.
    assert!(!receipt.dst_candidate_verdict.dst_falsified);
    assert!(receipt.dst_candidate_verdict.lean_invoked);
    assert!(receipt.dst_vectors_passed >= MIN_RSI_DST_VECTOR_COUNT);
    assert!(receipt.pareto_improved);
    assert!(
        receipt.candidate_code_bytes < receipt.baseline_code_bytes,
        "regalloc ({} B) should strictly shrink baseline ({} B)",
        receipt.candidate_code_bytes,
        receipt.baseline_code_bytes
    );
    assert_eq!(
        receipt.code_bytes_saved,
        receipt.baseline_code_bytes - receipt.candidate_code_bytes
    );
    assert_ne!(receipt.baseline_npkg_blake3, receipt.candidate_npkg_blake3);
    assert_ne!(
        receipt.baseline_exec_text_blake3,
        receipt.candidate_exec_text_blake3
    );

    // 5. CAS store blobs and persisted receipt exist on disk with exact BLAKE3 digests.
    let base_blob = Path::new(&receipt.store_baseline_npkg_path);
    let cand_blob = Path::new(&receipt.store_candidate_npkg_path);
    assert!(base_blob.is_file());
    assert!(cand_blob.is_file());
    let base_disk_b3 = blake3::hash(&fs::read(base_blob).expect("read baseline blob"))
        .to_hex()
        .to_string();
    let cand_disk_b3 = blake3::hash(&fs::read(cand_blob).expect("read candidate blob"))
        .to_hex()
        .to_string();
    assert_eq!(base_disk_b3, receipt.baseline_npkg_blake3);
    assert_eq!(cand_disk_b3, receipt.candidate_npkg_blake3);

    // 6. Live atomic W^X hot-swap Gen 1 -> Gen 2 + Gen 1 RX revocation + live silicon parity.
    assert_eq!(receipt.hotswap_old_generation, 1);
    assert_eq!(receipt.hotswap_new_generation, 2);
    assert!(receipt.old_generation_revoked);
    assert_eq!(receipt.active_rx_regions_after_hotswap, 1);
    assert_eq!(receipt.revoked_rx_regions_after_hotswap, 1);
    assert_eq!(receipt.gen1_live_vectors_verified, 16);
    assert_eq!(receipt.gen2_live_vectors_verified, 16);

    let persisted_receipt_path = store_dir
        .join("receipts")
        .join(format!("{}.json", receipt.spec_id));
    assert!(persisted_receipt_path.is_file());

    eprintln!(
        "CIC_POLICY_GATE RSI LOOP: baseline={} B -> regalloc={} B (saved={} B), stack={} B -> {} B, mutant_kill={} us (shrunk {} -> {}), gen {} -> {} revoked={}",
        receipt.baseline_code_bytes,
        receipt.candidate_code_bytes,
        receipt.code_bytes_saved,
        receipt.baseline_stack_bound_bytes,
        receipt.candidate_stack_bound_bytes,
        receipt.dst_mutant_kill_us,
        cx.original_vector_count,
        cx.shrunk_vector_count,
        receipt.hotswap_old_generation,
        receipt.hotswap_new_generation,
        receipt.old_generation_revoked
    );

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn autonomous_rsi_store_loop_nssa_definit_gate_generality() {
    let root = repo_root();
    let kernel_path = root.join("kernels/verify/tcb_nssa_definit_gate.nssa");
    let store_dir = fresh_temp_store_dir("nssa-definit-gate");

    let mut cfg = AutonomousRsiLoopConfig::new(
        kernel_path,
        Stage1TcbRole::NssaDefInitGate,
        store_dir.clone(),
    );
    cfg.inject_mutant = true;

    let receipt = run_autonomous_rsi_store_loop(&cfg)
        .expect("closed autonomous RSI loop on nssa_definit_gate");

    assert_eq!(receipt.schema, AUTONOMOUS_RSI_LOOP_SCHEMA_V1);
    assert_eq!(receipt.role, "nssa_definit_gate");
    assert!(receipt.spec_id_preserved);
    assert!(receipt.dst_mutant_killed);
    assert!(receipt.dst_mutant_lean_skipped);
    assert_eq!(receipt.dst_shrunk_counterexample_len, 1);
    assert!(receipt.dst_vectors_passed >= MIN_RSI_DST_VECTOR_COUNT);
    assert!(receipt.pareto_improved);
    assert!(receipt.code_bytes_saved > 0);
    assert_eq!(receipt.hotswap_old_generation, 1);
    assert_eq!(receipt.hotswap_new_generation, 2);
    assert!(receipt.old_generation_revoked);
    assert!(verify_autonomous_rsi_receipt_blake3(&receipt));

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn noble_cli_store_optimize_loop_json_roundtrip_and_fail_closed_role() {
    let root = repo_root();
    let noble_bin = PathBuf::from(env!("CARGO_BIN_EXE_noble"));
    let kernel_path = root.join("kernels/verify/tcb_cic_policy_gate.nssa");
    let store_dir = fresh_temp_store_dir("cli-roundtrip");

    // 1. Valid CLI round-trip with `--inject-mutant --json`.
    let out = Command::new(&noble_bin)
        .args([
            "store",
            "optimize-loop",
            "--kernel",
            kernel_path.to_str().expect("kernel path utf8"),
            "--role",
            "cic_policy_gate",
            "--store-dir",
            store_dir.to_str().expect("store dir utf8"),
            "--inject-mutant",
            "--json",
        ])
        .output()
        .expect("spawn noble store optimize-loop");
    assert!(
        out.status.success(),
        "noble store optimize-loop failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let receipt: AutonomousRsiLoopReceipt = serde_json::from_slice(&out.stdout)
        .expect("parse noble-autonomous-rsi-loop/v1 JSON receipt");
    assert_eq!(receipt.schema, AUTONOMOUS_RSI_LOOP_SCHEMA_V1);
    assert!(receipt.spec_id_preserved);
    assert!(receipt.dst_mutant_killed);
    assert!(receipt.dst_mutant_lean_skipped);
    assert_eq!(receipt.dst_shrunk_counterexample_len, 1);
    assert_eq!(receipt.hotswap_old_generation, 1);
    assert_eq!(receipt.hotswap_new_generation, 2);
    assert!(receipt.old_generation_revoked);
    assert!(receipt.pareto_improved);
    assert!(receipt.code_bytes_saved > 0);
    assert!(verify_autonomous_rsi_receipt_blake3(&receipt));

    // 2. Fail-closed CLI check on unknown `--role`.
    let bad_out = Command::new(&noble_bin)
        .args([
            "store",
            "optimize-loop",
            "--kernel",
            kernel_path.to_str().expect("kernel path utf8"),
            "--role",
            "nonexistent_role",
            "--store-dir",
            store_dir.to_str().expect("store dir utf8"),
        ])
        .output()
        .expect("spawn noble store optimize-loop bad role");
    assert!(!bad_out.status.success(), "unknown role must fail closed");
    assert!(
        parse_stage1_tcb_role("nonexistent_role").is_err(),
        "parse_stage1_tcb_role must reject unknown roles"
    );

    let _ = fs::remove_dir_all(&store_dir);
}

#[derive(Clone, Copy)]
struct TestElfPhdr {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
}

fn build_test_pvh_elf64(
    e_type: u16,
    e_machine: u16,
    e_entry: u64,
    phdrs: &[TestElfPhdr],
    total_len: usize,
) -> Vec<u8> {
    let min_len = 64usize
        .saturating_add(phdrs.len().saturating_mul(56))
        .max(total_len);
    let mut img = vec![0u8; min_len];
    img[0..4].copy_from_slice(b"\x7fELF");
    img[4] = 2; // ELFCLASS64
    img[5] = 1; // ELFDATA2LSB
    img[6] = 1; // EV_CURRENT
    img[16..18].copy_from_slice(&e_type.to_le_bytes());
    img[18..20].copy_from_slice(&e_machine.to_le_bytes());
    img[20..24].copy_from_slice(&1u32.to_le_bytes());
    img[24..32].copy_from_slice(&e_entry.to_le_bytes());
    img[32..40].copy_from_slice(&64u64.to_le_bytes());
    img[52..54].copy_from_slice(&64u16.to_le_bytes());
    img[54..56].copy_from_slice(&56u16.to_le_bytes());
    img[56..58].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());
    for (idx, p) in phdrs.iter().enumerate() {
        let off = 64 + idx * 56;
        img[off..off + 4].copy_from_slice(&p.p_type.to_le_bytes());
        img[off + 4..off + 8].copy_from_slice(&p.p_flags.to_le_bytes());
        img[off + 8..off + 16].copy_from_slice(&p.p_offset.to_le_bytes());
        img[off + 16..off + 24].copy_from_slice(&p.p_vaddr.to_le_bytes());
        img[off + 24..off + 32].copy_from_slice(&p.p_paddr.to_le_bytes());
        img[off + 32..off + 40].copy_from_slice(&p.p_filesz.to_le_bytes());
        img[off + 40..off + 48].copy_from_slice(&p.p_memsz.to_le_bytes());
        img[off + 48..off + 56].copy_from_slice(&0x1000u64.to_le_bytes());
    }
    img
}

#[test]
fn autonomous_rsi_store_loop_elf_pvh_gate_live_silicon_and_invariant8_parity() {
    const ET_EXEC: u16 = 2;
    const ET_DYN: u16 = 3;
    const EM_X86_64: u16 = 62;
    const EM_AARCH64: u16 = 183;
    const EM_RISCV: u16 = 243;
    const PT_LOAD: u32 = 1;
    const PT_DYNAMIC: u32 = 2;
    const PT_INTERP: u32 = 3;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;

    assert_eq!(
        parse_stage1_tcb_role("elf_pvh_gate"),
        Ok(Stage1TcbRole::ElfPvhGate)
    );
    assert_eq!(
        parse_stage1_tcb_role("elf-pvh-gate"),
        Ok(Stage1TcbRole::ElfPvhGate)
    );

    let root = repo_root();
    let kernel_path = root.join("kernels/verify/tcb_elf_pvh_gate.nssa");
    let store_dir = fresh_temp_store_dir("elf-pvh-gate");

    let mut cfg =
        AutonomousRsiLoopConfig::new(kernel_path, Stage1TcbRole::ElfPvhGate, store_dir.clone());
    cfg.inject_mutant = true;

    let receipt =
        run_autonomous_rsi_store_loop(&cfg).expect("closed autonomous RSI loop on elf_pvh_gate");

    // 1. Receipt schema & cryptographic self-digest integrity.
    assert_eq!(receipt.schema, AUTONOMOUS_RSI_LOOP_SCHEMA_V1);
    assert_eq!(receipt.role, "elf_pvh_gate");
    assert_eq!(receipt.symbol_name, "elf_pvh_gate_exec");
    assert_eq!(receipt.kernel_fn_name, "tcb_elf_pvh_gate");
    assert!(verify_autonomous_rsi_receipt_blake3(&receipt));

    // 2. Spec/Impl separation: spec_id is strictly immutable across the loop.
    assert!(receipt.spec_id_preserved);
    assert_eq!(receipt.spec_id, receipt.spec_id_before);
    assert_eq!(receipt.spec_id_before, receipt.spec_id_after);
    assert_eq!(receipt.spec_id.len(), 64);

    // 3. ChaosControl DST killed the Invariant #8 mutant (dropped `p_paddr == p_vaddr`) BEFORE Lean.
    assert!(receipt.dst_mutant_injected);
    assert!(receipt.dst_mutant_killed);
    assert!(receipt.dst_mutant_lean_skipped);
    assert_eq!(receipt.dst_shrunk_counterexample_len, 1);
    assert!(
        receipt.dst_mutant_kill_us < 50_000,
        "ChaosControl DST mutant kill must be < 50 ms (got {} us)",
        receipt.dst_mutant_kill_us
    );
    let mutant_verdict = receipt
        .dst_mutant_verdict
        .as_ref()
        .expect("mutant verdict present");
    assert!(mutant_verdict.dst_falsified);
    assert!(!mutant_verdict.lean_invoked);
    let cx = mutant_verdict
        .counterexample
        .as_ref()
        .expect("shrunk counterexample witness present");
    assert_eq!(cx.shrunk_vector_count, 1);
    assert!(cx.original_vector_count >= MIN_RSI_DST_VECTOR_COUNT);
    assert_eq!(cx.expected_rc, 12);
    assert_ne!(cx.expected_rc, cx.actual_rc);
    assert_eq!(cx.counterexample_blake3.len(), 64);

    // 4. Valid optimized regalloc candidate proved by Lean 4.35 -> NLD1 -> .npkg v3 + Pareto gain.
    assert!(!receipt.dst_candidate_verdict.dst_falsified);
    assert!(receipt.dst_candidate_verdict.lean_invoked);
    assert!(receipt.dst_vectors_passed >= MIN_RSI_DST_VECTOR_COUNT);
    assert!(receipt.pareto_improved);
    assert!(
        receipt.candidate_code_bytes < receipt.baseline_code_bytes,
        "regalloc ({} B) should strictly shrink baseline ({} B)",
        receipt.candidate_code_bytes,
        receipt.baseline_code_bytes
    );
    assert_eq!(
        receipt.code_bytes_saved,
        receipt.baseline_code_bytes - receipt.candidate_code_bytes
    );
    assert_ne!(receipt.baseline_npkg_blake3, receipt.candidate_npkg_blake3);
    assert_ne!(
        receipt.baseline_exec_text_blake3,
        receipt.candidate_exec_text_blake3
    );

    // 5. CAS store blobs exist with exact BLAKE3 digests, and atomic Gen 1 -> Gen 2 hot-swap + revoke succeeded.
    let base_blob = Path::new(&receipt.store_baseline_npkg_path);
    let cand_blob = Path::new(&receipt.store_candidate_npkg_path);
    assert!(base_blob.is_file());
    assert!(cand_blob.is_file());
    assert_eq!(
        blake3::hash(&fs::read(base_blob).expect("read baseline blob"))
            .to_hex()
            .as_str(),
        receipt.baseline_npkg_blake3
    );
    assert_eq!(
        blake3::hash(&fs::read(cand_blob).expect("read candidate blob"))
            .to_hex()
            .as_str(),
        receipt.candidate_npkg_blake3
    );
    assert_eq!(receipt.hotswap_old_generation, 1);
    assert_eq!(receipt.hotswap_new_generation, 2);
    assert!(receipt.old_generation_revoked);
    assert_eq!(receipt.active_rx_regions_after_hotswap, 1);
    assert_eq!(receipt.revoked_rx_regions_after_hotswap, 1);
    assert_eq!(receipt.gen1_live_vectors_verified, 16);
    assert_eq!(receipt.gen2_live_vectors_verified, 16);

    // 6. Direct Stage-0-admitted live silicon dispatch via `dispatch_stage1_elf_pvh_gate`
    //    over the CAS-published Gen-2 `regalloc` `.npkg` v3 covering valid + all 14 error classes!
    let valid_x86 = build_test_pvh_elf64(
        ET_EXEC,
        EM_X86_64,
        0x0020_0000,
        &[
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x180,
                p_vaddr: 0x0020_0000,
                p_paddr: 0x0020_0000,
                p_filesz: 128,
                p_memsz: 128,
            },
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R,
                p_offset: 0x200,
                p_vaddr: 0x0020_1000,
                p_paddr: 0x0020_1000,
                p_filesz: 64,
                p_memsz: 64,
            },
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_W,
                p_offset: 0x240,
                p_vaddr: 0x0020_2000,
                p_paddr: 0x0020_2000,
                p_filesz: 64,
                p_memsz: 256,
            },
        ],
        1024,
    );
    let valid_arm = build_test_pvh_elf64(
        ET_EXEC,
        EM_AARCH64,
        0x0040_0000,
        &[
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x100,
                p_vaddr: 0x0040_0000,
                p_paddr: 0x0040_0000,
                p_filesz: 64,
                p_memsz: 64,
            },
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_W,
                p_offset: 0x140,
                p_vaddr: 0x0040_1000,
                p_paddr: 0x0040_1000,
                p_filesz: 32,
                p_memsz: 64,
            },
        ],
        512,
    );
    let valid_rv = build_test_pvh_elf64(
        ET_EXEC,
        EM_RISCV,
        0x8000_0000,
        &[TestElfPhdr {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_X,
            p_offset: 0x100,
            p_vaddr: 0x8000_0000,
            p_paddr: 0x8000_0000,
            p_filesz: 64,
            p_memsz: 64,
        }],
        512,
    );

    let bad_short = vec![0x7f, b'E', b'L', b'F']; // err 1
    let mut bad_magic = valid_x86.clone();
    bad_magic[0] = 0; // err 2
    let mut bad_ident = valid_x86.clone();
    bad_ident[4] = 1; // ELFCLASS32 -> err 3
    let mut bad_et_dyn = valid_x86.clone();
    bad_et_dyn[16..18].copy_from_slice(&ET_DYN.to_le_bytes()); // err 4
    let mut bad_machine = valid_x86.clone();
    bad_machine[18..20].copy_from_slice(&3u16.to_le_bytes()); // err 5
    let mut bad_geom = valid_x86.clone();
    bad_geom[52..54].copy_from_slice(&60u16.to_le_bytes()); // err 6
    let mut bad_phnum = valid_x86.clone();
    bad_phnum[56..58].copy_from_slice(&17u16.to_le_bytes()); // err 7
    let mut bad_phoff = valid_x86.clone();
    bad_phoff[32..40].copy_from_slice(&1000u64.to_le_bytes()); // err 8
    let bad_pt_dynamic = build_test_pvh_elf64(
        ET_EXEC,
        EM_X86_64,
        0x0020_0000,
        &[
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x100,
                p_vaddr: 0x0020_0000,
                p_paddr: 0x0020_0000,
                p_filesz: 64,
                p_memsz: 64,
            },
            TestElfPhdr {
                p_type: PT_DYNAMIC,
                p_flags: PF_R | PF_W,
                p_offset: 0x140,
                p_vaddr: 0x0020_1000,
                p_paddr: 0x0020_1000,
                p_filesz: 16,
                p_memsz: 16,
            },
        ],
        512,
    ); // err 9
    let bad_pt_interp = build_test_pvh_elf64(
        ET_EXEC,
        EM_X86_64,
        0x0020_0000,
        &[
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x100,
                p_vaddr: 0x0020_0000,
                p_paddr: 0x0020_0000,
                p_filesz: 64,
                p_memsz: 64,
            },
            TestElfPhdr {
                p_type: PT_INTERP,
                p_flags: PF_R,
                p_offset: 0x140,
                p_vaddr: 0x0020_1000,
                p_paddr: 0x0020_1000,
                p_filesz: 16,
                p_memsz: 16,
            },
        ],
        512,
    ); // err 9
    let bad_filesz = build_test_pvh_elf64(
        ET_EXEC,
        EM_X86_64,
        0x0020_0000,
        &[TestElfPhdr {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_X,
            p_offset: 0x100,
            p_vaddr: 0x0020_0000,
            p_paddr: 0x0020_0000,
            p_filesz: 128,
            p_memsz: 64,
        }],
        512,
    ); // err 10
    let bad_wx = build_test_pvh_elf64(
        ET_EXEC,
        EM_X86_64,
        0x0020_0000,
        &[TestElfPhdr {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_W | PF_X,
            p_offset: 0x100,
            p_vaddr: 0x0020_0000,
            p_paddr: 0x0020_0000,
            p_filesz: 64,
            p_memsz: 64,
        }],
        512,
    ); // err 11
    let bad_paddr_mismatch = build_test_pvh_elf64(
        ET_EXEC,
        EM_X86_64,
        0x0020_0000,
        &[
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x100,
                p_vaddr: 0x0020_0000,
                p_paddr: 0x0020_0000,
                p_filesz: 64,
                p_memsz: 0x1000,
            },
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_W,
                p_offset: 0x140,
                p_vaddr: 0x0040_0000,
                p_paddr: 0x0020_0000,
                p_filesz: 32,
                p_memsz: 64,
            },
        ],
        512,
    ); // err 12 (Invariant #8: non-exec PT_LOAD p_paddr != p_vaddr aliasing PF_X)
    let bad_phys_overlap = build_test_pvh_elf64(
        ET_EXEC,
        EM_X86_64,
        0x0020_0000,
        &[
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x100,
                p_vaddr: 0x0020_0000,
                p_paddr: 0x0020_0000,
                p_filesz: 64,
                p_memsz: 0x2000,
            },
            TestElfPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_W,
                p_offset: 0x140,
                p_vaddr: 0x0020_1000,
                p_paddr: 0x0020_1000,
                p_filesz: 32,
                p_memsz: 0x1000,
            },
        ],
        512,
    ); // err 13 (Invariant #8: overlapping non-exec PT_LOAD aliasing PF_X)
    let bad_no_rx = build_test_pvh_elf64(
        ET_EXEC,
        EM_X86_64,
        0x0020_0000,
        &[TestElfPhdr {
            p_type: PT_LOAD,
            p_flags: PF_R | PF_W,
            p_offset: 0x100,
            p_vaddr: 0x0020_0000,
            p_paddr: 0x0020_0000,
            p_filesz: 64,
            p_memsz: 64,
        }],
        512,
    ); // err 14

    let inputs: [&[u8]; 18] = [
        &valid_x86,
        &valid_arm,
        &valid_rv,
        &bad_short,
        &bad_magic,
        &bad_ident,
        &bad_et_dyn,
        &bad_machine,
        &bad_geom,
        &bad_phnum,
        &bad_phoff,
        &bad_pt_dynamic,
        &bad_pt_interp,
        &bad_filesz,
        &bad_wx,
        &bad_paddr_mismatch,
        &bad_phys_overlap,
        &bad_no_rx,
    ];
    let summaries =
        dispatch_cas_elf_pvh_gate_batch(&store_dir, cand_blob, &receipt.spec_id, &inputs)
            .expect("live silicon dispatch_stage1_elf_pvh_gate batch on Gen-2 regalloc .npkg v3");

    let expected: [Stage1ElfPvhSummary; 18] = [
        Stage1ElfPvhSummary {
            status: 0,
            pt_load_count: 3,
            rx_load_count: 1,
            entry_vaddr: 0x0020_0000,
        },
        Stage1ElfPvhSummary {
            status: 0,
            pt_load_count: 2,
            rx_load_count: 1,
            entry_vaddr: 0x0040_0000,
        },
        Stage1ElfPvhSummary {
            status: 0,
            pt_load_count: 1,
            rx_load_count: 1,
            entry_vaddr: 0x8000_0000,
        },
        Stage1ElfPvhSummary {
            status: 1,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 2,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 3,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 4,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 5,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 6,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 7,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 8,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 9,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 9,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 10,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 11,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 12,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 13,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
        Stage1ElfPvhSummary {
            status: 14,
            pt_load_count: 0,
            rx_load_count: 0,
            entry_vaddr: 0,
        },
    ];
    assert_eq!(summaries.as_slice(), expected.as_slice());
    assert!(summaries[0].is_valid());
    assert!(!summaries[6].is_valid());

    eprintln!(
        "ELF_PVH_GATE RSI LOOP: baseline={} B -> regalloc={} B (saved={} B), stack={} B -> {} B, mutant_kill={} us (shrunk {} -> {}), gen {} -> {} revoked={}",
        receipt.baseline_code_bytes,
        receipt.candidate_code_bytes,
        receipt.code_bytes_saved,
        receipt.baseline_stack_bound_bytes,
        receipt.candidate_stack_bound_bytes,
        receipt.dst_mutant_kill_us,
        cx.original_vector_count,
        cx.shrunk_vector_count,
        receipt.hotswap_old_generation,
        receipt.hotswap_new_generation,
        receipt.old_generation_revoked
    );

    let _ = fs::remove_dir_all(&store_dir);
}
