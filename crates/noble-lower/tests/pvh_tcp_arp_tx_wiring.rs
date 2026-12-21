#![forbid(unsafe_code)]
//! Integration tests for PVH `pvh_tcp_arp_tx.nssa` 10-kernel unikernel wiring
//! (`crates/noble-lower/src/unikernel.rs` + `unikernel_net.rs`):
//! 1. Equal-`-O2` (`UNIKERNEL_C_OPT_FLAG = "-O2"`) full PVH ELF64 comparison:
//!    10-kernel (`-DNOBLE_VERIFIED_TCP_ARP_TX` + Page 2 `noble_pvh_tcp_arp_tx_verified_rx`)
//!    vs 9-kernel baseline (without `-DNOBLE_VERIFIED_TCP_ARP_TX`), asserting strict monotonic
//!    drop in `c_text_section_bytes` / `elf_text_section_bytes_diagnostic` (zero ratio gaming!),
//!    `wx_segments_count == 0`, exact 3 × 4 KiB hardware-RX `.text.noble_verified` pages
//!    (`12,288 B`), and `verified_kernels_count == 10`.
//! 2. Explicit Option-B `.so` + pinned BLAKE3 loading AND fail-closed hash-mismatch rejection
//!    (`E_UNIKERNEL_TEXT_HASH_MISMATCH`).
//! 3. `TamperTcpArpTx` mutates Page 2 byte 0 cleanly.
//! 4. `StubTcpArpTx` builds cleanly with `-DNOBLE_VERIFIED_TCP_ARP_TX` AND `llvm-nm` symbol
//!    inspection confirms C checksum fallback helpers are compiled out completely (`#ifdef`).

use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::avx2_emit::{emit_resp_index_avx512_text, package_pic_text_as_elf64_so};
use noble_lower::emit_kernels::{
    emit_bytes_eq_avx512_text, emit_fnv1a_text, emit_rfc1071_cksum_text, Fnv1aParams,
    FNV1A_STD_OFFSET_BASIS, FNV1A_STD_PRIME,
};
use noble_lower::pcc_elf::PCC_TEXT_DOMAIN;
use noble_lower::pcc_mem::{
    embed_mem_pcc_note_in_elf, NoblePccMemProofNote, UnboundedLoopSpec, PCC_MEM_PROOF_SCHEMA_V3,
};
use noble_lower::proof_scope::ProofScope;
use noble_lower::store_world_emit::compile_store_world_ssa_with_sw_store;
use noble_lower::unikernel::{
    emit_virtio_rx_consume_text, emit_virtio_rx_recycle_text, emit_virtio_tx_reclaim_text,
    emit_virtio_tx_submit_text, run_build_unikernel, run_build_unikernel_with_tcp_arp_tx,
    BuildUnikernelArgs, PvhTcpArpTxBuildSpec, UnikernelDiagnosticMode, UnikernelMode,
    DEFAULT_BYTES_EQ_FN, DEFAULT_CKSUM_FN, DEFAULT_FNV1A_FN, DEFAULT_K1_FN, DEFAULT_K5_FN,
    DEFAULT_PVH_TCP_ARP_TX_FN, DEFAULT_RESP_CMD_ROUTER_FN, DEFAULT_RESP_INDEX_FN,
    DEFAULT_VIRTIO_CONSUME_FN, DEFAULT_VIRTIO_RECYCLE_FN, DEFAULT_VIRTIO_TX_RECLAIM_FN,
    DEFAULT_VIRTIO_TX_SUBMIT_FN, UNIKERNEL_C_OPT_FLAG, UNIKERNEL_RESP_MAX_ELF_BYTES,
    UNIKERNEL_VERIFIED_10SLOT_PAGE_BYTES, UNIKERNEL_VERIFIED_9SLOT_PAGE_BYTES,
};
use noble_ssa::ir::blake3_domain;

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn find_tool(candidates: &[&str], fallback: &str) -> PathBuf {
    for c in candidates {
        let p = PathBuf::from(c);
        if p.exists() {
            return p;
        }
    }
    PathBuf::from(fallback)
}

fn find_clang_and_lld() -> (PathBuf, PathBuf) {
    let clang = find_tool(
        &[
            "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang",
            "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
            "/run/current-system/sw/bin/clang",
        ],
        "clang",
    );
    let lld = find_tool(
        &[
            "/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/ld.lld",
            "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin/ld.lld",
            "/run/current-system/sw/bin/ld.lld",
        ],
        "ld.lld",
    );
    (clang, lld)
}

fn write_pic_so(dir: &Path, name: &str, fn_name: &str, text: &[u8]) -> (PathBuf, String) {
    let elf = package_pic_text_as_elf64_so(fn_name, text).expect("package PIC .so");
    let b3 = blake3_domain(PCC_TEXT_DOMAIN, text);
    let path = dir.join(name);
    std::fs::write(&path, &elf).expect("write PIC .so");
    (path, b3)
}

fn build_base_9kernel_args(
    dir: &Path,
    out_elf: PathBuf,
    diagnostic_mode: UnikernelDiagnosticMode,
    clang: PathBuf,
    lld: PathBuf,
) -> BuildUnikernelArgs {
    let ri_bytes = emit_resp_index_avx512_text(10);
    let ri_b3 = blake3_domain(PCC_TEXT_DOMAIN, &ri_bytes);
    let ri_raw = package_pic_text_as_elf64_so(DEFAULT_RESP_INDEX_FN, &ri_bytes)
        .expect("package resp_index .so");
    let ri_note = NoblePccMemProofNote {
        schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
        fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
        text_bytes_hex: bytes_to_hex(&ri_bytes),
        text_blake3: ri_b3.clone(),
        ssa_source: "fn resp_index_lf(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 { ret 0 }".to_string(),
        ssa_blake3: blake3_domain("noble-pcc-ssa/v1", b"resp_index_lf"),
        bounded_lengths: vec![],
        max_unroll: 0,
        fuel: 0,
        writable_buf_params: vec!["%out_offsets".to_string()],
        lean_version: "4.35.0".to_string(),
        verified_axioms: vec![
            "propext".to_string(),
            "Classical.choice".to_string(),
            "Quot.sound".to_string(),
        ],
        proof_cache_key: "test-tcp-arp-tx".to_string(),
        assurance_tier: "tier0-independent-kernel".to_string(),
        frame_condition_proved: true,
        btv_proved: true,
        proof_scope: Some(ProofScope::Unbounded {
            max_admissible_len: 4_611_686_018_427_387_903,
        }),
        unbounded_loop_spec: Some(UnboundedLoopSpec {
            loop_bound_param: "%n".to_string(),
            invariant_kind: "x86_64_avx512_bmi_resp_index_pure_kernel_v1".to_string(),
            max_admissible_len: 4_611_686_018_427_387_903,
            max_admissible_len_str: Some("4611686018427387903".to_string()),
            writable_words: 1,
        }),
        requires_avx2_popcnt: Some(false),
        requires_avx512bw: Some(true),
    };
    let ri_pcc_so = embed_mem_pcc_note_in_elf(&ri_raw, &ri_note).expect("embed PCC note");
    let ri_path = dir.join("resp_index.pcc.so");
    std::fs::write(&ri_path, &ri_pcc_so).expect("write resp_index.pcc.so");

    let fnv_bytes = emit_fnv1a_text(Fnv1aParams {
        offset_basis: FNV1A_STD_OFFSET_BASIS,
        prime: FNV1A_STD_PRIME,
    });
    let eq_bytes = emit_bytes_eq_avx512_text();
    let ck_bytes = emit_rfc1071_cksum_text();
    let vc_bytes = emit_virtio_rx_consume_text();
    let vr_bytes = emit_virtio_rx_recycle_text();
    let tx_rec_bytes = emit_virtio_tx_reclaim_text();
    let tx_sub_bytes = emit_virtio_tx_submit_text();

    let (fnv_path, fnv_b3) = write_pic_so(dir, "fnv1a.so", DEFAULT_FNV1A_FN, &fnv_bytes);
    let (eq_path, eq_b3) = write_pic_so(dir, "bytes_eq.so", DEFAULT_BYTES_EQ_FN, &eq_bytes);
    let (ck_path, ck_b3) = write_pic_so(dir, "cksum.so", DEFAULT_CKSUM_FN, &ck_bytes);
    let (vc_path, vc_b3) = write_pic_so(dir, "virtio_consume.so", DEFAULT_VIRTIO_CONSUME_FN, &vc_bytes);
    let (vr_path, vr_b3) = write_pic_so(dir, "virtio_recycle.so", DEFAULT_VIRTIO_RECYCLE_FN, &vr_bytes);
    let (tx_rec_path, tx_rec_b3) = write_pic_so(dir, "virtio_tx_reclaim.so", DEFAULT_VIRTIO_TX_RECLAIM_FN, &tx_rec_bytes);
    let (tx_sub_path, tx_sub_b3) = write_pic_so(dir, "virtio_tx_submit.so", DEFAULT_VIRTIO_TX_SUBMIT_FN, &tx_sub_bytes);

    let rcr_nssa = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../kernels/nssa2/resp_cmd_router.nssa"),
    )
    .expect("read resp_cmd_router.nssa");
    let rcr_compiled = compile_store_world_ssa_with_sw_store(
        &rcr_nssa,
        Some(DEFAULT_RESP_CMD_ROUTER_FN),
        None,
    )
    .expect("compile resp_cmd_router.nssa");
    let rcr_path = dir.join("resp_cmd_router.so");
    std::fs::write(&rcr_path, &rcr_compiled.elf_bytes).expect("write resp_cmd_router.so");

    BuildUnikernelArgs {
        k1_pcc_path: None,
        k1_expected_blake3: None,
        k1_fn_name: DEFAULT_K1_FN.to_string(),
        k5_pcc_path: None,
        k5_expected_blake3: None,
        k5_fn_name: DEFAULT_K5_FN.to_string(),
        resp_index_pcc_path: Some(ri_path),
        resp_index_expected_blake3: Some(ri_b3),
        resp_index_fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
        fnv1a_pcc_path: Some(fnv_path),
        fnv1a_expected_blake3: Some(fnv_b3),
        fnv1a_fn_name: DEFAULT_FNV1A_FN.to_string(),
        bytes_eq_pcc_path: Some(eq_path),
        bytes_eq_expected_blake3: Some(eq_b3),
        bytes_eq_fn_name: DEFAULT_BYTES_EQ_FN.to_string(),
        cksum_pcc_path: Some(ck_path),
        cksum_expected_blake3: Some(ck_b3),
        cksum_fn_name: DEFAULT_CKSUM_FN.to_string(),
        virtio_consume_pcc_path: Some(vc_path),
        virtio_consume_expected_blake3: Some(vc_b3),
        virtio_consume_fn_name: DEFAULT_VIRTIO_CONSUME_FN.to_string(),
        virtio_recycle_pcc_path: Some(vr_path),
        virtio_recycle_expected_blake3: Some(vr_b3),
        virtio_recycle_fn_name: DEFAULT_VIRTIO_RECYCLE_FN.to_string(),
        virtio_tx_reclaim_pcc_path: Some(tx_rec_path),
        virtio_tx_reclaim_expected_blake3: Some(tx_rec_b3),
        virtio_tx_reclaim_fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string(),
        virtio_tx_submit_pcc_path: Some(tx_sub_path),
        virtio_tx_submit_expected_blake3: Some(tx_sub_b3),
        virtio_tx_submit_fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string(),
        resp_cmd_router_pcc_path: Some(rcr_path),
        resp_cmd_router_expected_blake3: Some(rcr_compiled.linked_text_blake3),
        resp_cmd_router_fn_name: DEFAULT_RESP_CMD_ROUTER_FN.to_string(),
        guest_ip: [172, 16, 2, 54],
        gateway_ip: [172, 16, 2, 1],
        output_path: out_elf,
        mode: UnikernelMode::RespServer,
        diagnostic_mode,
        clang_bin: clang,
        lld_bin: lld,
    }
}

#[test]
fn pvh_tcp_arp_tx_wiring_shrinks_equal_o2_unverified_text_and_proves_zero_c_fallback() {
    let (clang, lld) = find_clang_and_lld();
    let dir = std::env::temp_dir().join(format!(
        "noble_pvh_tcp_arp_tx_wiring_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir temp dir");

    // 1. Baseline 9-kernel PVH unikernel (equal -O2, WITHOUT -DNOBLE_VERIFIED_TCP_ARP_TX)
    let elf9_path = dir.join("unikernel_9k.elf");
    let args9 = build_base_9kernel_args(
        &dir,
        elf9_path.clone(),
        UnikernelDiagnosticMode::Normal,
        clang.clone(),
        lld.clone(),
    );
    let rec9 = run_build_unikernel(&args9).expect("build baseline 9-kernel PVH unikernel");
    assert_eq!(rec9.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
    assert_eq!(rec9.c_opt_flag, "-O2");
    assert_eq!(rec9.verified_kernels_count, 9);
    assert_eq!(
        rec9.verified_section_bytes,
        UNIKERNEL_VERIFIED_9SLOT_PAGE_BYTES as u64
    );
    assert!(
        !rec9.cflags.iter().any(|f| f == "-DNOBLE_VERIFIED_TCP_ARP_TX"),
        "9-kernel baseline MUST NOT define -DNOBLE_VERIFIED_TCP_ARP_TX"
    );

    // 2. 10-kernel PVH unikernel WITH pvh_tcp_arp_tx.nssa wired (equal -O2 + -DNOBLE_VERIFIED_TCP_ARP_TX)
    let elf10_path = dir.join("unikernel_10k.elf");
    let mut args10 = args9.clone();
    args10.output_path = elf10_path.clone();
    let rec10 = run_build_unikernel_with_tcp_arp_tx(&args10, &PvhTcpArpTxBuildSpec::embedded_default())
        .expect("build 10-kernel PVH unikernel with pvh_tcp_arp_tx.nssa");

    assert!(rec10.base.built);
    assert_eq!(rec10.base.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
    assert_eq!(rec10.base.c_opt_flag, "-O2");
    assert_eq!(rec10.base.verified_kernels_count, 10);
    assert_eq!(
        rec10.base.verified_section_bytes,
        UNIKERNEL_VERIFIED_10SLOT_PAGE_BYTES as u64
    );
    assert_eq!(rec10.base.elf_audit.wx_segments_count, 0);
    assert!(rec10.base.elf_audit.pt_note_found);
    assert!(rec10.base.elf_audit.elf_size_bytes < UNIKERNEL_RESP_MAX_ELF_BYTES);
    assert!(rec10.tcp_arp_tx_c_fallback_compiled_out);
    assert!(
        rec10
            .base
            .cflags
            .iter()
            .any(|f| f == "-DNOBLE_VERIFIED_TCP_ARP_TX"),
        "10-kernel profile MUST pass -DNOBLE_VERIFIED_TCP_ARP_TX"
    );
    assert_eq!(rec10.pvh_tcp_arp_tx_fn_name, DEFAULT_PVH_TCP_ARP_TX_FN);
    assert!(
        rec10.pvh_tcp_arp_tx_text_len > 0 && rec10.pvh_tcp_arp_tx_text_len <= 4096,
        "pvh_tcp_arp_tx must fit in a single 4 KiB hardware-RX page, got {} B",
        rec10.pvh_tcp_arp_tx_text_len
    );
    assert_eq!(
        rec10.base.verified_total_text_bytes,
        rec9.verified_total_text_bytes + rec10.pvh_tcp_arp_tx_text_len
    );

    println!(
        "PVH equal-O2 unverified C .text: 9-kernel={} B -> 10-kernel(+pvh_tcp_arp_tx)={} B (delta=-{} B); \
         pvh_tcp_arp_tx={} B (vaddr={}, blake3={})",
        rec9.c_text_section_bytes,
        rec10.base.c_text_section_bytes,
        rec9.c_text_section_bytes.saturating_sub(rec10.base.c_text_section_bytes),
        rec10.pvh_tcp_arp_tx_text_len,
        rec10.pvh_tcp_arp_tx_vaddr,
        rec10.pvh_tcp_arp_tx_text_blake3
    );

    // Monotonic drop in equal-`-O2` unverified C `.text` bytes (zero ratio gaming!)
    assert!(
        rec10.base.c_text_section_bytes < rec9.c_text_section_bytes,
        "equal-O2 unverified C .text MUST drop monotonically with pvh_tcp_arp_tx.nssa wired: \
         10-kernel={} B vs 9-kernel baseline={} B",
        rec10.base.c_text_section_bytes,
        rec9.c_text_section_bytes
    );

    // 3. Explicit .so + pinned BLAKE3 loading AND fail-closed wrong-BLAKE3 rejection
    let tcp_nssa = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../kernels/nssa2/pvh_tcp_arp_tx.nssa"),
    )
    .expect("read pvh_tcp_arp_tx.nssa");
    let reg = noble_ssa::nssa_call_ir::CalleeRegistry::with_builtin_proved_kernels();
    let tcp_parsed = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(&tcp_nssa, &reg)
        .expect("parse pvh_tcp_arp_tx.nssa");
    let tcp_regalloc = noble_lower::store_world_regalloc::compile_store_world_regalloc(&tcp_parsed)
        .expect("regalloc-compile pvh_tcp_arp_tx.nssa");
    let tcp_elf = package_pic_text_as_elf64_so(DEFAULT_PVH_TCP_ARP_TX_FN, &tcp_regalloc.text_bytes)
        .expect("package pvh_tcp_arp_tx.so");
    let tcp_b3 = blake3_domain(PCC_TEXT_DOMAIN, &tcp_regalloc.text_bytes);
    let tcp_so_path = dir.join("pvh_tcp_arp_tx.so");
    std::fs::write(&tcp_so_path, &tcp_elf).expect("write pvh_tcp_arp_tx.so");

    let mut args10_pinned = args10.clone();
    args10_pinned.output_path = dir.join("unikernel_10k_pinned.elf");
    let rec10_pinned = run_build_unikernel_with_tcp_arp_tx(
        &args10_pinned,
        &PvhTcpArpTxBuildSpec {
            pvh_tcp_arp_tx_pcc_path: Some(tcp_so_path.clone()),
            pvh_tcp_arp_tx_expected_blake3: Some(tcp_b3),
            pvh_tcp_arp_tx_fn_name: DEFAULT_PVH_TCP_ARP_TX_FN.to_string(),
        },
    )
    .expect("explicit pinned pvh_tcp_arp_tx.so must succeed");
    assert_eq!(
        rec10_pinned.pvh_tcp_arp_tx_text_blake3,
        rec10.pvh_tcp_arp_tx_text_blake3
    );

    let wrong_b3 = "00".repeat(32);
    let err = run_build_unikernel_with_tcp_arp_tx(
        &args10_pinned,
        &PvhTcpArpTxBuildSpec {
            pvh_tcp_arp_tx_pcc_path: Some(tcp_so_path),
            pvh_tcp_arp_tx_expected_blake3: Some(wrong_b3),
            pvh_tcp_arp_tx_fn_name: DEFAULT_PVH_TCP_ARP_TX_FN.to_string(),
        },
    )
    .expect_err("wrong pvh_tcp_arp_tx BLAKE3 MUST fail closed");
    assert_eq!(err.code, "E_UNIKERNEL_TEXT_HASH_MISMATCH");

    // 4. TamperTcpArpTx negative control: mutates Page 2 byte 0 cleanly
    let mut args10_tamper = args10.clone();
    args10_tamper.output_path = dir.join("unikernel_10k_tamper.elf");
    args10_tamper.diagnostic_mode = UnikernelDiagnosticMode::TamperTcpArpTx;
    let rec10_tamper = run_build_unikernel_with_tcp_arp_tx(
        &args10_tamper,
        &PvhTcpArpTxBuildSpec::embedded_default(),
    )
    .expect("TamperTcpArpTx diagnostic build succeeds while proving mutation occurred");
    assert_eq!(rec10_tamper.base.diagnostic_mode, "tamper-tcp-arp-tx");
    let normal_bytes = std::fs::read(&elf10_path).expect("read normal 10k elf");
    let tamper_bytes = std::fs::read(&args10_tamper.output_path).expect("read tamper 10k elf");
    assert_ne!(
        normal_bytes, tamper_bytes,
        "TamperTcpArpTx must mutate Page 2 RX bytes"
    );

    // 5. StubTcpArpTx ablation build: compiles & links with -DNOBLE_VERIFIED_TCP_ARP_TX and
    //    `stub_pvh_tcp_arp_tx_fail`, proving zero C checksum/ARP/TCP fallback symbols remain.
    let mut args10_stub = args10.clone();
    args10_stub.output_path = dir.join("unikernel_10k_stub.elf");
    args10_stub.diagnostic_mode = UnikernelDiagnosticMode::StubTcpArpTx;
    let rec10_stub = run_build_unikernel_with_tcp_arp_tx(
        &args10_stub,
        &PvhTcpArpTxBuildSpec::embedded_default(),
    )
    .expect("StubTcpArpTx diagnostic build must succeed with zero C fallback");
    assert_eq!(rec10_stub.base.diagnostic_mode, "stub-tcp-arp-tx");
    assert!(rec10_stub.tcp_arp_tx_c_fallback_compiled_out);
    assert_eq!(rec10_stub.base.elf_audit.wx_segments_count, 0);

    // Verify via llvm-nm / nm that C fallback checksum helpers are completely absent from
    // the 10-kernel ELF while `noble_pvh_tcp_arp_tx_verified_rx` & `noble_net_register_tcp_arp_tx_fn`
    // are present!
    let nm_bin = find_tool(
        &[
            "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin/llvm-nm",
            "/run/current-system/sw/bin/nm",
        ],
        "nm",
    );
    let out = Command::new(&nm_bin)
        .arg(&elf10_path)
        .output()
        .expect("run llvm-nm on 10-kernel PVH ELF");
    assert!(out.status.success(), "llvm-nm must succeed");
    let syms = String::from_utf8_lossy(&out.stdout);
    assert!(
        syms.contains("noble_pvh_tcp_arp_tx_verified_rx"),
        "10-kernel ELF must export noble_pvh_tcp_arp_tx_verified_rx"
    );
    assert!(
        syms.contains("noble_net_register_tcp_arp_tx_fn"),
        "10-kernel ELF must include noble_net_register_tcp_arp_tx_fn"
    );
    assert!(
        !syms.contains(" csum_add_bytes\n") && !syms.contains(" csum_finish\n"),
        "C checksum fallback helpers must be compiled out under -DNOBLE_VERIFIED_TCP_ARP_TX"
    );

    // And confirm the stub ablation ELF links `stub_pvh_tcp_arp_tx_fail` cleanly with zero C fallback
    let out_stub = Command::new(&nm_bin)
        .arg(&args10_stub.output_path)
        .output()
        .expect("run llvm-nm on stub-ablation PVH ELF");
    assert!(out_stub.status.success());
    let syms_stub = String::from_utf8_lossy(&out_stub.stdout);
    assert!(
        syms_stub.contains("stub_pvh_tcp_arp_tx_fail"),
        "StubTcpArpTx ELF must link stub_pvh_tcp_arp_tx_fail"
    );
    assert!(
        !syms_stub.contains(" csum_add_bytes\n") && !syms_stub.contains(" csum_finish\n"),
        "StubTcpArpTx ELF must also have zero C checksum fallback"
    );

    let _ = std::fs::remove_dir_all(&dir);
}
