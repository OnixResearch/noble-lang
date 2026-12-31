#![forbid(unsafe_code)]
//! Noble v1.2.0 Track 6: Monotonic PVH Unikernel Unverified C-Shell Burn-Down Tests.
//!
//! 1. Verifies `kernels/os/os_resp_frame_parse.nssa` via `noble-ssa` definite-assignment
//!    parser, `eval_store_world_ssa` behavioral oracle (decimal u64 parsing + overflow/bound
//!    rejection, all 10 RESP2 case-insensitive commands + unknown, inline whitespace tokenizer),
//!    AND `noble-lower` StoreWorld + regalloc compilation (fitting inside one <= 4 KiB W^X RX page).
//! 2. Compares equal-`-O2` (`UNIKERNEL_C_OPT_FLAG = "-O2"`) PVH ELFs:
//!    9-kernel baseline -> 10-kernel (`+pvh_tcp_arp_tx`) -> 13-kernel (`+resp_reply_format`
//!    `+pvh_kv_slab` `+os_resp_frame_parse`), asserting strict monotonic drops in BOTH
//!    `c_text_section_bytes` AND authoritative `PF_X` `unverified_text_bytes`.
//! 3. Proves fail-closed negative controls:
//!    - Wrong BLAKE3 on explicit `.so` -> `E_UNIKERNEL_TEXT_HASH_MISMATCH`
//!    - `TamperRespFrameParse` mutates Page 5 RX bytes cleanly
//!    - `StubRespFrameParse` links `stub_os_resp_frame_parse_fail` with ZERO C fallback symbols
//!      (`resp_parse_dec_u64`, `resp_cmd_eq`, `resp_ascii_upper`, `resp_u64_digits`, `resp_fmt_u64`,
//!      `csum_add_bytes`, `csum_finish`) remaining in the linked PVH ELF.

use std::collections::BTreeMap;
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
use noble_lower::store_world_regalloc::compile_store_world_regalloc;
use noble_lower::unikernel::{
    emit_virtio_rx_consume_text, emit_virtio_rx_recycle_text, emit_virtio_tx_reclaim_text,
    emit_virtio_tx_submit_text, run_build_unikernel, run_build_unikernel_v12_burndown,
    run_build_unikernel_with_tcp_arp_tx, BuildUnikernelArgs, PvhTcpArpTxBuildSpec,
    PvhV12BurndownBuildSpec, UnikernelDiagnosticMode, UnikernelMode, DEFAULT_BYTES_EQ_FN,
    DEFAULT_CKSUM_FN, DEFAULT_FNV1A_FN, DEFAULT_K1_FN, DEFAULT_K5_FN,
    DEFAULT_OS_RESP_FRAME_PARSE_FN, DEFAULT_RESP_CMD_ROUTER_FN, DEFAULT_RESP_INDEX_FN,
    DEFAULT_VIRTIO_CONSUME_FN, DEFAULT_VIRTIO_RECYCLE_FN, DEFAULT_VIRTIO_TX_RECLAIM_FN,
    DEFAULT_VIRTIO_TX_SUBMIT_FN, UNIKERNEL_C_OPT_FLAG, UNIKERNEL_RESP_MAX_ELF_BYTES,
    UNIKERNEL_VERIFIED_13SLOT_PAGE_BYTES,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn find_tool(env_var: &str, candidates: &[&str], fallback: &str) -> PathBuf {
    if let Ok(val) = std::env::var(env_var) {
        let p = PathBuf::from(val);
        if p.exists() {
            return p;
        }
    }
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
        "NOBLE_FREESTANDING_CLANG",
        &["/run/current-system/sw/bin/clang"],
        "clang",
    );
    let lld = find_tool(
        "NOBLE_LLD",
        &["/run/current-system/sw/bin/ld.lld"],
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

fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    let mut arr = [0u8; 8];
    arr.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(arr)
}

fn sum_pf_x_filesz(elf_bytes: &[u8]) -> u64 {
    let e_phoff = usize::try_from(read_u64_le(elf_bytes, 32)).expect("e_phoff");
    let e_phentsize = usize::from(u16::from_le_bytes([elf_bytes[54], elf_bytes[55]]));
    let e_phnum = usize::from(u16::from_le_bytes([elf_bytes[56], elf_bytes[57]]));
    let mut total = 0u64;
    for i in 0..e_phnum {
        let off = e_phoff + i * e_phentsize;
        let p_type = u32::from_le_bytes([
            elf_bytes[off],
            elf_bytes[off + 1],
            elf_bytes[off + 2],
            elf_bytes[off + 3],
        ]);
        let p_flags = u32::from_le_bytes([
            elf_bytes[off + 4],
            elf_bytes[off + 5],
            elf_bytes[off + 6],
            elf_bytes[off + 7],
        ]);
        let p_filesz = read_u64_le(elf_bytes, off + 32);
        if p_type == 1 && (p_flags & 1) != 0 {
            total = total.saturating_add(p_filesz);
        }
    }
    total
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
        ssa_source:
            "fn resp_index_lf(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 { ret 0 }"
                .to_string(),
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
        proof_cache_key: "test-v12-burndown".to_string(),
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
    let (vc_path, vc_b3) = write_pic_so(
        dir,
        "virtio_consume.so",
        DEFAULT_VIRTIO_CONSUME_FN,
        &vc_bytes,
    );
    let (vr_path, vr_b3) = write_pic_so(
        dir,
        "virtio_recycle.so",
        DEFAULT_VIRTIO_RECYCLE_FN,
        &vr_bytes,
    );
    let (tx_rec_path, tx_rec_b3) = write_pic_so(
        dir,
        "virtio_tx_reclaim.so",
        DEFAULT_VIRTIO_TX_RECLAIM_FN,
        &tx_rec_bytes,
    );
    let (tx_sub_path, tx_sub_b3) = write_pic_so(
        dir,
        "virtio_tx_submit.so",
        DEFAULT_VIRTIO_TX_SUBMIT_FN,
        &tx_sub_bytes,
    );

    let rcr_nssa = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../kernels/nssa2/resp_cmd_router.nssa"),
    )
    .expect("read resp_cmd_router.nssa");
    let rcr_compiled =
        compile_store_world_ssa_with_sw_store(&rcr_nssa, Some(DEFAULT_RESP_CMD_ROUTER_FN), None)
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
fn os_resp_frame_parse_nssa_eval_and_regalloc_compile() {
    let nssa_src = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../kernels/os/os_resp_frame_parse.nssa"),
    )
    .expect("read kernels/os/os_resp_frame_parse.nssa");

    // 1. Parse + definite assignment check + both canonical StoreWorld and regalloc compile
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(&nssa_src, &reg).expect("parse os_resp_frame_parse.nssa");
    let canonical = compile_store_world_ssa_with_sw_store(
        &nssa_src,
        Some(DEFAULT_OS_RESP_FRAME_PARSE_FN),
        None,
    )
    .expect("canonical StoreWorld compile must succeed");
    assert!(!canonical.linked_text_bytes.is_empty());

    let regalloc = compile_store_world_regalloc(&parsed).expect("regalloc compile must succeed");
    assert!(
        regalloc.text_bytes.len() <= 4096,
        "os_resp_frame_parse regalloc bytes {} must fit in a single 4 KiB W^X RX page",
        regalloc.text_bytes.len()
    );

    let run_op =
        |req_bytes: &[u8], io_init: &[(usize, u64)], op: u64, arg: u64| -> (i64, Vec<u8>) {
            const REQ_BASE: u64 = 0x10_0000;
            const IO_BASE: u64 = 0x20_0000;
            let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
            for (i, &b) in req_bytes.iter().enumerate() {
                mem.insert(REQ_BASE + (i as u64), b);
            }
            for &(off, val) in io_init {
                for (k, &b) in val.to_le_bytes().iter().enumerate() {
                    mem.insert(IO_BASE + ((off + k) as u64), b);
                }
            }
            let ret_u64 = eval_store_world_ssa(&parsed, [REQ_BASE, IO_BASE, op, arg], &mut mem)
                .expect("eval_store_world_ssa");
            let mut io_out = vec![0u8; 256];
            for (i, slot) in io_out.iter_mut().enumerate() {
                *slot = mem.get(&(IO_BASE + (i as u64))).copied().unwrap_or(0);
            }
            (ret_u64 as i64, io_out)
        };

    // 2. OP_PARSE_DEC_U64: valid, max_val, non-digit, overflow, empty
    let (rc, io) = run_op(b"49152", &[(0, 0), (8, 5)], 0, 49152);
    assert_eq!(rc, 0);
    assert_eq!(read_u64_le(&io, 16), 49152);

    let (rc, _) = run_op(b"49153", &[(0, 0), (8, 5)], 0, 49152);
    assert_eq!(rc, -1, "exceeding max_val must fail closed");

    let (rc, io) = run_op(b"18446744073709551615", &[(0, 0), (8, 20)], 0, 0);
    assert_eq!(rc, 0);
    assert_eq!(read_u64_le(&io, 16), u64::MAX);

    let (rc, _) = run_op(b"18446744073709551616", &[(0, 0), (8, 20)], 0, 0);
    assert_eq!(rc, -1, "u64::MAX + 1 must fail closed");

    let (rc, _) = run_op(b"12a4", &[(0, 0), (8, 4)], 0, 0);
    assert_eq!(rc, -1, "non-digit must fail closed");

    let (rc, _) = run_op(b"", &[(0, 0), (8, 0)], 0, 0);
    assert_eq!(rc, -1, "empty slice must fail closed");

    // 3. OP_CLASSIFY_CMD: all 10 RESP2 commands (case-insensitive) + unknown
    let cases: &[(&[u8], i64)] = &[
        (b"PING", 1),
        (b"ping", 1),
        (b"get", 2),
        (b"SeT", 3),
        (b"del", 4),
        (b"Info", 5),
        (b"shutdown", 6),
        (b"EcHo", 7),
        (b"mget", 8),
        (b"DbSiZe", 9),
        (b"quit", 10),
        (b"FLUSHALL", 0),
        (b"LONGUNKNOWNCMD", 0),
    ];
    for &(cmd, expected_tag) in cases {
        let (rc, _) = run_op(cmd, &[(0, 0), (8, cmd.len() as u64)], 1, 0);
        assert_eq!(
            rc,
            expected_tag,
            "cmd `{}` tag mismatch",
            String::from_utf8_lossy(cmd)
        );
    }

    // 4. OP_PARSE_INLINE_LINE: spaces/tabs tokenization + max_args overflow
    let line = b"  SET\tmykey   myval  ";
    let (rc, io) = run_op(line, &[(0, 0), (8, line.len() as u64)], 2, 12);
    assert_eq!(rc, 0);
    assert_eq!(read_u64_le(&io, 16), 3);
    let tok0_off = usize::try_from(read_u64_le(&io, 32)).unwrap();
    let tok0_len = usize::try_from(read_u64_le(&io, 40)).unwrap();
    let tok1_off = usize::try_from(read_u64_le(&io, 48)).unwrap();
    let tok1_len = usize::try_from(read_u64_le(&io, 56)).unwrap();
    let tok2_off = usize::try_from(read_u64_le(&io, 64)).unwrap();
    let tok2_len = usize::try_from(read_u64_le(&io, 72)).unwrap();
    assert_eq!(&line[tok0_off..tok0_off + tok0_len], b"SET");
    assert_eq!(&line[tok1_off..tok1_off + tok1_len], b"mykey");
    assert_eq!(&line[tok2_off..tok2_off + tok2_len], b"myval");

    let (rc, _) = run_op(b"a b c d", &[(0, 0), (8, 7)], 2, 3);
    assert_eq!(rc, -1, "exceeding max_args must fail closed");
}

#[test]
fn pvh_v12_burndown_shrinks_equal_o2_unverified_text_and_eliminates_c_fallbacks() {
    let (clang, lld) = find_clang_and_lld();
    let dir = std::env::temp_dir().join(format!("noble_pvh_v12_burndown_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir temp dir");

    // 1. Baseline 9-kernel PVH unikernel (equal -O2)
    let elf9_path = dir.join("unikernel_9k.elf");
    let args9 = build_base_9kernel_args(
        &dir,
        elf9_path.clone(),
        UnikernelDiagnosticMode::Normal,
        clang.clone(),
        lld.clone(),
    );
    let rec9 = run_build_unikernel(&args9).expect("build 9-kernel baseline");
    let elf9_bytes = std::fs::read(&elf9_path).expect("read 9k elf");
    let pf_x_9 = sum_pf_x_filesz(&elf9_bytes);
    let unverified_pf_x_9 = pf_x_9.saturating_sub(rec9.verified_total_text_bytes as u64);

    // 2. 10-kernel (+pvh_tcp_arp_tx, equal -O2)
    let elf10_path = dir.join("unikernel_10k.elf");
    let mut args10 = args9.clone();
    args10.output_path = elf10_path.clone();
    let rec10 =
        run_build_unikernel_with_tcp_arp_tx(&args10, &PvhTcpArpTxBuildSpec::embedded_default())
            .expect("build 10-kernel PVH unikernel");
    let elf10_bytes = std::fs::read(&elf10_path).expect("read 10k elf");
    let pf_x_10 = sum_pf_x_filesz(&elf10_bytes);
    let unverified_pf_x_10 = pf_x_10.saturating_sub(rec10.base.verified_total_text_bytes as u64);

    // 3. 13-kernel v1.2.0 burn-down (+pvh_tcp_arp_tx +resp_reply_format +pvh_kv_slab +os_resp_frame_parse)
    let elf13_path = dir.join("unikernel_13k.elf");
    let mut args13 = args9.clone();
    args13.output_path = elf13_path.clone();
    let rec13 =
        run_build_unikernel_v12_burndown(&args13, &PvhV12BurndownBuildSpec::embedded_default())
            .expect("build 13-kernel v1.2.0 burn-down PVH unikernel");
    let elf13_bytes = std::fs::read(&elf13_path).expect("read 13k elf");
    let pf_x_13 = sum_pf_x_filesz(&elf13_bytes);
    let unverified_pf_x_13 = pf_x_13.saturating_sub(rec13.base.verified_total_text_bytes as u64);

    assert_eq!(rec13.base.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
    assert_eq!(rec13.base.c_opt_flag, "-O2");
    assert_eq!(rec13.base.verified_kernels_count, 13);
    assert_eq!(
        rec13.base.verified_section_bytes,
        UNIKERNEL_VERIFIED_13SLOT_PAGE_BYTES as u64
    );
    assert_eq!(rec13.base.elf_audit.wx_segments_count, 0);
    assert!(rec13.base.elf_audit.pt_note_found);
    assert!(rec13.base.elf_audit.elf_size_bytes < UNIKERNEL_RESP_MAX_ELF_BYTES);
    assert!(rec13.tcp_arp_tx_c_fallback_compiled_out);
    assert!(rec13.reply_format_c_fallback_compiled_out);
    assert!(rec13.kv_slab_c_fallback_compiled_out);
    assert!(rec13.resp_frame_parse_c_fallback_compiled_out);
    assert!(rec13.os_resp_frame_parse_text_len > 0 && rec13.os_resp_frame_parse_text_len <= 4096);
    assert_eq!(
        rec13.base.verified_total_text_bytes,
        rec9.verified_total_text_bytes
            + rec13.pvh_tcp_arp_tx_text_len
            + rec13.resp_reply_format_text_len
            + rec13.pvh_kv_slab_text_len
            + rec13.os_resp_frame_parse_text_len
    );

    println!(
        "PVH v1.2.0 equal-O2 burn-down:\n  \
         c_text_section_bytes: 9k={} B -> 10k={} B -> 13k={} B (delta vs 9k=-{} B, vs 10k=-{} B)\n  \
         verified_total_text_bytes: 9k={} B -> 10k={} B -> 13k={} B (+{} B newly verified)\n  \
         PF_X unverified_text_bytes: 9k={} B -> 10k={} B -> 13k={} B\n  \
         os_resp_frame_parse={} B (vaddr={}, blake3={})",
        rec9.c_text_section_bytes,
        rec10.base.c_text_section_bytes,
        rec13.base.c_text_section_bytes,
        rec9.c_text_section_bytes.saturating_sub(rec13.base.c_text_section_bytes),
        rec10.base.c_text_section_bytes.saturating_sub(rec13.base.c_text_section_bytes),
        rec9.verified_total_text_bytes,
        rec10.base.verified_total_text_bytes,
        rec13.base.verified_total_text_bytes,
        rec13.base.verified_total_text_bytes.saturating_sub(rec9.verified_total_text_bytes),
        unverified_pf_x_9,
        unverified_pf_x_10,
        unverified_pf_x_13,
        rec13.os_resp_frame_parse_text_len,
        rec13.os_resp_frame_parse_vaddr,
        rec13.os_resp_frame_parse_text_blake3,
    );

    // Monotonic equal-O2 drop in BOTH raw C `.text` AND authoritative PF_X unverified_text_bytes!
    assert!(
        rec13.base.c_text_section_bytes < rec10.base.c_text_section_bytes,
        "13-kernel c_text_section_bytes ({}) MUST be strictly less than 10-kernel ({})",
        rec13.base.c_text_section_bytes,
        rec10.base.c_text_section_bytes
    );
    assert!(
        rec13.base.c_text_section_bytes < rec9.c_text_section_bytes,
        "13-kernel c_text_section_bytes ({}) MUST be strictly less than 9-kernel ({})",
        rec13.base.c_text_section_bytes,
        rec9.c_text_section_bytes
    );
    assert!(
        unverified_pf_x_13 < unverified_pf_x_9,
        "authoritative PF_X unverified_text_bytes MUST drop monotonically: 13k={} B vs 9k={} B",
        unverified_pf_x_13,
        unverified_pf_x_9
    );

    // 4. Negative control: wrong BLAKE3 on explicit os_resp_frame_parse .so fails closed
    let fp_nssa = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../kernels/os/os_resp_frame_parse.nssa"),
    )
    .expect("read os_resp_frame_parse.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let fp_parsed = parse_store_world_ssa(&fp_nssa, &reg).expect("parse");
    let fp_regalloc = compile_store_world_regalloc(&fp_parsed).expect("regalloc");
    let (fp_so_path, _) = write_pic_so(
        &dir,
        "os_resp_frame_parse.so",
        DEFAULT_OS_RESP_FRAME_PARSE_FN,
        &fp_regalloc.text_bytes,
    );
    let mut bad_spec = PvhV12BurndownBuildSpec::embedded_default();
    bad_spec.os_resp_frame_parse_pcc_path = Some(fp_so_path);
    bad_spec.os_resp_frame_parse_expected_blake3 = Some("00".repeat(32));
    let mut args13_bad = args13.clone();
    args13_bad.output_path = dir.join("unikernel_13k_bad.elf");
    let err = run_build_unikernel_v12_burndown(&args13_bad, &bad_spec)
        .expect_err("wrong os_resp_frame_parse BLAKE3 MUST fail closed");
    assert_eq!(err.code, "E_UNIKERNEL_TEXT_HASH_MISMATCH");

    // 5. TamperRespFrameParse mutates Page 5 RX bytes cleanly
    let mut args13_tamper = args13.clone();
    args13_tamper.output_path = dir.join("unikernel_13k_tamper.elf");
    args13_tamper.diagnostic_mode = UnikernelDiagnosticMode::TamperRespFrameParse;
    let rec13_tamper = run_build_unikernel_v12_burndown(
        &args13_tamper,
        &PvhV12BurndownBuildSpec::embedded_default(),
    )
    .expect("TamperRespFrameParse diagnostic build must succeed");
    assert_eq!(rec13_tamper.base.diagnostic_mode, "tamper-resp-frame-parse");
    let tamper_bytes = std::fs::read(&args13_tamper.output_path).expect("read tamper elf");
    assert_ne!(elf13_bytes, tamper_bytes);

    // 6. StubRespFrameParse ablation + llvm-nm proof of ZERO retained C fallback symbols
    let mut args13_stub = args13.clone();
    args13_stub.output_path = dir.join("unikernel_13k_stub.elf");
    args13_stub.diagnostic_mode = UnikernelDiagnosticMode::StubRespFrameParse;
    let rec13_stub = run_build_unikernel_v12_burndown(
        &args13_stub,
        &PvhV12BurndownBuildSpec::embedded_default(),
    )
    .expect("StubRespFrameParse diagnostic build must succeed");
    assert_eq!(rec13_stub.base.diagnostic_mode, "stub-resp-frame-parse");
    assert!(rec13_stub.resp_frame_parse_c_fallback_compiled_out);

    let nm_bin = find_tool(
        "NOBLE_LLVM_NM",
        &[
            "/run/current-system/sw/bin/llvm-nm",
            "/run/current-system/sw/bin/nm",
        ],
        "llvm-nm",
    );
    for (label, elf_path) in [
        ("13k-normal", &elf13_path),
        ("13k-stub", &args13_stub.output_path),
    ] {
        let out = Command::new(&nm_bin)
            .arg(elf_path)
            .output()
            .expect("run llvm-nm");
        assert!(out.status.success(), "llvm-nm failed on {label}");
        let syms = String::from_utf8_lossy(&out.stdout);
        assert!(syms.contains("noble_os_resp_frame_parse_verified_rx"));
        assert!(syms.contains("noble_resp_reply_fmt_verified_rx"));
        assert!(syms.contains("noble_pvh_kv_slab_verified_rx"));
        assert!(syms.contains("noble_resp_register_frame_parser"));
        for forbidden_c_fallback in [
            " resp_parse_dec_u64\n",
            " resp_cmd_eq\n",
            " resp_ascii_upper\n",
            " resp_u64_digits\n",
            " resp_fmt_u64\n",
            " kv_rehash_purge_tombstones\n",
            " kv_find_slot\n",
            " csum_add_bytes\n",
            " csum_finish\n",
        ] {
            assert!(
                !syms.contains(forbidden_c_fallback),
                "forbidden C fallback symbol `{}` remained in {label}",
                forbidden_c_fallback.trim()
            );
        }
        if label == "13k-stub" {
            assert!(syms.contains("stub_os_resp_frame_parse_fail"));
        }
    }

    let _ = std::fs::remove_dir_all(&dir);
}
