#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_workflow_tools::common::{
    blake3_hex, build_elf64_shared_object, extract_lean_chunks_from_source, strip_lean_comments,
    ElfKernelInput, LmsH5Signer,
};
use noble_workflow_tools::ebpf::{
    build_ebpf_elf64, compile_xdp_to_ebpf, decode_ebpf_program, encode_ebpf_program, eval_xdp_prog,
    exec_ebpf_bytes, parse_nssa_xdp_source, XdpVerdict, EM_BPF, ET_REL,
};
use noble_workflow_tools::extract_bytes::{
    evaluate_smp_crypto_verdict, extract_smp_crypto_header, extract_smp_spsc_header,
};
use noble_workflow_tools::hints::{
    check_declarative_nssa_no_lemmas, check_int_cut_cert, synthesize_int_cut_cert, IntCutCert,
    LinExpr, E_LEMMA_SYNTAX_FORBIDDEN,
};
use noble_workflow_tools::levenshtein::{
    generate_levenshtein_report, render_levenshtein_balls_html,
};
use noble_workflow_tools::proof_oracle::{
    index_combinators_from_source, parse_lean_diagnostics, run_distill, scan_lean_source,
    scan_verus_source,
};
use noble_workflow_tools::rsi_factory::{
    evaluate_rsi_verdict, materialize_profile, run_stage2_verify_and_subsume,
};
use noble_workflow_tools::rtl::{
    byte_class_count_spec, fnv1a_spec, lower_nssa_to_rtl, parse_nssa_stream_kernel,
    simulate_fnv1a_rtl, simulate_k1_rtl, validate_synthesizable_sv,
    CANONICAL_BYTE_CLASS_SCANNER_NSSA, CANONICAL_FNV1A_HASH_U8_NSSA, K1_MASK64,
};
use noble_workflow_tools::sandbox::{
    sign_impl_cert_arx, LoopbackBindAddr, SandboxOsMode, WanMeshConfig, WanMeshDaemon,
    E_WAN_LOOPBACK_ONLY,
};
use noble_workflow_tools::ship::{
    sign_ship_impl_cert, verify_signed_ship_impl_cert, E_SHIP_BAD_SIGNATURE,
    E_SHIP_CLASSICAL_SIG_FORBIDDEN, E_SHIP_UNTRUSTED_PUBKEY,
};
use noble_workflow_tools::specialize::{
    compute_policy_blake3, eval_policy_oracle, policy_v1, policy_v2, specialize_policy_to_nssa,
    ACTION_ALLOW, ACTION_DROP, ACTION_RATE_LIMIT,
};
use serde_json::{json, Value};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-workflow-tools-test-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

#[test]
fn sandbox_enforces_wan_loopback_only_fail_closed() {
    for bad_host in ["0.0.0.0", "::", "192.168.1.10", "10.0.0.1", "localhost", ""] {
        let err = LoopbackBindAddr::parse(bad_host, 4242).expect_err("must reject non-loopback");
        assert!(
            err.contains(E_WAN_LOOPBACK_ONLY),
            "expected {E_WAN_LOOPBACK_ONLY} for '{bad_host}', got: {err}"
        );
        let cfg_err = WanMeshConfig::new(1, bad_host, 0).expect_err("WanMeshConfig must reject");
        assert!(cfg_err.contains(E_WAN_LOOPBACK_ONLY));
    }

    let cfg = WanMeshConfig::new(1, "127.0.0.1", 0).expect("loopback config valid");
    let daemon = WanMeshDaemon::bind(cfg).expect("bind loopback UDP socket");
    assert_eq!(daemon.local_addr().ip().to_string(), "127.0.0.1");
    assert!(daemon.local_addr().port() > 0);

    let sig1 = sign_impl_cert_arx([1, 2, 3, 4], [5, 6, 7, 8], 10, 0x1f);
    let sig2 = sign_impl_cert_arx([1, 2, 3, 4], [5, 6, 7, 8], 10, 0x1f);
    assert_eq!(sig1, sig2);
    assert_ne!(sig1, [0; 4]);

    assert_eq!(SandboxOsMode::parse("nos7").expect("nos7"), SandboxOsMode::Nos7);
    assert!(SandboxOsMode::parse("invalid_mode").is_err());
}

#[test]
fn extract_bytes_matches_real_lean_proofs_and_rejects_malformed_input() {
    let root = repo_root();
    let tmp = fresh_tmp_dir("extract");

    let crypto_hdr = tmp.join("smp_crypto_pipeline_bytes.h");
    let receipt = extract_smp_crypto_header(&root, &crypto_hdr).expect("extract smp-crypto");
    assert_eq!(receipt.kernel_count, 6);
    assert_eq!(receipt.total_proved_code_bytes, 8673);
    let hdr_text = fs::read_to_string(&crypto_hdr).expect("read header");
    assert!(hdr_text.contains("#define SMP_SPSC_CODE_LEN"));
    assert!(hdr_text.contains("#define KECCAK_F1600_CODE_LEN"));

    let spsc_hdr = tmp.join("smp_spsc_bytes.h");
    let spsc_rec = extract_smp_spsc_header(
        &root.join("verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean"),
        &spsc_hdr,
    )
    .expect("extract smp-spsc");
    assert_eq!(spsc_rec.byte_len, 1002);

    // Commented-out spoof must be ignored; malformed 3-digit hex must fail closed.
    let commented = r#"
/- def foo : List (List UInt8) := [[0xde, 0xad]] -/
-- def foo : List (List UInt8) := [[0xbe, 0xef]]
def foo : List (List UInt8) := [[0x90, 0xc3]]
"#;
    let extracted = extract_lean_chunks_from_source(commented, "foo", "<test>", false)
        .expect("extract real def");
    assert_eq!(extracted, vec![0x90, 0xc3]);

    let bad_hex = "def foo : List (List UInt8) := [[0x100]]";
    assert!(extract_lean_chunks_from_source(bad_hex, "foo", "<test>", false).is_err());
    assert!(strip_lean_comments("/- unterminated").is_err());

    // SMP crypto verdict evaluator: PASS and fail-closed DENIED.
    fs::write(
        tmp.join("extract-receipt.json"),
        serde_json::to_string(&receipt).expect("json"),
    )
    .expect("write");
    fs::write(
        tmp.join("bench-receipt.json"),
        json!({
            "status": "PASS",
            "packets_per_phase": 120000,
            "total_mismatches": 0,
            "total_callee_saved_clobbers": 0,
            "mfence_instructions": 0,
            "wx_clean": true,
            "prot_none_guards": true,
            "four_core_sharded": { "packets_per_sec": 400000.0, "speedup_vs_1core": 3.5 },
            "one_core_baseline": { "packets_per_sec": 114000.0 },
            "six_core_async_tso_pipeline": { "packets_per_sec": 500000.0 },
            "tamper_zero_wipe_rate_pct": 100.0,
        })
        .to_string(),
    )
    .expect("write");
    fs::write(
        tmp.join("tamper-receipt.json"),
        json!({
            "status": "PASS",
            "exhaustive_1bit_tag_flips_zero_wiped": 128,
            "bad_header_controls_zero_wiped": 5,
            "mismatches": 0,
            "callee_saved_clobbers": 0,
        })
        .to_string(),
    )
    .expect("write");
    let (v_ok, ok) = evaluate_smp_crypto_verdict(&tmp).expect("eval pass");
    assert!(ok);
    assert_eq!(v_ok["verdict"], "all_passed");

    // Flip mismatches to 1 -> must fail closed to "denied".
    fs::write(
        tmp.join("tamper-receipt.json"),
        json!({
            "status": "PASS",
            "exhaustive_1bit_tag_flips_zero_wiped": 128,
            "bad_header_controls_zero_wiped": 5,
            "mismatches": 1,
            "callee_saved_clobbers": 0,
        })
        .to_string(),
    )
    .expect("write");
    let (v_bad, ok2) = evaluate_smp_crypto_verdict(&tmp).expect("eval fail");
    assert!(!ok2);
    assert_eq!(v_bad["verdict"], "denied");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn levenshtein_report_and_balls_parity_and_fail_closed() {
    let root = repo_root();
    let tmp = fresh_tmp_dir("levenshtein");

    let ssa_scalar = "a".repeat(64);
    let ssa_myers = "b".repeat(64);
    for (name, backend, fn_name, ssa) in [
        ("scalar_ra", "regalloc", "noble_levenshtein_scalar", &ssa_scalar),
        ("scalar_so", "superopt", "noble_levenshtein_scalar", &ssa_scalar),
        ("myers_ra", "regalloc", "noble_levenshtein", &ssa_myers),
        ("myers_so", "superopt", "noble_levenshtein", &ssa_myers),
    ] {
        let so_bytes = format!("ELF-{name}").into_bytes();
        let bin_bytes = vec![0x90u8; 32];
        fs::write(tmp.join(format!("{name}.so")), &so_bytes).expect("write .so");
        fs::write(tmp.join(format!("{name}.bin")), &bin_bytes).expect("write .bin");
        let meta = json!({
            "schema": format!("noble-lower-compile-store-world-{backend}/v1"),
            "status": "ok",
            "fn_name": fn_name,
            "elf_blake3": blake3_hex(&so_bytes),
            "raw_text_blake3": blake3_hex(&bin_bytes),
            "text_bytes": bin_bytes.len(),
            "static_stack_bound_bytes": 64,
            "ssa_blake3": ssa,
        });
        fs::write(tmp.join(format!("{name}.json")), meta.to_string()).expect("write .json");
    }
    fs::write(tmp.join("bench"), b"fake-bench-bin").expect("write bench");

    let names = ["scalar_ra", "scalar_so", "myers_ra", "myers_so", "paste_scalar"];
    let mut csv = String::from("guarded,6000,5,2\n");
    for shape in [
        "6x7", "16x20", "32x32", "63x64", "64x64", "65x80", "128x128", "256x256", "16x32768", "0x0",
    ] {
        let (ms, ns) = shape.split_once('x').expect("shape");
        let m: usize = ms.parse().expect("m");
        let n: usize = ns.parse().expect("n");
        let pairs = if m > 0 { 1 } else { 2016 };
        let reps = if m > 0 { 1 + (250_000 / (m * n)) } else { 1 };
        for sample in 1..=31usize {
            for i in 0..names.len() {
                let arm = names[(i + sample) % names.len()];
                let elapsed = 10_000 + (i as u64 + 1) * 500;
                csv.push_str(&format!("{m},{n},{pairs},{arm},{sample},{reps},{elapsed}\n"));
            }
        }
    }
    fs::write(tmp.join("samples.csv"), &csv).expect("write samples.csv");

    let report = generate_levenshtein_report(&tmp, &root).expect("generate report");
    assert_eq!(report["schema"], "noble-levenshtein-measurement/v1");
    assert!(tmp.join("report.json").exists());

    let html = render_levenshtein_balls_html(&report).expect("render balls.html");
    assert!(html.contains("<!doctype html>"));
    assert!(html.contains("Noble &middot; Byte Levenshtein"));
    assert!(html.contains("64_words"));

    // Fail closed on bad schema.
    let mut bad_report = report.clone();
    bad_report["schema"] = json!("wrong-schema/v0");
    assert!(render_levenshtein_balls_html(&bad_report).is_err());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn rtl_verilog_lowering_and_simulation_parity() {
    let ir_k1 = parse_nssa_stream_kernel(CANONICAL_BYTE_CLASS_SCANNER_NSSA).expect("parse k1");
    let bundle_k1 = lower_nssa_to_rtl(&ir_k1).expect("lower k1");
    validate_synthesizable_sv(&bundle_k1.sv_source).expect("valid k1 sv");
    assert_eq!(bundle_k1.module_name, "noble_k1_axi_stream");
    assert_eq!(bundle_k1.impl_cert["verification_tier"], "T1_RTL_HARDWARE");

    // Alpha-renaming invariance check on ssa_blake3.
    let renamed = CANONICAL_BYTE_CLASS_SCANNER_NSSA
        .replace("%input", "%buf_in")
        .replace("%acc0", "%state_a")
        .replace("%acc", "%total");
    let ir_renamed = parse_nssa_stream_kernel(&renamed).expect("parse renamed");
    assert_eq!(ir_k1.ssa_blake3, ir_renamed.ssa_blake3);

    let sample = b"*3\r\n$3\r\nSET\r\n+OK\r\n-ERR\r\n:42\r\n";
    assert_eq!(
        simulate_k1_rtl(sample, K1_MASK64),
        Some(byte_class_count_spec(sample))
    );

    let ir_fnv = parse_nssa_stream_kernel(CANONICAL_FNV1A_HASH_U8_NSSA).expect("parse fnv1a");
    let bundle_fnv = lower_nssa_to_rtl(&ir_fnv).expect("lower fnv1a");
    validate_synthesizable_sv(&bundle_fnv.sv_source).expect("valid fnv1a sv");
    assert_eq!(simulate_fnv1a_rtl(sample), Some(fnv1a_spec(sample)));

    // Fail-closed negative controls.
    assert!(parse_nssa_stream_kernel("fn broken() {}").is_err());
    assert!(validate_synthesizable_sv("module bad; initial $display(\"x\"); endmodule").is_err());
}

#[test]
fn ebpf_xdp_lowering_vm_parity_and_fail_closed_guards() {
    let root = repo_root();
    let udp_src = fs::read_to_string(root.join("tools/noble-ebpf/kernels/xdp_ipv4_udp_filter.nssa"))
        .expect("read xdp udp");
    let xdp = parse_nssa_xdp_source(&udp_src).expect("parse xdp udp");
    let insns = compile_xdp_to_ebpf(&xdp.prog).expect("compile ebpf");
    let bytecode = encode_ebpf_program(&insns);
    let decoded = decode_ebpf_program(&bytecode).expect("decode ebpf");
    assert_eq!(insns, decoded);

    let elf = build_ebpf_elf64(&xdp.func_name, &bytecode);
    assert_eq!(&elf[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([elf[16], elf[17]]), ET_REL);
    assert_eq!(u16::from_le_bytes([elf[18], elf[19]]), EM_BPF);

    // Craft 42-byte Ethernet + IPv4 + UDP dst_port=6379 packet -> must DROP (1).
    let mut pkt_drop = vec![0u8; 42];
    pkt_drop[12] = 0x08;
    pkt_drop[13] = 0x00; // IPv4
    pkt_drop[14] = 0x45; // v4, IHL=5
    pkt_drop[23] = 17; // UDP
    pkt_drop[36] = (6379u16 >> 8) as u8;
    pkt_drop[37] = (6379u16 & 0xff) as u8;
    assert_eq!(eval_xdp_prog(&xdp.prog, &pkt_drop), XdpVerdict::Drop);
    assert_eq!(exec_ebpf_bytes(&bytecode, &pkt_drop, 256).expect("vm"), XdpVerdict::Drop.code());

    // Change dst_port to 443 -> must PASS (2).
    let mut pkt_pass = pkt_drop.clone();
    pkt_pass[36] = (443u16 >> 8) as u8;
    pkt_pass[37] = (443u16 & 0xff) as u8;
    assert_eq!(eval_xdp_prog(&xdp.prog, &pkt_pass), XdpVerdict::Pass);
    assert_eq!(exec_ebpf_bytes(&bytecode, &pkt_pass, 256).expect("vm"), XdpVerdict::Pass.code());

    // Also verify second real kernel `xdp_resp_syn_guard.nssa`.
    let syn_src = fs::read_to_string(root.join("tools/noble-ebpf/kernels/xdp_resp_syn_guard.nssa"))
        .expect("read syn guard");
    let syn = parse_nssa_xdp_source(&syn_src).expect("parse syn guard");
    let syn_bytes = encode_ebpf_program(&compile_xdp_to_ebpf(&syn.prog).expect("compile syn"));
    assert_eq!(
        exec_ebpf_bytes(&syn_bytes, &pkt_pass, 256).expect("short pkt"),
        XdpVerdict::Pass.code()
    );

    // Fail-closed negative controls: unguarded load, bad shift, unreachable after ret.
    let unguarded = r#"
fn bad(pkt: xdp_md) -> xdp_verdict {
  %x = pkt.load_be.u16 12
  ret xdp_pass
}
"#;
    assert!(parse_nssa_xdp_source(unguarded)
        .expect_err("must reject unguarded")
        .contains("E_EBPF_UNGUARDED_LOAD"));

    let bad_shift = r#"
fn bad(pkt: xdp_md) -> xdp_verdict {
  pkt.guard_len 16, on_short xdp_drop
  %b = pkt.load_be.u8 14
  %s = u64.rsh %b, 64
  ret xdp_pass
}
"#;
    assert!(parse_nssa_xdp_source(bad_shift)
        .expect_err("must reject shift 64")
        .contains("E_EBPF_INVALID_SHIFT_OR_MASK"));

    let unreachable = r#"
fn bad(pkt: xdp_md) -> xdp_verdict {
  ret xdp_drop
  ret xdp_pass
}
"#;
    assert!(parse_nssa_xdp_source(unreachable)
        .expect_err("must reject dead code")
        .contains("E_EBPF_UNREACHABLE_AFTER_RET"));
}

#[test]
fn hints_check_int_cut_cert_rejects_overflow_counterexamples() {
    // Saturating arithmetic previously turned target - 2*MAX into 0 and accepted this.
    let hyps = vec![LinExpr {
        coeffs: vec![i64::MAX],
        constant: 0,
    }];
    let target = LinExpr {
        coeffs: vec![i64::MAX],
        constant: 0,
    };
    assert!(!check_int_cut_cert(
        &hyps,
        &target,
        &IntCutCert::Farkas { weights: vec![2] }
    ));

    // Weights that do not fit i64 must be rejected, not clamped to i64::MAX.
    let zero_hyps = vec![LinExpr {
        coeffs: vec![1],
        constant: 0,
    }];
    assert!(!check_int_cut_cert(
        &zero_hyps,
        &LinExpr {
            coeffs: vec![0],
            constant: -1,
        },
        &IntCutCert::FarkasFalse {
            weights: vec![u64::MAX]
        }
    ));

    // checked DivCut must reject i64::MIN constant negation rather than panic.
    let min_hyps = vec![LinExpr {
        coeffs: vec![2],
        constant: i64::MIN,
    }];
    let false_target = LinExpr {
        coeffs: vec![0],
        constant: -1,
    };
    assert!(!check_int_cut_cert(
        &min_hyps,
        &false_target,
        &IntCutCert::DivCut {
            weights: vec![1],
            k: 1,
            next: Box::new(IntCutCert::Farkas { weights: vec![0, 0] }),
        }
    ));

    // CaseSplit k = i64::MAX must reject k + 1 overflow rather than saturate.
    assert!(!check_int_cut_cert(
        &[LinExpr {
            coeffs: vec![0],
            constant: -1,
        }],
        &false_target,
        &IntCutCert::CaseSplit {
            expr: LinExpr {
                coeffs: vec![1],
                constant: 0,
            },
            k: i64::MAX,
            le_branch: Box::new(IntCutCert::Farkas { weights: vec![0] }),
            ge_branch: Box::new(IntCutCert::Farkas { weights: vec![0] }),
        }
    ));

    // A valid non-overflowing certificate still passes.
    let small_h = vec![LinExpr {
        coeffs: vec![2],
        constant: -1,
    }];
    let small_t = LinExpr {
        coeffs: vec![4],
        constant: -2,
    };
    assert!(check_int_cut_cert(
        &small_h,
        &small_t,
        &IntCutCert::Farkas { weights: vec![2] }
    ));
}

#[test]
fn specialize_hints_and_ship_pq_lms_fail_closed() {
    // 1. Specialize
    let p1 = policy_v1();
    let p2 = policy_v2();
    assert_ne!(
        compute_policy_blake3(&p1).expect("b3 v1"),
        compute_policy_blake3(&p2).expect("b3 v2")
    );
    let spec1 = specialize_policy_to_nssa(&p1, "spec_firewall_exec").expect("specialize v1");
    assert!(spec1.nssa_source.contains("fn spec_firewall_exec"));
    assert!(spec1.wildcard_checks_eliminated > 0);
    assert_eq!(eval_policy_oracle(&p1, 6, 443, 0x0102_0304), (ACTION_ALLOW, 1));
    assert_eq!(eval_policy_oracle(&p1, 6, 80, 0x0102_0304), (ACTION_RATE_LIMIT, 3));
    assert_eq!(eval_policy_oracle(&p2, 6, 443, 0xcb00_7105), (ACTION_DROP, 1));

    // 2. Hints (Red-Line + Micromega cuts)
    assert!(check_declarative_nssa_no_lemmas("fn f(x: i64) -> i64 { ret x }").is_ok());
    let bad_lemma = check_declarative_nssa_no_lemmas("fn f(x: i64) { lemma { x == x } }")
        .expect_err("must reject lemma");
    assert!(bad_lemma.contains(E_LEMMA_SYNTAX_FORBIDDEN));

    // Parity contradiction: 2*x - 1 <= 0 AND -2*x + 1 <= 0 => 2*x = 1 (impossible in Z)
    let hyps = vec![
        LinExpr { coeffs: vec![2], constant: -1 },
        LinExpr { coeffs: vec![-2], constant: 1 },
    ];
    let target = LinExpr { coeffs: vec![0], constant: 1 }; // False (1 <= 0)
    let cert = synthesize_int_cut_cert(&hyps, &target, 2).expect("synthesize parityCut");
    assert!(matches!(cert, IntCutCert::ParityCut { .. }));
    assert!(check_int_cut_cert(&hyps, &target, &cert));
    assert!(!check_int_cut_cert(&hyps, &target, &IntCutCert::Farkas { weights: vec![0, 0] }));

    // 3. Ship PQ LMS_SHAKE_M32_H5
    let mut signer = LmsH5Signer::deterministic_factory_signer();
    let trusted_pk = signer.public_key_hex();
    let signed = sign_ship_impl_cert(
        &mut signer,
        0,
        json!({ "abi_id": "a".repeat(64), "tier": "T1_NATIVE_BYTES" }),
    )
    .expect("sign impl_cert");
    verify_signed_ship_impl_cert(&signed, &[trusted_pk.as_str()]).expect("verify real PQ LMS sig");

    // R2-P1-20: Reject empty trusted pubkeys list fail-closed.
    assert!(verify_signed_ship_impl_cert(&signed, &[])
        .expect_err("must reject empty trusted_pubkeys")
        .contains(E_SHIP_UNTRUSTED_PUBKEY));

    // R2-P1-20: Reject a validly self-signed cert from an untrusted attacker keypair!
    let mut attacker = LmsH5Signer::from_seed([0x99; 16], [0x77; 32]);
    let self_signed_untrusted = sign_ship_impl_cert(
        &mut attacker,
        0,
        json!({ "abi_id": "a".repeat(64), "tier": "T1_NATIVE_BYTES" }),
    )
    .expect("attacker self-signs cert");
    assert!(
        verify_signed_ship_impl_cert(&self_signed_untrusted, &[trusted_pk.as_str()])
            .expect_err("must reject validly self-signed cert with untrusted pubkey")
            .contains(E_SHIP_UNTRUSTED_PUBKEY)
    );

    // Reject leaf reuse fail-closed.
    assert!(signer.sign(0, b"reuse").is_err());

    // Reject classical algorithm fail-closed.
    let mut classical = signed.clone();
    classical.signature_algorithm = "ed25519".to_string();
    assert!(verify_signed_ship_impl_cert(&classical, &[trusted_pk.as_str()])
        .expect_err("must reject ed25519")
        .contains(E_SHIP_CLASSICAL_SIG_FORBIDDEN));

    // Reject tampered payload fail-closed.
    let mut tampered = signed.clone();
    tampered.payload = json!({ "abi_id": "b".repeat(64), "tier": "T1_NATIVE_BYTES" });
    assert!(verify_signed_ship_impl_cert(&tampered, &[trusted_pk.as_str()])
        .expect_err("must reject tampered")
        .contains(E_SHIP_BAD_SIGNATURE));

    // R2-P2-19: Yosys equiv pair rejects module/path injection before spawning yosys.
    let inj_err = noble_workflow_tools::rtl_lap::run_yosys_equiv_pair(
        "yosys-never-spawned",
        std::path::Path::new("/tmp"),
        "inj",
        std::path::Path::new("/tmp/gold.v"),
        "gold; !id",
        std::path::Path::new("/tmp/gate.v"),
        "gate_ok",
        "combinational",
        None,
    )
    .expect_err("must reject injected gold_module");
    assert!(inj_err.contains("E_YOSYS_INVALID_IDENT"), "got: {inj_err}");

    assert!(noble_workflow_tools::common::validate_yosys_ident("chacha20_qr_step", "m").is_ok());
    assert!(noble_workflow_tools::common::validate_yosys_ident("bad; !sh", "m").is_err());
    assert!(noble_workflow_tools::common::validate_yosys_path(std::path::Path::new("/tmp/ok_1.v"), "p").is_ok());
    assert!(noble_workflow_tools::common::validate_yosys_path(std::path::Path::new("/tmp/bad;id.v"), "p").is_err());
    assert!(noble_workflow_tools::common::validate_yosys_path(std::path::Path::new("/tmp/bad$(id).v"), "p").is_err());
    assert!(noble_workflow_tools::common::validate_yosys_path(std::path::Path::new("/tmp/bad`id`.v"), "p").is_err());
    assert!(noble_workflow_tools::common::validate_yosys_path(std::path::Path::new("/tmp/bad\nid.v"), "p").is_err());
}

#[test]
fn proof_oracle_and_rsi_factory_json_and_subsumption_controls() {
    let root = repo_root();

    // Proof oracle scanners.
    let clean_lean = scan_lean_source(
        "verification/gpu-lower/proofs/Clean.lean",
        "-- sorry in comment is ok\ntheorem ok : 1 = 1 := rfl\n",
    );
    assert_eq!(clean_lean.forbidden_tokens, 0);
    assert_eq!(clean_lean.theorem_count, 1);

    let bad_lean = scan_lean_source(
        "verification/gpu-lower/proofs/Bad.lean",
        "theorem bad : 1 = 2 := by sorry\n",
    );
    assert_eq!(bad_lean.forbidden_tokens, 1);

    let bad_verus = scan_verus_source(
        "crates/noble-pcc-core/src/demo.rs",
        "verus! {\npub fn f(x: u64) -> u64 {\n  x\n}\n} // verus!\n",
    );
    assert_eq!(bad_verus.missing_ensures, 1);

    let catalog = index_combinators_from_source("theorem stepChunkOk : True := trivial\n", "Mod");
    let diags = parse_lean_diagnostics(
        "Foo.lean:12:4: error: type mismatch in stepChunkOk",
        &catalog,
    );
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].kind, "type_mismatch");

    let distill = run_distill(
        &root.join("verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean"),
        &root.join("verification/gpu-lower/proofs"),
    )
    .expect("distill real proof");
    assert_eq!(distill["schema"], "noble-proof-oracle-distill/v1");
    assert_eq!(distill["forbidden_tokens"], 0);

    // RSI Factory profile materialization + ELF64 builder + M1 subsumption negative control.
    let base = materialize_profile(&root, "wave15_poly1305_mac").expect("materialize baseline");
    let cand = materialize_profile(&root, "wave16_poly1305_fast").expect("materialize candidate");
    assert_eq!(base.bytes.len(), 3198);
    assert_eq!(cand.bytes.len(), 454);

    let built = build_elf64_shared_object(&[ElfKernelInput {
        symbol: cand.profile.symbol.to_string(),
        bytes: cand.bytes.clone(),
    }])
    .expect("build ET_DYN .so");
    assert_eq!(&built.elf[0..4], b"\x7fELF");
    assert_eq!(built.text_bytes.len(), 454);

    // Stronger alignment precondition (64 B vs 1 B) MUST be rejected by Stage 2 M1 subsumption!
    let tmp = fresh_tmp_dir("rsi");
    let neg_s2 = run_stage2_verify_and_subsume(
        &root,
        &tmp,
        "wave15_poly1305_mac",
        "neg_stronger_precond_64b",
        false,
    )
    .expect("stage2 neg");
    assert_eq!(neg_s2["passed"], Value::Bool(false));
    assert_eq!(neg_s2["code"], "E_SUBSUMPTION_STRONGER_PRECONDITION");

    // Verdict evaluator JSON handling.
    fs::write(
        tmp.join("stage1-fast-kill.json"),
        json!({ "passed": true, "code": "OK", "detail": "ok" }).to_string(),
    )
    .expect("write s1");
    fs::write(
        tmp.join("stage2-verify-subsume.json"),
        serde_json::to_string(&neg_s2).expect("json"),
    )
    .expect("write s2");
    fs::write(
        tmp.join("stage3-zen5-bench.json"),
        json!({ "passed": false, "code": "E_SUBSUMPTION_STRONGER_PRECONDITION", "detail": "skipped" }).to_string(),
    )
    .expect("write s3");
    let eval = evaluate_rsi_verdict(&tmp).expect("eval rsi");
    assert_eq!(eval["all_gates_passed"], Value::Bool(false));
    assert_eq!(eval["killed_at_stage"], json!(2));
    assert_eq!(eval["code"], "E_SUBSUMPTION_STRONGER_PRECONDITION");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn cli_binary_subcommands_end_to_end() {
    let bin = env!("CARGO_BIN_EXE_noble-workflow-tools");
    let root = repo_root();

    // 1. sandbox validate-bind rejects 0.0.0.0 with E_WAN_LOOPBACK_ONLY, accepts 127.0.0.1.
    let bad_bind = std::process::Command::new(bin)
        .args(["sandbox", "validate-bind", "--host", "0.0.0.0", "--port", "4242"])
        .output()
        .expect("run sandbox validate-bind bad");
    assert!(!bad_bind.status.success());
    assert!(String::from_utf8_lossy(&bad_bind.stderr).contains(E_WAN_LOOPBACK_ONLY));

    let ok_bind = std::process::Command::new(bin)
        .args(["sandbox", "validate-bind", "--host", "127.0.0.1", "--port", "4242"])
        .output()
        .expect("run sandbox validate-bind ok");
    assert!(ok_bind.status.success());
    let bind_json: Value = serde_json::from_slice(&ok_bind.stdout).expect("parse bind json");
    assert_eq!(bind_json["ok"], Value::Bool(true));

    // 2. rtl lower & simulate.
    let rtl_out = std::process::Command::new(bin)
        .args(["rtl", "simulate", "--kernel", "fnv1a", "--input", "noble-rtl"])
        .output()
        .expect("run rtl simulate");
    assert!(rtl_out.status.success());
    let rtl_json: Value = serde_json::from_slice(&rtl_out.stdout).expect("parse rtl json");
    assert_eq!(rtl_json["ok"], Value::Bool(true));

    // 3. ebpf lower on real .nssa kernel.
    let ebpf_out = std::process::Command::new(bin)
        .args([
            "ebpf",
            "lower",
            "--in",
            &root
                .join("tools/noble-ebpf/kernels/xdp_ipv4_udp_filter.nssa")
                .to_string_lossy(),
        ])
        .output()
        .expect("run ebpf lower");
    assert!(ebpf_out.status.success());
    let ebpf_json: Value = serde_json::from_slice(&ebpf_out.stdout).expect("parse ebpf json");
    assert_eq!(ebpf_json["verified"], Value::Bool(false));
    assert_eq!(ebpf_json["func_name"], "xdp_ipv4_udp_port_filter");

    // 4. specialize eval-oracle.
    let spec_out = std::process::Command::new(bin)
        .args(["specialize", "eval-oracle", "--policy", "v1", "--proto", "6", "--dst-port", "443"])
        .output()
        .expect("run specialize");
    assert!(spec_out.status.success());
    let spec_json: Value = serde_json::from_slice(&spec_out.stdout).expect("parse spec json");
    assert_eq!(spec_json["verdict"], ACTION_ALLOW);

    // 5. proof-oracle distill on real Lean module.
    let po_out = std::process::Command::new(bin)
        .args([
            "proof-oracle",
            "distill",
            "--lean",
            &root
                .join("verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean")
                .to_string_lossy(),
            "--proof-dir",
            &root.join("verification/gpu-lower/proofs").to_string_lossy(),
        ])
        .output()
        .expect("run proof-oracle distill");
    assert!(po_out.status.success());
    let po_json: Value = serde_json::from_slice(&po_out.stdout).expect("parse po json");
    assert_eq!(po_json["schema"], "noble-proof-oracle-distill/v1");
}
