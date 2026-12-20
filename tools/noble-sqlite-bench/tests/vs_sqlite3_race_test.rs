#![forbid(unsafe_code)]
//! Integration & fail-closed negative-control test suite for `noble-sqlite-bench`.

use noble_sqlite::{
    SQL_VDBE_ROOT_LINKED_BYTES, SQL_VDBE_ROOT_PEAK_STACK_BYTES, SQL_VDBE_ROOT_RAW_BLAKE3,
};
use noble_sqlite_bench::{
    build_and_verify_sqlite_npkg_v3, compute_receipt_digest, emit_and_verify_kernels,
    format_race_table, host_has_avx512f, probe_toolchain, run_c_runner_with_all_symbols,
    run_c_runner_with_kernel_files, run_head_to_head_race, verify_kernel_bytes_digest,
    verify_race_outputs, BenchConfig, RaceReceipt, RawOutputsBundle,
    COMPOSED_VDBE_ROOT_PROOF_MODULE_PATH, LEAN_PROOF_MODULE_PATH, RACE_RECEIPT_SCHEMA,
};
use noble_sqlite_kernels::{
    SQL_BTREE_BSEARCH_X86_BLAKE3, SQL_BTREE_BSEARCH_X86_LEN, SQL_FILTER_SUM_AVX512_BLAKE3,
    SQL_FILTER_SUM_AVX512_LEN, SQL_VARINT_BATCH_X86_BLAKE3, SQL_VARINT_BATCH_X86_LEN,
    SQL_WAL_CHECKSUM_X86_BLAKE3, SQL_WAL_CHECKSUM_X86_LEN,
};

#[test]
fn head_to_head_race_vs_sqlite3_full_suite_and_receipt() {
    assert!(
        host_has_avx512f(),
        "host CPU must support avx512f to execute sql_filter_sum_avx512"
    );

    let outcome = run_head_to_head_race(BenchConfig::full())
        .expect("full head-to-head race vs libsqlite3 must succeed with 100% bit-exact outputs");
    let receipt = &outcome.receipt;

    // Print the human-readable comparison table for audit / `--nocapture` visibility.
    let table = format_race_table(receipt);
    println!("{table}");
    assert!(table.contains("NobleSQLite (.nssa .npkg) vs Clang -O3 -march=native vs Official libsqlite3"));
    assert!(table.contains("Honest Scope Disclosure"));

    // Verify receipt metadata & schema.
    assert_eq!(receipt.schema_version, RACE_RECEIPT_SCHEMA);
    assert!(!receipt.git_commit.is_empty());
    assert!(
        receipt.sqlite3_version.starts_with("3."),
        "expected real SQLite 3.x version, got `{}`",
        receipt.sqlite3_version
    );

    // Verify all 4 triple-kernel-proved native kernel digests and sizes.
    assert_eq!(receipt.kernels.len(), 4);
    let expected_kernels = [
        (
            "sql_filter_sum_avx512",
            SQL_FILTER_SUM_AVX512_LEN,
            SQL_FILTER_SUM_AVX512_BLAKE3,
        ),
        (
            "sql_btree_bsearch_x86",
            SQL_BTREE_BSEARCH_X86_LEN,
            SQL_BTREE_BSEARCH_X86_BLAKE3,
        ),
        (
            "sql_varint_batch_x86",
            SQL_VARINT_BATCH_X86_LEN,
            SQL_VARINT_BATCH_X86_BLAKE3,
        ),
        (
            "sql_wal_checksum_x86",
            SQL_WAL_CHECKSUM_X86_LEN,
            SQL_WAL_CHECKSUM_X86_BLAKE3,
        ),
    ];
    for (rec, (name, len, hash)) in receipt.kernels.iter().zip(expected_kernels.iter()) {
        assert_eq!(rec.name, *name);
        assert_eq!(rec.text_len, *len);
        assert_eq!(rec.text_blake3, *hash);
        assert_eq!(rec.static_stack_bound_bytes, 0);
        assert_eq!(rec.verification_tier, "T1_NATIVE_BYTES");
        assert_eq!(rec.lean_proof_module, LEAN_PROOF_MODULE_PATH);
    }

    // Verify bit-exact output equality and non-trivial work across all 5 benchmarks.
    assert!(receipt.bench1_filter_sum.bit_exact_equal);
    assert_eq!(receipt.bench1_filter_sum.rows, 1_000_000);
    assert!(receipt.bench1_filter_sum.matched_count > 200_000);
    assert!(receipt.bench1_filter_sum.noble_avx512_ms > 0.0);
    assert!(receipt.bench1_filter_sum.sqlite3_scan_ms > 0.0);
    assert!(receipt.bench1_filter_sum.sqlite3_indexed_ms > 0.0);
    assert!(receipt.bench1_filter_sum.clang_o3_ms > 0.0);

    assert!(receipt.bench2_btree_lookup.bit_exact_equal);
    assert_eq!(receipt.bench2_btree_lookup.table_keys, 100_000);
    assert_eq!(receipt.bench2_btree_lookup.lookups, 100_000);
    assert!(receipt.bench2_btree_lookup.hits > 80_000);
    assert!(receipt.bench2_btree_lookup.hits < 95_000);
    assert!(receipt.bench2_btree_lookup.noble_bsearch_ms > 0.0);

    assert!(receipt.bench3_varint_decode.bit_exact_equal);
    assert_eq!(receipt.bench3_varint_decode.varints, 1_000_000);
    assert_eq!(receipt.bench3_varint_decode.decoded_count, 1_000_000);
    assert!(receipt.bench3_varint_decode.encoded_bytes > 1_000_000);
    assert!(receipt.bench3_varint_decode.noble_varint_ms > 0.0);

    assert!(receipt.bench4_wal_checksum.bit_exact_equal);
    assert_eq!(receipt.bench4_wal_checksum.frames, 1_000);
    assert_eq!(receipt.bench4_wal_checksum.frame_bytes, 4_096);
    assert_eq!(receipt.bench4_wal_checksum.total_bytes, 4_096_000);
    assert!(receipt.bench4_wal_checksum.noble_wal_ms > 0.0);

    // Bench 5: Real proof-carrying `.npkg` v3 + single linked `sql_vdbe_root_exec` vs official `libsqlite3`
    let b5 = &receipt.bench5_full_sql_engine;
    assert!(b5.bit_exact_equal);
    assert!(b5.npkg_total_bytes > 100_000);
    assert_eq!(b5.npkg_blake3.len(), 64);
    assert!(!b5.npkg_spec_verified);
    assert!(!b5.npkg_admitted);
    assert!(b5.npkg_live_replayed);
    assert!(!b5.npkg_independent_kernel_verified);
    assert_eq!(b5.vdbe_root_linked_bytes, SQL_VDBE_ROOT_LINKED_BYTES);
    assert_eq!(b5.vdbe_root_blake3, SQL_VDBE_ROOT_RAW_BLAKE3);
    assert_eq!(b5.vdbe_root_peak_stack_bytes, SQL_VDBE_ROOT_PEAK_STACK_BYTES);
    assert_eq!(b5.rows, 5_000);
    assert_eq!(b5.point_lookups, 500);
    assert_eq!(b5.point_found_count, 500);
    assert!(b5.range_count > 1_000);
    assert!(b5.noble_db_pages >= 25);
    assert!(b5.noble_db_file_bytes >= 102_400);
    assert!(b5.noble_wal_frames >= 25);
    assert!(b5.noble_wal_file_bytes > 100_000);
    assert_eq!(b5.noble_sqlite3_interop_integrity_check, "ok");
    assert_eq!(b5.sqlite3_wal_mode, "wal");
    assert!(b5.noble_nssa_npkg.total_ms > 0.0);
    assert!(b5.sqlite3.total_ms > 0.0);

    // Verify honest scope disclosure distinguishes Lean-proved superopt leaves vs composed call_sw proof.
    assert!(receipt
        .honest_scope_notes
        .lean_proved_scope
        .contains("NobleSqliteCoreByteProof.lean"));
    assert!(receipt
        .honest_scope_notes
        .lean_proved_scope
        .contains(COMPOSED_VDBE_ROOT_PROOF_MODULE_PATH));
    assert!(receipt
        .honest_scope_notes
        .lean_proved_scope
        .contains("NOT full machine-instruction-by-instruction behavioral refinement"));
    assert!(receipt
        .honest_scope_notes
        .nssa_npkg_engine_scope
        .contains("ZERO C VDBE opcode switch loop"));
    assert!(receipt
        .honest_scope_notes
        .nssa_npkg_engine_scope
        .contains("spec_verified=false"));

    // Verify receipt digest determinism and JSON round-trip fidelity.
    assert_eq!(compute_receipt_digest(receipt), receipt.receipt_blake3);
    let json = serde_json::to_string_pretty(receipt).expect("serialize receipt");
    let decoded: RaceReceipt = serde_json::from_str(&json).expect("deserialize receipt");
    assert_eq!(compute_receipt_digest(&decoded), receipt.receipt_blake3);

    // Negative control on receipt digest: mutating a single field MUST change the digest.
    let mut tampered = decoded.clone();
    tampered.bench1_filter_sum.noble_avx512_ms += 0.001;
    assert_ne!(compute_receipt_digest(&tampered), receipt.receipt_blake3);
    let mut tampered_scope = decoded;
    tampered_scope.honest_scope_notes.nssa_npkg_engine_scope.push('!');
    assert_ne!(
        compute_receipt_digest(&tampered_scope),
        receipt.receipt_blake3
    );
}

#[test]
fn negative_control_mismatch_detection_fires_on_every_benchmark() {
    let valid = RawOutputsBundle {
        b1_sqlite3_scan_count: 250_123,
        b1_sqlite3_scan_sum: -42_000,
        b1_sqlite3_idx_count: 250_123,
        b1_sqlite3_idx_sum: -42_000,
        b1_clang_count: 250_123,
        b1_clang_sum: -42_000,
        b1_noble_count: 250_123,
        b1_noble_sum: -42_000,
        b2_sqlite3_hits: 90_000,
        b2_sqlite3_val_sum: 123_456_789,
        b2_sqlite3_checksum: 0xAABB_CCDD_EEFF_0011,
        b2_clang_hits: 90_000,
        b2_clang_val_sum: 123_456_789,
        b2_clang_checksum: 0xAABB_CCDD_EEFF_0011,
        b2_noble_hits: 90_000,
        b2_noble_val_sum: 123_456_789,
        b2_noble_checksum: 0xAABB_CCDD_EEFF_0011,
        b3_clang_count: 1_000_000,
        b3_clang_sum: 99_999_999,
        b3_clang_checksum: 0x1122_3344_5566_7788,
        b3_noble_count: 1_000_000,
        b3_noble_sum: 99_999_999,
        b3_noble_checksum: 0x1122_3344_5566_7788,
        b4_clang_s0: 0x1234_5678,
        b4_clang_s1: 0x9ABC_DEF0,
        b4_noble_s0: 0x1234_5678,
        b4_noble_s1: 0x9ABC_DEF0,
        b5_sqlite3_point_found: 500,
        b5_sqlite3_point_sum: 1_234,
        b5_sqlite3_point_checksum: 0x5555_AAAA_3333_CCCC,
        b5_sqlite3_range_count: 1_250,
        b5_sqlite3_range_sum: -77,
        b5_sqlite3_range_min: -24_990,
        b5_sqlite3_range_max: 24_995,
        b5_noble_point_found: 500,
        b5_noble_point_sum: 1_234,
        b5_noble_point_checksum: 0x5555_AAAA_3333_CCCC,
        b5_noble_range_count: 1_250,
        b5_noble_range_sum: -77,
        b5_noble_range_min: -24_990,
        b5_noble_range_max: 24_995,
        b5_interop_row_count: 5_000,
        b5_interop_range_count: 1_250,
        b5_interop_range_sum: -77,
        b5_interop_range_min: -24_990,
        b5_interop_range_max: 24_995,
        b5_interop_integrity_check: "ok".to_string(),
    };

    assert!(verify_race_outputs(&valid).is_ok());

    let mut cases: Vec<(&str, RawOutputsBundle)> = Vec::new();
    {
        let mut m = valid.clone();
        m.b1_noble_sum += 1;
        cases.push(("bench1_noble_sum", m));
    }
    {
        let mut m = valid.clone();
        m.b1_sqlite3_idx_count -= 1;
        cases.push(("bench1_idx_count", m));
    }
    {
        let mut m = valid.clone();
        m.b2_noble_checksum ^= 1;
        cases.push(("bench2_noble_checksum", m));
    }
    {
        let mut m = valid.clone();
        m.b3_noble_sum = m.b3_noble_sum.wrapping_add(1);
        cases.push(("bench3_noble_sum", m));
    }
    {
        let mut m = valid.clone();
        m.b4_noble_s1 ^= 0x8000_0000;
        cases.push(("bench4_noble_s1", m));
    }
    {
        let mut m = valid.clone();
        m.b5_noble_point_checksum ^= 0x10;
        cases.push(("bench5_point_checksum", m));
    }
    {
        let mut m = valid.clone();
        m.b5_noble_range_sum += 5;
        cases.push(("bench5_range_sum", m));
    }
    {
        let mut m = valid.clone();
        m.b5_interop_range_max -= 1;
        cases.push(("bench5_interop_range_max", m));
    }
    {
        let mut m = valid.clone();
        m.b5_interop_integrity_check = "corrupt".to_string();
        cases.push(("bench5_interop_integrity", m));
    }

    for (label, mutated) in cases {
        let err = verify_race_outputs(&mutated)
            .expect_err(&format!("mismatch control `{label}` must fail closed"));
        assert_eq!(
            err.code(),
            "E_BENCH_RESULT_MISMATCH",
            "unexpected error code for `{label}`: {err}"
        );
    }
}

#[test]
fn negative_control_kernel_and_nssa_tamper_rejected_before_prot_exec() {
    let kernels = emit_and_verify_kernels().expect("emit verified kernels");

    // 1. Flip 1 bit in sql_filter_sum_avx512 and assert Rust fails closed.
    let mut tampered = kernels[0].text_bytes.clone();
    tampered[0] ^= 0x01;
    let rust_err = verify_kernel_bytes_digest(
        "sql_filter_sum_avx512",
        &tampered,
        SQL_FILTER_SUM_AVX512_LEN,
        SQL_FILTER_SUM_AVX512_BLAKE3,
    )
    .expect_err("tampered kernel bytes must fail Rust BLAKE3 verification");
    assert_eq!(rust_err.code(), "E_BENCH_KERNEL_DIGEST");

    // 2. Pass the 1-bit-tampered superopt kernel into the C11 runner and assert pre-PROT_EXEC reject.
    let toolchain = probe_toolchain().expect("probe toolchain");
    let tiny_cfg = BenchConfig {
        bench1_rows: 100,
        bench2_keys: 100,
        bench2_lookups: 100,
        bench3_varints: 100,
        bench4_frames: 2,
        bench5_rows: 10,
        bench5_point_lookups: 5,
    };
    let c_err = run_c_runner_with_kernel_files(
        &toolchain,
        tiny_cfg,
        [
            &tampered,
            &kernels[1].text_bytes,
            &kernels[2].text_bytes,
            &kernels[3].text_bytes,
        ],
        [
            &kernels[0].text_blake3,
            &kernels[1].text_blake3,
            &kernels[2].text_blake3,
            &kernels[3].text_blake3,
        ],
    )
    .expect_err("C11 runner must reject tampered leaf kernel before PROT_EXEC");
    assert_eq!(c_err.code(), "E_BENCH_KERNEL_DIGEST");

    // 3. Flip 1 bit in the single linked `.nssa` `sql_vdbe_root_exec` binary (`54,515 B`) extracted
    //    from real `.npkg` v3 and assert the C11 multi-chunk BLAKE3 verifier refuses PROT_EXEC!
    let (_built, handle) = build_and_verify_sqlite_npkg_v3().expect("build valid .npkg v3");
    let mut tampered_root = handle.vdbe_root_x86().bytes().to_vec();
    tampered_root[4096] ^= 0x80;
    let nssa_err = run_c_runner_with_all_symbols(
        &toolchain,
        tiny_cfg,
        [
            &kernels[0].text_bytes,
            &kernels[1].text_bytes,
            &kernels[2].text_bytes,
            &kernels[3].text_bytes,
        ],
        [
            &kernels[0].text_blake3,
            &kernels[1].text_blake3,
            &kernels[2].text_blake3,
            &kernels[3].text_blake3,
        ],
        &tampered_root,
        handle.vdbe_root_x86().text_blake3(),
    )
    .expect_err("C11 runner must reject 1-bit tampered linked sql_vdbe_root_exec binary before PROT_EXEC");
    assert_eq!(nssa_err.code(), "E_BENCH_KERNEL_DIGEST");
}
