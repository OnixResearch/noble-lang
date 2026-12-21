#![forbid(unsafe_code)]
//! Live E2E Integration Test Suite for Track 6 — 100x Content-Addressed Store Fabric.
//!
//! Exercises ALL 5 CA-Store superpowers end-to-end:
//! 1. Live 2-node Iroh QUIC Pareto mesh upgrade (`scalar -> avx512`) with real `.npkg` v3
//!    `NoStdLeanKernel` CIC replay + 6 fail-closed negative controls (`.unpkg`, 1-bit tamper,
//!    wrong `spec_id`, slower regression, unsupported ISA, stack overflow).
//! 2. Global proof-memoized early-cutoff (`noble_ssa::nssa_merkle` alpha-rename 0-ms hit,
//!    `call_sw` callee body swap 0-reproof hit, semantic edit strict invalidation).
//! 3. `< 4 KB` zero-binary `SpecDagManifest` hardware-adaptive late binding (`Zen5Avx512`,
//!    `X86_64Scalar`, `Wasm32`) over 4 KiB Bao-verified streaming + immediate packet-0 1-bit
//!    tamper rejection (`E_BAO_ROOT_MISMATCH`) + oversized/embedded-binary manifest rejections.
//! 4. Zero diamond dependency hell + 1,000-tenant shared `PROT_NONE`-flanked `RX` page live
//!    execution on AMD Zen 5 silicon (`unique_rx_mappings == 1`, `99.9%` RAM reduction, `0`
//!    mismatches, `0` callee-saved clobbers).
//! 5. Live Iroh QUIC NIST SP 800-208 LMS-signed revocation broadcast + forged/tampered
//!    rejection (`E_REVOCATION_SIG_INVALID`) + `< 1 ms` auto-failover (`avx512 -> scalar`,
//!    `0` dropped calls) + all-revoked fail-closed (`E_NO_ADMITTED_IMPL`).
//! 6. Full CLI `noble-ca-fabric run-demo --json` BLAKE3-sealed receipt verification.

use std::process::Command;
use std::sync::OnceLock;

use noble_ca_fabric::{
    late_binder::{
        run_late_binder_demo, MAX_SPEC_MANIFEST_BYTES, SPEC_DAG_MANIFEST_SCHEMA_V1,
    },
    pareto_resolver::run_pareto_mesh_demo,
    proof_memo::run_proof_memo_demo,
    revocation::run_revocation_failover_demo,
    rx_dedup::{run_rx_dedup_demo_with_runner_c, DEFAULT_TENANT_COUNT},
    CaFabricBootstrap, CaFabricDemoReceipt, CA_FABRIC_RECEIPT_SCHEMA_V1, E_BAO_ROOT_MISMATCH,
    E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN, E_CA_FABRIC_MANIFEST_OVERSIZED,
    E_CA_FABRIC_PARETO_REGRESSION, E_CA_FABRIC_SPEC_ID_MISMATCH, E_CA_FABRIC_STACK_EXCEEDED,
    E_CA_FABRIC_UNSUPPORTED_ISA, E_NO_ADMITTED_IMPL, E_REVOCATION_SIG_INVALID, E_UNPKG_NOT_NPKG,
};

static SHARED_BOOT: OnceLock<CaFabricBootstrap> = OnceLock::new();

fn shared_boot() -> &'static CaFabricBootstrap {
    SHARED_BOOT.get_or_init(|| {
        CaFabricBootstrap::bootstrap_default()
            .unwrap_or_else(|e| panic!("failed bootstrapping real .npkg v3 + Lean bundle: {e}"))
    })
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn superpower1_pareto_quic_mesh_and_fail_closed_controls() {
    let report = run_pareto_mesh_demo(shared_boot())
        .await
        .unwrap_or_else(|e| panic!("superpower1 failed: {e}"));

    assert_ne!(report.node_a_endpoint_id, report.node_b_endpoint_id);
    assert_ne!(
        report.initial_artifact_blake3,
        report.upgraded_artifact_blake3
    );
    assert!(report.upgraded_latency_ns < report.initial_latency_ns);
    assert!(report.speedup_factor > 10.0);
    assert!(report.nostd_cic_replays >= 2);
    assert!(report.served_calls >= 100);
    assert_eq!(report.dropped_calls, 0);

    // All 6 fail-closed negative controls:
    assert_eq!(report.negative_controls.unpkg_rejected_code, E_UNPKG_NOT_NPKG);
    assert!(!report.negative_controls.tampered_npkg_rejected_code.is_empty());
    assert_eq!(
        report.negative_controls.wrong_spec_id_rejected_code,
        E_CA_FABRIC_SPEC_ID_MISMATCH
    );
    assert_eq!(
        report.negative_controls.slower_regression_rejected_code,
        E_CA_FABRIC_PARETO_REGRESSION
    );
    assert_eq!(
        report.negative_controls.unsupported_isa_rejected_code,
        E_CA_FABRIC_UNSUPPORTED_ISA
    );
    assert_eq!(
        report.negative_controls.stack_overflow_rejected_code,
        E_CA_FABRIC_STACK_EXCEEDED
    );
}

#[test]
fn superpower2_proof_memo_early_cutoff_and_semantic_invalidation() {
    let report = run_proof_memo_demo(shared_boot())
        .unwrap_or_else(|e| panic!("superpower2 failed: {e}"));

    assert_ne!(
        report.raw_source_a_blake3,
        report.raw_source_b_alpha_renamed_blake3
    );
    assert_eq!(report.alpha_merkle_hash_a, report.alpha_merkle_hash_b);
    assert!(report.alpha_merkle_identical);
    assert!(report.alpha_rename_hit);
    assert!(report.callee_body_swap_hit);
    assert!(report.semantic_edit_invalidated);
    assert!(report.cache_hits >= 2);
    assert_eq!(report.cache_misses, 1);
    assert_eq!(report.caller_reproofs_on_early_cutoff, 0);
    assert!(report.nld1_proof_delta_bytes > 0);
}

#[test]
fn superpower3_late_binder_under_4kb_bao_stream_and_tamper_control() {
    let report = run_late_binder_demo(shared_boot())
        .unwrap_or_else(|e| panic!("superpower3 failed: {e}"));

    assert_eq!(report.manifest_schema, SPEC_DAG_MANIFEST_SCHEMA_V1);
    assert!(report.manifest_bytes < MAX_SPEC_MANIFEST_BYTES);
    assert!(report.manifest_under_4kb);
    assert_eq!(report.embedded_binary_bytes, 0);
    assert_eq!(report.profile_bindings.len(), 3);

    let zen5 = report
        .profile_bindings
        .get("zen5_avx512")
        .unwrap_or_else(|| panic!("missing zen5_avx512 binding"));
    let scalar = report
        .profile_bindings
        .get("x86_64_scalar")
        .unwrap_or_else(|| panic!("missing x86_64_scalar binding"));
    let wasm = report
        .profile_bindings
        .get("wasm32")
        .unwrap_or_else(|| panic!("missing wasm32 binding"));

    assert!(zen5.nostd_cic_replayed);
    assert!(zen5.verified_for_profile);
    assert!(scalar.nostd_cic_replayed);
    assert!(scalar.verified_for_profile);
    assert!(!wasm.nostd_cic_replayed);
    assert!(wasm.verified_for_profile);
    assert!(zen5.selected_latency_ns < scalar.selected_latency_ns);
    assert!(scalar.selected_latency_ns < wasm.selected_latency_ns);
    assert!(zen5.bao_chunks_verified >= 1);
    assert_eq!(report.bao_1bit_packet0_rejected_code, E_BAO_ROOT_MISMATCH);
    assert_eq!(
        report.oversized_manifest_rejected_code,
        E_CA_FABRIC_MANIFEST_OVERSIZED
    );
    assert_eq!(
        report.embedded_binary_manifest_rejected_code,
        E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN
    );
}

/// Test-only Zen 5 `PROT_NONE`-flanked shared RX page runner (kept strictly inside `tests/` for Gate 17).
const RX_DEDUP_RUNNER_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

extern int64_t noble_ca_abi_call3(
    void *fn_ptr,
    const int64_t *keys,
    uint64_t len,
    int64_t target,
    uint64_t *clobber_out
);

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "usage: %s <kernel.bin> <tenant_count> <out_results.bin>\n", argv[0]);
        return 2;
    }
    const char *bin_path = argv[1];
    unsigned long tenant_count = strtoul(argv[2], NULL, 10);
    const char *out_path = argv[3];
    if (tenant_count == 0 || tenant_count > 100000) {
        fprintf(stderr, "invalid tenant_count\n");
        return 2;
    }

    FILE *f = fopen(bin_path, "rb");
    if (!f) {
        perror("fopen kernel");
        return 3;
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        return 3;
    }
    long fsz = ftell(f);
    if (fsz <= 0 || fsz > 4096) {
        fclose(f);
        return 3;
    }
    rewind(f);

    /* Allocate ONE 3-page region: [PROT_NONE guard | RW->RX code | PROT_NONE guard]. */
    size_t page = 4096;
    uint8_t *region = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED) {
        perror("mmap");
        fclose(f);
        return 4;
    }
    uint8_t *code_page = region + page;
    if (mprotect(code_page, page, PROT_READ | PROT_WRITE) != 0) {
        perror("mprotect RW");
        munmap(region, 3 * page);
        fclose(f);
        return 4;
    }
    memset(code_page, 0xCC, page); /* INT3 fill for unused tail */
    if (fread(code_page, 1, (size_t)fsz, f) != (size_t)fsz) {
        munmap(region, 3 * page);
        fclose(f);
        return 4;
    }
    fclose(f);

    /* Strict W^X seal: RW -> RX (never RWX!). */
    if (mprotect(code_page, page, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX");
        munmap(region, 3 * page);
        return 5;
    }

    int64_t *results = calloc(tenant_count, sizeof(int64_t));
    if (!results) {
        munmap(region, 3 * page);
        return 6;
    }

    /* Execute the SINGLE shared RX mapping across all N independent tenant datasets. */
    int64_t keys[32];
    uint64_t total_clobbers = 0;
    uint64_t t0 = monotonic_ns();
    for (unsigned long t = 0; t < tenant_count; t++) {
        int64_t base = (int64_t)(t * 100UL) - 50000LL;
        for (int k = 0; k < 32; k++) {
            keys[k] = base + (int64_t)(k * 3);
        }
        /* Alternate exact hits and misses across tenants. */
        int64_t target = (t % 2 == 0)
            ? keys[t % 32]
            : (base + (int64_t)((t % 32) * 3) + 1);
        uint64_t clobbers = 0;
        results[t] = noble_ca_abi_call3((void *)code_page, keys, 32ULL, target, &clobbers);
        total_clobbers += clobbers;
    }
    uint64_t elapsed_ns = monotonic_ns() - t0;

    FILE *out = fopen(out_path, "wb");
    if (!out) {
        free(results);
        munmap(region, 3 * page);
        return 7;
    }
    if (fwrite(results, sizeof(int64_t), tenant_count, out) != tenant_count) {
        fclose(out);
        free(results);
        munmap(region, 3 * page);
        return 7;
    }
    fclose(out);
    free(results);
    munmap(region, 3 * page);

    printf("{\"unique_mmap_count\":1,\"tenant_executions\":%lu,\"clobbers\":%llu,\"elapsed_ns\":%llu}\n",
        tenant_count,
        (unsigned long long)total_clobbers,
        (unsigned long long)elapsed_ns);
    return 0;
}
"#;

#[test]
fn superpower4_zero_diamond_hell_and_1000_tenant_zen5_shared_rx_page() {
    let report = run_rx_dedup_demo_with_runner_c(shared_boot(), Some(RX_DEDUP_RUNNER_C))
        .unwrap_or_else(|e| panic!("superpower4 failed: {e}"));

    assert_ne!(report.diamond_spec_v1, report.diamond_spec_v2);
    assert_eq!(report.diamond_distinct_mappings, 2);
    assert_eq!(report.diamond_collisions, 0);

    assert_eq!(report.tenant_count, DEFAULT_TENANT_COUNT);
    assert_eq!(report.unique_rx_mappings, 1);
    assert!(report.code_ram_reduction_pct >= 99.89);
    assert_eq!(report.live_zen5_unique_mmap_count, 1);
    assert_eq!(report.live_zen5_tenant_executions, DEFAULT_TENANT_COUNT);
    assert_eq!(report.live_zen5_mismatches, 0);
    assert_eq!(report.live_zen5_callee_saved_clobbers, 0);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn superpower5_lms_revocation_quic_failover_and_fail_closed() {
    let report = run_revocation_failover_demo(shared_boot())
        .await
        .unwrap_or_else(|e| panic!("superpower5 failed: {e}"));

    assert_ne!(report.authority_endpoint_id, report.worker_endpoint_id);
    assert_eq!(report.initial_active_isa, "x86_64_avx512");
    assert_eq!(
        report.forged_revocation_rejected_code,
        E_REVOCATION_SIG_INVALID
    );
    assert_eq!(
        report.tampered_revocation_rejected_code,
        E_REVOCATION_SIG_INVALID
    );
    assert_eq!(report.failover_active_isa, "x86_64_baseline");
    assert!(report.failover_under_1ms);
    assert!(report.failover_latency_us < 1_000);
    assert_eq!(report.served_calls_before_all_revoked, 50);
    assert_eq!(report.dropped_calls_during_failover, 0);
    assert_eq!(report.all_revoked_fail_closed_code, E_NO_ADMITTED_IMPL);
}

#[test]
fn cli_run_demo_json_emits_blake3_sealed_receipt() {
    let bin = env!("CARGO_BIN_EXE_noble-ca-fabric");
    let output = Command::new(bin)
        .args(["run-demo", "--json"])
        .output()
        .unwrap_or_else(|e| panic!("failed spawning noble-ca-fabric CLI: {e}"));

    assert!(
        output.status.success(),
        "noble-ca-fabric run-demo --json failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let receipt: CaFabricDemoReceipt = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|e| panic!("invalid JSON receipt: {e}"));
    assert_eq!(receipt.schema, CA_FABRIC_RECEIPT_SCHEMA_V1);

    let recomputed = receipt
        .compute_canonical_blake3()
        .unwrap_or_else(|e| panic!("recompute receipt_blake3: {e}"));
    assert_eq!(receipt.receipt_blake3, recomputed);
    assert_eq!(receipt.superpower1_pareto_mesh.dropped_calls, 0);
    assert_eq!(
        receipt
            .superpower2_proof_memo
            .caller_reproofs_on_early_cutoff,
        0
    );
    assert!(receipt.superpower3_late_binder.manifest_under_4kb);
    assert_eq!(receipt.superpower4_rx_dedup.unique_rx_mappings, 1);
    assert_eq!(receipt.superpower4_rx_dedup.live_zen5_mismatches, 0);
    assert!(receipt.superpower5_revocation.failover_under_1ms);
    assert_eq!(
        receipt.superpower5_revocation.all_revoked_fail_closed_code,
        E_NO_ADMITTED_IMPL
    );
}
