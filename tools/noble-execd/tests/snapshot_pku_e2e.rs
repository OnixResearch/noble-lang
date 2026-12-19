#![forbid(unsafe_code)]
#![cfg(feature = "posix-host")]
//! End-to-End Live Verification Suite for Track 1:
//! 1. Verified Cloud Hypervisor CoW Snapshot & Clone Restore (`N = 10` consecutive restores +
//!    cold-boot baseline + live serial `ps`/`mem`/`get`/`set`/`shutdown` + `vm.info` Running +
//!    CoW isolation proof + 4/4 fail-closed pre-launch snapshot tamper controls).
//! 2. Live AMD Zen 5 Hardware PKU (`PKRU`) Multi-Tenant SIP Sandbox (`12` SIP domains at
//!    `128 KiB` each, `200,000` live hardware `wrpkru` switches, `rdpkru` cross-check against
//!    pure Rust `PkuDomainController`, authorized RW checksum, and 3/3 live hardware `SIGSEGV`
//!    `SEGV_PKUERR` traps with victim memory integrity proof).

use std::fs::OpenOptions;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

use noble_execd::microvm_bench::{build_and_audit_pure_noble_os_image, verify_zero_orphan_pids};
use noble_execd::pku_sip_sandbox::{
    run_live_pku_hardware_benchmark, PkuAccessRights, PkuDomainController, PkuKeyId,
    PkuSandboxError, SipArenaSpan, LINUX_SEGV_PKUERR, MAX_PKU_SIP_DOMAINS, MAX_SIP_ARENA_BYTES,
    PKU_BENCH_SCHEMA, PKU_PAGE_SIZE,
};
use noble_execd::snapshot_clone::{
    run_snapshot_clone_benchmark, verify_and_restore_clone, MemoryRestoreMode, SnapshotCloneError,
    SNAPSHOT_CLONE_BENCH_SCHEMA, SNAPSHOT_FILE_CONFIG, SNAPSHOT_FILE_MEMORY_RANGES,
    SNAPSHOT_FILE_STATE,
};

const COLD_BOOT_COUNT: usize = 10;
const RESTORE_CLONE_COUNT: usize = 10;
const PKU_SIP_DOMAIN_COUNT: usize = 12;
const PKU_WRPKRU_SWITCHES: u64 = 200_000;

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("tools/noble-execd has repo root 2 levels up")
        .to_path_buf()
}

/// Flip bit 0 at `offset` in `path` in-place (used for reversible 1-bit tamper controls).
fn flip_single_bit_in_file(path: &Path, offset: u64) {
    let mut f = OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .expect("open snapshot file for 1-bit tamper control");
    f.seek(SeekFrom::Start(offset))
        .expect("seek to tamper offset");
    let mut byte = [0u8; 1];
    f.read_exact(&mut byte).expect("read target byte");
    byte[0] ^= 0x01;
    f.seek(SeekFrom::Start(offset))
        .expect("seek back to tamper offset");
    f.write_all(&byte).expect("write 1-bit flipped byte");
    f.sync_all().expect("sync tampered byte");
}

#[test]
fn cloud_hypervisor_cow_snapshot_clone_10x_and_tamper_controls() {
    let root = repo_root();

    // 1. Build and independently Verus-audit the zero-C11 Pure Noble PVH ELF64 image.
    let audited = build_and_audit_pure_noble_os_image(&root)
        .expect("build and Verus-audit Pure Noble OS PVH ELF64 image");

    // 2. Run 10x cold-boot baseline vs 10x verified Cloud Hypervisor CoW snapshot-clone restores.
    let (receipt, snapshot) = run_snapshot_clone_benchmark(
        &root,
        &audited,
        COLD_BOOT_COUNT,
        RESTORE_CLONE_COUNT,
        MemoryRestoreMode::CopyOnWrite,
        Duration::from_secs(5),
    )
    .expect("10x Cloud Hypervisor CoW snapshot-clone benchmark must succeed");

    assert_eq!(receipt.schema, SNAPSHOT_CLONE_BENCH_SCHEMA);
    assert_eq!(receipt.cold_boot_count, COLD_BOOT_COUNT);
    assert_eq!(receipt.restore_count, RESTORE_CLONE_COUNT);
    assert_eq!(receipt.clean_exits, RESTORE_CLONE_COUNT);
    assert_eq!(receipt.orphan_pids, 0);
    assert_eq!(receipt.restore_samples.len(), RESTORE_CLONE_COUNT);
    assert_eq!(receipt.elf_blake3, audited.elf_blake3());
    assert!(receipt.cow_isolation_verified);
    assert!(receipt.cold_min_ms > 0.0 && receipt.cold_min_ms <= receipt.cold_p50_ms);
    assert!(receipt.cold_p50_ms <= receipt.cold_p95_ms && receipt.cold_p95_ms <= receipt.cold_max_ms);
    assert!(receipt.restore_min_ms > 0.0 && receipt.restore_min_ms <= receipt.restore_p50_ms);
    assert!(
        receipt.restore_p50_ms <= receipt.restore_p95_ms
            && receipt.restore_p95_ms <= receipt.restore_max_ms
    );
    assert_eq!(receipt.receipt_blake3, receipt.compute_canonical_blake3());
    assert!(!receipt.residual_tcb_boundaries.is_empty());

    for sample in &receipt.restore_samples {
        assert_eq!(sample.clean_exit_code, 0);
        assert!(sample.ps_probe_verified);
        assert!(sample.mem_probe_verified);
        assert!(sample.sentinel_state_verified);
        assert!(sample.cow_mutation_applied);
        assert!(sample.vm_info_running_verified);
    }

    let pids: Vec<u32> = receipt.restore_samples.iter().map(|s| s.pid).collect();
    verify_zero_orphan_pids(&pids).expect("zero orphan clone PIDs may remain");

    // 3. Fail-closed pre-launch tamper controls (4/4 MUST return E_SNAPSHOT_TAMPER BEFORE VMM spawn).
    // Control A: 1-bit tamper in `memory-ranges`
    let mem_path = snapshot.snapshot_dir().join(SNAPSHOT_FILE_MEMORY_RANGES);
    flip_single_bit_in_file(&mem_path, 4096);
    let err_mem = verify_and_restore_clone(
        &snapshot,
        MemoryRestoreMode::CopyOnWrite,
        900,
        Duration::from_secs(5),
    )
    .expect_err("1-bit tamper in memory-ranges MUST be rejected before VMM launch");
    assert_eq!(err_mem.code(), "E_SNAPSHOT_TAMPER");
    assert!(
        matches!(
            err_mem,
            SnapshotCloneError::SnapshotTamper {
                ref file_name,
                expected_blake3: _,
                actual_blake3: _,
            } if file_name == SNAPSHOT_FILE_MEMORY_RANGES
        ),
        "expected SnapshotTamper on memory-ranges, got {err_mem:?}"
    );
    flip_single_bit_in_file(&mem_path, 4096);
    snapshot
        .verify_on_disk_integrity()
        .expect("restoring flipped memory-ranges bit must restore integrity");

    // Control B: 1-bit tamper in `state.json`
    let state_path = snapshot.snapshot_dir().join(SNAPSHOT_FILE_STATE);
    flip_single_bit_in_file(&state_path, 0);
    let err_state = verify_and_restore_clone(
        &snapshot,
        MemoryRestoreMode::CopyOnWrite,
        901,
        Duration::from_secs(5),
    )
    .expect_err("1-bit tamper in state.json MUST be rejected before VMM launch");
    assert_eq!(err_state.code(), "E_SNAPSHOT_TAMPER");
    assert!(
        matches!(
            err_state,
            SnapshotCloneError::SnapshotTamper {
                ref file_name,
                expected_blake3: _,
                actual_blake3: _,
            } if file_name == SNAPSHOT_FILE_STATE
        ),
        "expected SnapshotTamper on state.json, got {err_state:?}"
    );
    flip_single_bit_in_file(&state_path, 0);

    // Control C: 1-bit tamper in `config.json`
    let config_path = snapshot.snapshot_dir().join(SNAPSHOT_FILE_CONFIG);
    flip_single_bit_in_file(&config_path, 0);
    let err_cfg = verify_and_restore_clone(
        &snapshot,
        MemoryRestoreMode::CopyOnWrite,
        902,
        Duration::from_secs(5),
    )
    .expect_err("1-bit tamper in config.json MUST be rejected before VMM launch");
    assert_eq!(err_cfg.code(), "E_SNAPSHOT_TAMPER");
    assert!(
        matches!(
            err_cfg,
            SnapshotCloneError::SnapshotTamper {
                ref file_name,
                expected_blake3: _,
                actual_blake3: _,
            } if file_name == SNAPSHOT_FILE_CONFIG
        ),
        "expected SnapshotTamper on config.json, got {err_cfg:?}"
    );
    flip_single_bit_in_file(&config_path, 0);

    // Control D: Unexpected extra file smuggled into snapshot directory
    let rogue_path = snapshot.snapshot_dir().join("rogue.bin");
    std::fs::write(&rogue_path, b"rogue").expect("write rogue snapshot file");
    let err_rogue = verify_and_restore_clone(
        &snapshot,
        MemoryRestoreMode::CopyOnWrite,
        903,
        Duration::from_secs(5),
    )
    .expect_err("unexpected extra file in snapshot dir MUST fail closed before VMM launch");
    assert_eq!(err_rogue.code(), "E_SNAPSHOT_TAMPER");
    std::fs::remove_file(&rogue_path).expect("remove rogue file");

    eprintln!(
        "[SNAPSHOT_CLONE_BENCH] vmm=\"{}\" mode={:?} fallback={:?} cold_n={} restore_n={} cold_p50_ms={:.3} cold_p95_ms={:.3} snap_capture_ms={:.3} restore_min_ms={:.3} restore_p50_ms={:.3} restore_p95_ms={:.3} restore_max_ms={:.3} digest_verify_p50_ms={:.3} speedup={:.2}x clean_exits={}/{} cow_isolated={} tamper_controls=4/4 orphan_pids=0 git_commit={} receipt_blake3={}",
        receipt.vmm_binary_version,
        receipt.actual_memory_restore_mode,
        receipt.cow_fallback_reason,
        receipt.cold_boot_count,
        receipt.restore_count,
        receipt.cold_p50_ms,
        receipt.cold_p95_ms,
        receipt.snapshot_capture_ms,
        receipt.restore_min_ms,
        receipt.restore_p50_ms,
        receipt.restore_p95_ms,
        receipt.restore_max_ms,
        receipt.digest_verify_p50_ms,
        receipt.speedup_cold_p50_over_restore_p50,
        receipt.clean_exits,
        receipt.restore_count,
        receipt.cow_isolation_verified,
        receipt.git_commit,
        receipt.receipt_blake3,
    );
}

#[test]
fn amd_zen5_hardware_pku_multi_tenant_sip_wrpkru_and_segv_pkuerr() {
    let root = repo_root();

    // 1. Pure Rust controller fail-closed invariant controls.
    assert_eq!(
        PkuKeyId::try_new(0).expect_err("host key 0 must be forbidden for tenant SIPs"),
        PkuSandboxError::InvalidPkuKey { raw_key: 0 }
    );
    assert_eq!(
        SipArenaSpan::try_new(0x1000_0000, MAX_SIP_ARENA_BYTES + PKU_PAGE_SIZE)
            .expect_err("arena > 128 KiB must fail closed"),
        PkuSandboxError::ArenaSizeInvalid {
            size_bytes: MAX_SIP_ARENA_BYTES + PKU_PAGE_SIZE,
            max_bytes: MAX_SIP_ARENA_BYTES,
        }
    );
    let mut ctrl = PkuDomainController::new();
    for i in 0..MAX_PKU_SIP_DOMAINS {
        let key = PkuKeyId::try_new((i + 1) as u8).expect("valid tenant key 1..=15");
        let base = 0x3000_0000u64 + (i as u64) * (MAX_SIP_ARENA_BYTES as u64);
        let span = SipArenaSpan::try_new(base, MAX_SIP_ARENA_BYTES).expect("valid 128 KiB span");
        ctrl.register_domain(i as u32, key, span, PkuAccessRights::ReadWrite)
            .expect("register up to 15 domains");
    }
    assert_eq!(
        ctrl.register_domain(
            99,
            PkuKeyId::try_new(1).expect("key 1"),
            SipArenaSpan::try_new(0x5000_0000, PKU_PAGE_SIZE).expect("valid span"),
            PkuAccessRights::ReadWrite,
        )
        .expect_err("16th domain must fail closed"),
        PkuSandboxError::KeyExhausted {
            max_domains: MAX_PKU_SIP_DOMAINS,
        }
    );
    ctrl.attenuate_rights(0, PkuAccessRights::ReadOnly)
        .expect("monotonic RW -> RO attenuation succeeds");
    assert_eq!(
        ctrl.attenuate_rights(0, PkuAccessRights::ReadWrite)
            .expect_err("non-monotonic RO -> RW escalation must fail closed"),
        PkuSandboxError::RightsEscalation {
            sip_id: 0,
            current: PkuAccessRights::ReadOnly,
            requested: PkuAccessRights::ReadWrite,
        }
    );

    // 2. Live AMD Zen 5 hardware PKU multi-tenant SIP benchmark + SEGV_PKUERR trap proofs.
    let receipt = run_live_pku_hardware_benchmark(
        &root,
        PKU_SIP_DOMAIN_COUNT,
        MAX_SIP_ARENA_BYTES,
        PKU_WRPKRU_SWITCHES,
    )
    .expect("live AMD Zen 5 hardware PKU wrpkru + SEGV_PKUERR benchmark must succeed");

    assert_eq!(receipt.schema, PKU_BENCH_SCHEMA);
    assert!(receipt.cpuid_pku);
    assert!(receipt.cpuid_ospke);
    assert_eq!(receipt.allocated_domains, PKU_SIP_DOMAIN_COUNT);
    assert_eq!(receipt.arena_bytes_per_sip, MAX_SIP_ARENA_BYTES);
    assert_eq!(receipt.wrpkru_switches, PKU_WRPKRU_SWITCHES);
    assert!(receipt.wrpkru_only_ns_per_switch > 0.0);
    assert!(receipt.switch_and_rw_ns_per_switch > 0.0);
    assert!(receipt.authorized_rw_verified);
    assert!(receipt.rdpkru_cross_check_verified);
    assert!(receipt.cross_tenant_read_trap_pkuerr);
    assert_eq!(receipt.cross_tenant_read_si_code, LINUX_SEGV_PKUERR);
    assert!(receipt.cross_tenant_write_trap_pkuerr);
    assert_eq!(receipt.cross_tenant_write_si_code, LINUX_SEGV_PKUERR);
    assert!(receipt.readonly_write_trap_pkuerr);
    assert_eq!(receipt.readonly_write_si_code, LINUX_SEGV_PKUERR);
    assert!(receipt.victim_memory_intact_after_trapped_write);
    assert_eq!(receipt.domains.len(), PKU_SIP_DOMAIN_COUNT);
    assert!(!receipt.residual_tcb_boundaries.is_empty());
    assert_eq!(receipt.receipt_blake3, receipt.compute_canonical_blake3());

    eprintln!(
        "[PKU_SIP_HW_BENCH] compiler={} cpuid_pku={} cpuid_ospke={} domains={} arena_bytes={} switches={} wrpkru_ns_per_switch={:.3} switch_and_rw_ns_per_switch={:.3} authorized_rw_ok={} rdpkru_match={} xtenant_read_pkuerr={}(code={},pkey={}) xtenant_write_pkuerr={}(code={},pkey={}) ro_write_pkuerr={}(code={},pkey={}) victim_intact={} git_commit={} receipt_blake3={}",
        receipt.compiler_used,
        receipt.cpuid_pku,
        receipt.cpuid_ospke,
        receipt.allocated_domains,
        receipt.arena_bytes_per_sip,
        receipt.wrpkru_switches,
        receipt.wrpkru_only_ns_per_switch,
        receipt.switch_and_rw_ns_per_switch,
        receipt.authorized_rw_verified,
        receipt.rdpkru_cross_check_verified,
        receipt.cross_tenant_read_trap_pkuerr,
        receipt.cross_tenant_read_si_code,
        receipt.cross_tenant_read_si_pkey,
        receipt.cross_tenant_write_trap_pkuerr,
        receipt.cross_tenant_write_si_code,
        receipt.cross_tenant_write_si_pkey,
        receipt.readonly_write_trap_pkuerr,
        receipt.readonly_write_si_code,
        receipt.readonly_write_si_pkey,
        receipt.victim_memory_intact_after_trapped_write,
        receipt.git_commit,
        receipt.receipt_blake3,
    );
}
