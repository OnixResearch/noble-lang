#![forbid(unsafe_code)]
//! Flagship Production Pure Noble MicroVM Benchmark & Fail-Closed Isolation Test
//! (`microvm_flagship_bench_test`).
//!
//! Verifies end-to-end:
//! 1. Builds the zero-C11 Pure Noble PVH ELF64 image (`noble-lower build-pure-noble-os`, which
//!    runs `noble_lower::pure_noble_os::build_pure_noble_os_image()` + `audit_pure_noble_os_pvh_elf`).
//! 2. Independently audits the image via Verus-verified
//!    `noble_pcc_core::pvh_pt_audit::audit_static_pvh_boot_image`.
//! 3. Fail-closed isolation controls BEFORE launching Cloud Hypervisor:
//!    - Control A: Corrupted ELF magic fails closed (`ElfHeaderInvalid(BadMagic)`).
//!    - Control B: Overlapping `p_paddr` on `PT_LOAD[1]` fails closed (`PvhPhysicalPlacementInvalid`).
//!    - Control C: W+X `PT_LOAD[0]` (`PF_R | PF_W | PF_X`) fails closed (`PtLoadGeometryInvalid(SegmentWxViolation)`).
//!    - Control D: Mapped hardware stack guard page (`0x0021_B000`, `P=1`) fails closed.
//!    - Control E: Truncated ELF fails closed (`UnexpectedElfSize`).
//! 4. Measures live headless Cloud Hypervisor cold-start boot-to-serial-ready latency across
//!    `N = 10` consecutive ephemeral serial-only microVM boots, verifying clean ACPI S5 poweroff
//!    (`exit 0`), ZERO orphan `cloud-hypervisor` processes, and exact receipt BLAKE3 binding.

use std::path::PathBuf;
use std::time::Duration;

use noble_execd::microvm_bench::{
    build_and_audit_pure_noble_os_image, probe_cloud_hypervisor, run_microvm_flagship_benchmark,
    verify_zero_orphan_pids, AuditedPureNoblePvhImage, MicroVmBenchError,
    EXPECTED_PURE_NOBLE_OS_BANNER, MICROVM_BENCH_SCHEMA, NOS3_EXPECTED_ELF_BYTES,
    NOS3_STACK_GUARD_VADDR, NOS3_VERIFIED_KERNEL_BYTES,
};
use noble_pcc_core::elf64_loader::{ElfCoreError, PF_R, PF_W, PF_X};
use noble_pcc_core::pvh_pt_audit::{BootError, PTE_PRESENT};

const BENCH_BOOT_COUNT: usize = 10;

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("tools/noble-execd has repo root 2 levels up")
        .to_path_buf()
}

#[test]
fn pure_noble_microvm_fail_closed_audit_and_10x_live_cloud_hypervisor_cold_start_benchmark() {
    let root = repo_root();

    // 1. Build & independently Verus-audit the zero-C11 Pure Noble PVH ELF64 image
    let audited = build_and_audit_pure_noble_os_image(&root)
        .expect("build and Verus-audit Pure Noble OS PVH ELF64 image");
    assert_eq!(audited.elf_bytes().len(), NOS3_EXPECTED_ELF_BYTES);
    assert_eq!(
        audited.verified_kernel_bytes_len(),
        NOS3_VERIFIED_KERNEL_BYTES
    );
    assert_eq!(audited.c_lines(), 0);
    assert_eq!(audited.clang_invocations(), 0);
    assert_eq!(audited.lld_invocations(), 0);
    assert!(audited.trampoline_bytes_len() < 512);
    assert_eq!(audited.boot_facts().pt_load_count, 2);
    assert_eq!(audited.boot_facts().exec_leaf_count, 12);
    assert!(audited.boot_facts().initial_embedded_mappings_only);

    // 2. Fail-closed security & isolation controls BEFORE launching Cloud Hypervisor
    // Control A: Corrupted ELF magic
    let mut bad_magic = audited.elf_bytes().to_vec();
    bad_magic[0] = 0x00;
    let err_magic = AuditedPureNoblePvhImage::audit_bytes(
        bad_magic,
        audited.trampoline_bytes_len(),
        0,
        0,
        0,
    )
    .expect_err("corrupted ELF magic MUST fail closed before VMM launch");
    assert_eq!(
        err_magic,
        MicroVmBenchError::PvhAuditFailed {
            error: BootError::ElfHeaderInvalid(ElfCoreError::BadMagic),
        }
    );

    // Control B: Overlapping `p_paddr` on PT_LOAD[1] (set p_paddr = 0x0020_0000 overlapping PT_LOAD[0])
    let mut overlap_paddr = audited.elf_bytes().to_vec();
    let ph1_paddr_off = 64 + 56 + 24;
    overlap_paddr[ph1_paddr_off..ph1_paddr_off + 8].copy_from_slice(&0x0020_0000u64.to_le_bytes());
    let err_overlap = AuditedPureNoblePvhImage::audit_bytes(
        overlap_paddr,
        audited.trampoline_bytes_len(),
        0,
        0,
        0,
    )
    .expect_err("overlapping PT_LOAD p_paddr MUST fail closed before VMM launch");
    assert!(
        matches!(
            err_overlap,
            MicroVmBenchError::PvhAuditFailed {
                error: BootError::PvhPhysicalPlacementInvalid(_),
            }
        ),
        "expected PvhPhysicalPlacementInvalid, got {err_overlap:?}"
    );

    // Control C: W+X violation on PT_LOAD[0] (`PF_R | PF_W | PF_X`)
    let mut wx_elf = audited.elf_bytes().to_vec();
    let ph0_flags_off = 64 + 4;
    wx_elf[ph0_flags_off..ph0_flags_off + 4]
        .copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes());
    let err_wx = AuditedPureNoblePvhImage::audit_bytes(
        wx_elf,
        audited.trampoline_bytes_len(),
        0,
        0,
        0,
    )
    .expect_err("W+X PT_LOAD MUST fail closed before VMM launch");
    assert_eq!(
        err_wx,
        MicroVmBenchError::PvhAuditFailed {
            error: BootError::PtLoadGeometryInvalid(ElfCoreError::SegmentWxViolation),
        }
    );

    // Control D: Mapped hardware stack guard page (0x0021_B000 with P=1)
    let mut mapped_guard = audited.elf_bytes().to_vec();
    // RW segment starts at file offset 0xD000; PT is page 3 (+0x3000); guard page is PTE 27 (+27*8)
    let guard_pte_off = 0xD000 + 3 * 4096 + 27 * 8;
    mapped_guard[guard_pte_off..guard_pte_off + 8]
        .copy_from_slice(&(NOS3_STACK_GUARD_VADDR | PTE_PRESENT).to_le_bytes());
    let err_guard = AuditedPureNoblePvhImage::audit_bytes(
        mapped_guard,
        audited.trampoline_bytes_len(),
        0,
        0,
        0,
    )
    .expect_err("present stack guard page MUST fail closed before VMM launch");
    assert!(
        matches!(err_guard, MicroVmBenchError::PvhAuditFailed { error: _ }),
        "expected PvhAuditFailed on mapped guard page, got {err_guard:?}"
    );

    // Control E: Truncated ELF fails closed
    let truncated = audited.elf_bytes()[..4096].to_vec();
    let err_trunc = AuditedPureNoblePvhImage::audit_bytes(
        truncated,
        audited.trampoline_bytes_len(),
        0,
        0,
        0,
    )
    .expect_err("truncated ELF MUST fail closed before VMM launch");
    assert_eq!(
        err_trunc,
        MicroVmBenchError::UnexpectedElfSize {
            got: 4096,
            expected: NOS3_EXPECTED_ELF_BYTES,
        }
    );

    // 3. Live headless Cloud Hypervisor 10x consecutive cold-start latency benchmark
    let chv_bin = probe_cloud_hypervisor()
        .expect("cloud-hypervisor binary must be available for live flagship microVM benchmark");
    let receipt = run_microvm_flagship_benchmark(
        &root,
        &audited,
        BENCH_BOOT_COUNT,
        Duration::from_secs(5),
    )
    .expect("10x consecutive ephemeral Cloud Hypervisor microVM boots must succeed");

    assert_eq!(receipt.schema, MICROVM_BENCH_SCHEMA);
    assert_eq!(receipt.boot_count, BENCH_BOOT_COUNT);
    assert_eq!(receipt.clean_exits, BENCH_BOOT_COUNT);
    assert_eq!(receipt.samples.len(), BENCH_BOOT_COUNT);
    assert_eq!(receipt.elf_bytes_len, NOS3_EXPECTED_ELF_BYTES);
    assert_eq!(receipt.elf_blake3, audited.elf_blake3());
    assert_eq!(receipt.verified_kernel_bytes_len, NOS3_VERIFIED_KERNEL_BYTES);
    assert_eq!(receipt.boot_banner, EXPECTED_PURE_NOBLE_OS_BANNER);
    assert!(!receipt.residual_tcb_boundaries.is_empty());
    assert!(receipt.min_ms > 0.0 && receipt.min_ms <= receipt.p50_ms);
    assert!(receipt.p50_ms <= receipt.p95_ms && receipt.p95_ms <= receipt.max_ms);
    assert_eq!(receipt.receipt_blake3, receipt.compute_canonical_blake3());

    // 4. Verify ZERO orphan cloud-hypervisor processes remain from our ephemeral boots
    let pids: Vec<u32> = receipt.samples.iter().map(|s| s.pid).collect();
    verify_zero_orphan_pids(&pids).expect("zero orphan cloud-hypervisor processes may remain");

    eprintln!(
        "[MICROVM_FLAGSHIP_BENCH] vmm=\"{}\" bin={} boots={} clean_exits={}/{} min_ms={:.3} p50_ms={:.3} p95_ms={:.3} max_ms={:.3} lifecycle_p50_ms={:.3} lifecycle_max_ms={:.3} elf_bytes={} verified_kernel_bytes={} trampoline_bytes={} elf_blake3={} git_commit={} receipt_blake3={} fail_closed_controls=5/5 orphan_pids=0",
        receipt.vmm_binary_version,
        chv_bin.display(),
        receipt.boot_count,
        receipt.clean_exits,
        receipt.boot_count,
        receipt.min_ms,
        receipt.p50_ms,
        receipt.p95_ms,
        receipt.max_ms,
        receipt.lifecycle_p50_ms,
        receipt.lifecycle_max_ms,
        receipt.elf_bytes_len,
        receipt.verified_kernel_bytes_len,
        receipt.trampoline_bytes_len,
        receipt.elf_blake3,
        receipt.git_commit,
        receipt.receipt_blake3,
    );
}
