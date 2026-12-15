#![forbid(unsafe_code)]
//! Public Pure Noble OS image builders and CLI entrypoints.

use std::path::Path;

use noble_ssa::nssa_call_ir::CallError;

use super::asm_bridge::{assemble_nos4_trampoline, assemble_pvh_trampoline};
use super::asm_nos::{
    assemble_nos10_trampoline, assemble_nos7_trampoline, build_nos10_config_page,
    build_nos7_config_page,
};
use super::asm_r5_hw::{assemble_r5_hw_trampoline, build_r5_hw_config_page};
use super::elf_layout::*;
use super::layout::*;
use super::uefi_pe::{assemble_uefi_efi_main, audit_uefi_pe32_plus, emit_uefi_pe32_plus};
use super::{
    BuildPureNobleOsArgs, CompiledPureNobleOsImage, PureNobleOsBuildReceipt,
};

// ============================================================================
// 5. Public Entrypoints
// ============================================================================

/// Compile all 8 verified Pure Noble OS kernels and assemble the complete zero-C11,
/// zero-Clang, zero-`ld.lld` PVH ELF64 image in memory (NOS-3 backwards-compatible mode).
pub fn build_pure_noble_os_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, callees) =
        compile_pure_os_kernel_bytes()?;
    let trampoline_bytes = assemble_pvh_trampoline()?;
    let elf_bytes = emit_pvh_elf64(&trampoline_bytes, &verified_kernel_bytes)?;
    audit_pure_noble_os_pvh_elf(&elf_bytes, &verified_kernel_bytes)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: None,
        blk_ring_kernel_bytes: None,
        blake3_auth_kernel_bytes: None,
        cap_policy_kernel_bytes: None,
        smp_sched_kernel_bytes: None,
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        boot_rx_self_verify_enabled: false,
        crypto_mesh_auth_enabled: false,
        noble_core_policy_enabled: false,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: false,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: 0,
        callees,
    })
}

/// Compile all 10 verified Pure Noble OS kernels (`48,444 B` Lean-proved machine code) and assemble
/// the NOS-4 zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64 image with 64-bit IDT + VirtIO-blk
/// persistent CAFS + VirtIO-net UDP `4242` `NMSH v1` live mesh.
pub fn build_pure_noble_os_virtio_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let (net_frame_bytes, net_summary, blk_ring_bytes, blk_summary) = compile_nos4_extra_kernels()?;
    callees.push(net_summary);
    callees.push(blk_summary);

    let (trampoline_bytes, idt_stubs_off) = assemble_nos4_trampoline()?;
    let elf_bytes = emit_nos4_pvh_elf64(
        &trampoline_bytes,
        &verified_kernel_bytes,
        &net_frame_bytes,
        &blk_ring_bytes,
        idt_stubs_off,
    )?;
    audit_nos4_pvh_elf(
        &elf_bytes,
        &verified_kernel_bytes,
        &net_frame_bytes,
        &blk_ring_bytes,
        idt_stubs_off,
    )?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: Some(net_frame_bytes),
        blk_ring_kernel_bytes: Some(blk_ring_bytes),
        blake3_auth_kernel_bytes: None,
        cap_policy_kernel_bytes: None,
        smp_sched_kernel_bytes: None,
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: true,
        virtio_net_mesh_enabled: true,
        boot_rx_self_verify_enabled: false,
        crypto_mesh_auth_enabled: false,
        noble_core_policy_enabled: false,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: false,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: NOS4_IDT_VECTORS,
        callees,
    })
}

/// Compile all 13 verified Pure Noble OS kernels (`62,988 B` Lean-proved machine code, `> 94%`
/// verified executable code) and assemble the NOS-7 zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64
/// image with Boot RX self-hash, authenticated UDP `4242` mesh (`os_blake3_auth_exec`), `Noble Core`
/// firewall (`os_cap_policy_exec`), strict W^X Code-Over-Wire execution, and 4-core SMP scheduler
/// (`os_smp_sched_exec`).
pub fn build_pure_noble_os_nos7_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let (net_frame_bytes, net_summary, blk_ring_bytes, blk_summary) = compile_nos4_extra_kernels()?;
    let nos7_extra = compile_nos7_extra_kernels()?;
    callees.push(net_summary);
    callees.push(blk_summary);
    callees.push(nos7_extra.blake3_auth_summary);
    callees.push(nos7_extra.cap_policy_summary);
    callees.push(nos7_extra.smp_sched_summary);

    let (cfg_page, strs) = build_nos7_config_page(&verified_kernel_bytes)?;
    let (trampoline_bytes, idt_stubs_off) = assemble_nos7_trampoline(&strs)?;
    let payloads = Nos7ElfPayloads {
        trampoline: &trampoline_bytes,
        verified_kernel: &verified_kernel_bytes,
        net_frame_kernel: &net_frame_bytes,
        blk_ring_kernel: &blk_ring_bytes,
        blake3_auth_kernel: &nos7_extra.blake3_auth,
        cap_policy_kernel: &nos7_extra.cap_policy,
        smp_sched_kernel: &nos7_extra.smp_sched,
        cfg_page: &cfg_page,
        idt_stubs_off,
    };
    let elf_bytes = emit_nos7_pvh_elf64(&payloads)?;
    audit_nos7_pvh_elf(&elf_bytes, &payloads)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: Some(net_frame_bytes),
        blk_ring_kernel_bytes: Some(blk_ring_bytes),
        blake3_auth_kernel_bytes: Some(nos7_extra.blake3_auth),
        cap_policy_kernel_bytes: Some(nos7_extra.cap_policy),
        smp_sched_kernel_bytes: Some(nos7_extra.smp_sched),
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: true,
        virtio_net_mesh_enabled: true,
        boot_rx_self_verify_enabled: true,
        crypto_mesh_auth_enabled: true,
        noble_core_policy_enabled: true,
        code_over_wire_wx_enabled: true,
        smp_sched_enabled: true,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: NOS4_IDT_VECTORS,
        callees,
    })
}

/// Compile all 16 verified Pure Noble OS kernels (`75,205 B` Lean-proved machine code) and assemble
/// the NOS-10 zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64 image with Boot RX self-hash, 4-core SMP,
/// live ChaCha20-AEAD (`aead`), live Merkle-Tree CoW CAFS (`merkle`), and live Multi-ISA Gossip (`gossip`).
pub fn build_pure_noble_os_nos10_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let (net_frame_bytes, net_summary, blk_ring_bytes, blk_summary) = compile_nos4_extra_kernels()?;
    let nos7_extra = compile_nos7_extra_kernels()?;
    let nos10_extra = compile_nos10_extra_kernels()?;
    callees.push(net_summary);
    callees.push(blk_summary);
    callees.push(nos7_extra.blake3_auth_summary);
    callees.push(nos7_extra.cap_policy_summary);
    callees.push(nos7_extra.smp_sched_summary);
    callees.push(nos10_extra.aead_chacha_summary);
    callees.push(nos10_extra.merkle_cafs_summary);
    callees.push(nos10_extra.gossip_peer_summary);

    let (cfg_page, strs) = build_nos10_config_page(&verified_kernel_bytes)?;
    let (trampoline_bytes, idt_stubs_off) = assemble_nos10_trampoline(&strs)?;
    let payloads = Nos10ElfPayloads {
        trampoline: &trampoline_bytes,
        verified_kernel: &verified_kernel_bytes,
        net_frame_kernel: &net_frame_bytes,
        blk_ring_kernel: &blk_ring_bytes,
        blake3_auth_kernel: &nos7_extra.blake3_auth,
        cap_policy_kernel: &nos7_extra.cap_policy,
        smp_sched_kernel: &nos7_extra.smp_sched,
        aead_chacha_kernel: &nos10_extra.aead_chacha,
        merkle_cafs_kernel: &nos10_extra.merkle_cafs,
        gossip_peer_kernel: &nos10_extra.gossip_peer,
        cfg_page: &cfg_page,
        idt_stubs_off,
    };
    let elf_bytes = emit_nos10_pvh_elf64(&payloads)?;
    audit_nos10_pvh_elf(&elf_bytes, &payloads)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: Some(net_frame_bytes),
        blk_ring_kernel_bytes: Some(blk_ring_bytes),
        blake3_auth_kernel_bytes: Some(nos7_extra.blake3_auth),
        cap_policy_kernel_bytes: Some(nos7_extra.cap_policy),
        smp_sched_kernel_bytes: Some(nos7_extra.smp_sched),
        aead_chacha_kernel_bytes: Some(nos10_extra.aead_chacha),
        merkle_cafs_kernel_bytes: Some(nos10_extra.merkle_cafs),
        gossip_peer_kernel_bytes: Some(nos10_extra.gossip_peer),
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        boot_rx_self_verify_enabled: true,
        crypto_mesh_auth_enabled: true,
        noble_core_policy_enabled: true,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: true,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: NOS4_IDT_VECTORS,
        callees,
    })
}

/// Compile all 11 verified Pure Noble OS kernels (`52,610 B` Lean-proved machine code) and assemble
/// the Round 5 Track 3 (`--r5-hw`) zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64 image with:
/// - In-guest BLAKE3 RX self-check (`os_blake3_auth_exec`)
/// - Real PCIe NVMe BAR0 MMIO driver + DMA ownership guard (`os_nvme_queue_exec`)
/// - Real Bochs/QEMU VGA 640x480x32bpp LFB compositor (`os_gpu_compositor_exec`)
/// - Real PIT/PIC hardware timer IRQ0 preemption (`IDT 0x20`, `IRQ0_TICKS`)
pub fn build_pure_noble_os_r5_hw_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let r5_extra = compile_r5_hw_extra_kernels()?;
    callees.push(r5_extra.blake3_auth_summary);
    callees.push(r5_extra.nvme_queue_summary);
    callees.push(r5_extra.gpu_compositor_summary);

    let (cfg_page, strs) = build_r5_hw_config_page(&verified_kernel_bytes)?;
    let (trampoline_bytes, idt_stubs_off, irq0_off, irq_spurious_off) =
        assemble_r5_hw_trampoline(&strs)?;
    let payloads = R5HwElfPayloads {
        trampoline: &trampoline_bytes,
        verified_kernel: &verified_kernel_bytes,
        blake3_auth_kernel: &r5_extra.blake3_auth,
        nvme_queue_kernel: &r5_extra.nvme_queue,
        gpu_compositor_kernel: &r5_extra.gpu_compositor,
        cfg_page: &cfg_page,
        idt_stubs_off,
        irq0_off,
        irq_spurious_off,
    };
    let elf_bytes = emit_r5_hw_pvh_elf64(&payloads)?;
    audit_r5_hw_pvh_elf(&elf_bytes, &payloads)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: None,
        blk_ring_kernel_bytes: None,
        blake3_auth_kernel_bytes: Some(r5_extra.blake3_auth),
        cap_policy_kernel_bytes: None,
        smp_sched_kernel_bytes: None,
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: Some(r5_extra.nvme_queue),
        gpu_compositor_kernel_bytes: Some(r5_extra.gpu_compositor),
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        boot_rx_self_verify_enabled: true,
        crypto_mesh_auth_enabled: false,
        noble_core_policy_enabled: false,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: false,
        nvme_driver_enabled: true,
        gpu_framebuffer_enabled: true,
        timer_irq_preemption_enabled: true,
        idt_vectors: R5_IDT_VECTORS,
        callees,
    })
}

/// Compile the 8-kernel (`41,219 B`) Pure Noble OS kernel and emit a spec-valid, strict W^X
/// x86-64 UEFI PE32+ executable (`*.efi`) directly in pure Rust (0 C11, 0 Clang, 0 `lld-link`).
pub fn build_pure_noble_os_uefi_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, callees) =
        compile_pure_os_kernel_bytes()?;
    let efi_main = assemble_uefi_efi_main()?;
    let pe_bytes = emit_uefi_pe32_plus(&efi_main, &verified_kernel_bytes)?;
    audit_uefi_pe32_plus(&pe_bytes, &verified_kernel_bytes)?;
    let elf_blake3 = blake3::hash(&pe_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes: pe_bytes,
        trampoline_bytes: efi_main,
        verified_kernel_bytes,
        net_frame_kernel_bytes: None,
        blk_ring_kernel_bytes: None,
        blake3_auth_kernel_bytes: None,
        cap_policy_kernel_bytes: None,
        smp_sched_kernel_bytes: None,
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        boot_rx_self_verify_enabled: false,
        crypto_mesh_auth_enabled: false,
        noble_core_policy_enabled: false,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: false,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: 0,
        callees,
    })
}

pub(super) fn write_image_and_receipt(
    args: &BuildPureNobleOsArgs,
    img: CompiledPureNobleOsImage,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    if let Some(parent) = args.output_path.parent() {
        if !parent.as_os_str().is_empty() && parent != Path::new(".") {
            std::fs::create_dir_all(parent).map_err(|e| {
                CallError::new(
                    "E_PURE_OS_IO",
                    format!("failed creating parent dir {}: {e}", parent.display()),
                )
            })?;
        }
    }
    std::fs::write(&args.output_path, &img.elf_bytes).map_err(|e| {
        CallError::new(
            "E_PURE_OS_IO",
            format!(
                "failed writing Pure Noble OS image to {}: {e}",
                args.output_path.display()
            ),
        )
    })?;

    let tramp_len = img.trampoline_bytes.len();
    let extra_len = img.net_frame_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.blk_ring_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.blake3_auth_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.cap_policy_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.smp_sched_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.aead_chacha_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.merkle_cafs_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.gossip_peer_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.nvme_queue_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.gpu_compositor_kernel_bytes.as_ref().map_or(0, Vec::len);
    let verified_total_len = img.verified_kernel_bytes.len() + extra_len;
    let total_code = (tramp_len + verified_total_len) as f64;
    let verified_code_pct = (((verified_total_len as f64) / total_code) * 100_000.0).round() / 1000.0;

    Ok(PureNobleOsBuildReceipt {
        status: "ok".to_string(),
        built: true,
        output_path: args.output_path.display().to_string(),
        c_lines: 0,
        clang_invocations: 0,
        lld_invocations: 0,
        trampoline_bytes: tramp_len,
        verified_noble_os_bytes: verified_total_len,
        verified_code_pct,
        verified_kernels_count: img.callees.len() + 1,
        raw_linked_text_blake3: img.raw_linked_text_blake3,
        linked_text_blake3: img.linked_text_blake3,
        elf_size_bytes: img.elf_bytes.len(),
        elf_blake3: img.elf_blake3,
        pvh_phys32_entry_hex: format!("0x{RX_LOAD_VADDR:08x}"),
        kernel_entry_vaddr_hex: format!("0x{KERNEL_TEXT_VADDR:08x}"),
        wx_enforced: true,
        zero_wx_segments: true,
        stack_guard_unmapped: true,
        virtio_blk_driver_enabled: img.virtio_blk_driver_enabled,
        virtio_net_mesh_enabled: img.virtio_net_mesh_enabled,
        boot_rx_self_verify_enabled: img.boot_rx_self_verify_enabled,
        crypto_mesh_auth_enabled: img.crypto_mesh_auth_enabled,
        noble_core_policy_enabled: img.noble_core_policy_enabled,
        code_over_wire_wx_enabled: img.code_over_wire_wx_enabled,
        smp_sched_enabled: img.smp_sched_enabled,
        nvme_driver_enabled: img.nvme_driver_enabled,
        gpu_framebuffer_enabled: img.gpu_framebuffer_enabled,
        timer_irq_preemption_enabled: img.timer_irq_preemption_enabled,
        idt_vectors: img.idt_vectors,
        callees: img.callees,
    })
}

/// Build and write the standalone Pure Noble OS PVH ELF64 binary to disk (`enable_virtio = false`
/// for NOS-3 8-kernel mode, `enable_virtio = true` for NOS-4 10-kernel VirtIO + IDT mode).
pub fn run_build_pure_noble_os_with_virtio(
    args: &BuildPureNobleOsArgs,
    enable_virtio: bool,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = if enable_virtio {
        build_pure_noble_os_virtio_image()?
    } else {
        build_pure_noble_os_image()?
    };
    write_image_and_receipt(args, img)
}

/// Build and write the standalone NOS-7 13-kernel (`62,988 B`) Pure Noble OS PVH ELF64 binary to disk.
pub fn run_build_pure_noble_os_nos7(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = build_pure_noble_os_nos7_image()?;
    write_image_and_receipt(args, img)
}

/// Build and write the standalone NOS-10 16-kernel (`75,205 B`) Pure Noble OS PVH ELF64 binary to disk.
pub fn run_build_pure_noble_os_nos10(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = build_pure_noble_os_nos10_image()?;
    write_image_and_receipt(args, img)
}

/// Build and write the standalone zero-C11 Bare-Metal UEFI PE32+ (`*.efi`) image to disk.
pub fn run_build_pure_noble_os_uefi(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = build_pure_noble_os_uefi_image()?;
    write_image_and_receipt(args, img)
}

/// Build and write the standalone Round 5 Track 3 (`--r5-hw`) 11-kernel (`52,610 B`) Pure Noble OS
/// PVH ELF64 image with real PCIe NVMe + Bochs VGA 640x480x32bpp LFB + PIT/PIC IRQ0 preemption.
pub fn run_build_pure_noble_os_r5_hw(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = build_pure_noble_os_r5_hw_image()?;
    write_image_and_receipt(args, img)
}

/// Build and write the standalone Pure Noble OS image to disk and return a structured receipt.
/// - `--r5-hw`: 11-kernel (`52,610 B`) Round 5 Track 3 real PCIe NVMe + Bochs VGA LFB + PIT/PIC IRQ0 PVH image.
/// - `--uefi`: Zero-C11 Bare-Metal x86-64 UEFI PE32+ (`*.efi`) image embedding `41,219 B` `os_pure_kernel_step`.
/// - `--nos10`: 16-kernel (`75,205 B`) NOS-10 Boot RX + 4-Core SMP + Live AEAD + Merkle CoW + Gossip PVH image.
/// - `--nos7`: 13-kernel (`62,988 B`) NOS-7 Boot RX Self-Hash + Crypto Mesh Auth + Noble Core Firewall
///   + Strict W^X Code-Over-Wire + 4-Core SMP PVH image.
/// - `--virtio` / `--nos4`: 10-kernel (`48,444 B`) NOS-4 VirtIO-blk + VirtIO-net + IDT PVH image.
/// - default: 8-kernel (`41,219 B`, `< 512 B` trampoline) NOS-3 PVH image (100% backwards-compatible).
pub fn run_build_pure_noble_os(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    if std::env::args().any(|a| a == "--r5-hw") {
        return run_build_pure_noble_os_r5_hw(args);
    }
    if std::env::args().any(|a| a == "--uefi") {
        return run_build_pure_noble_os_uefi(args);
    }
    if std::env::args().any(|a| a == "--nos10") {
        return run_build_pure_noble_os_nos10(args);
    }
    if std::env::args().any(|a| a == "--nos7") {
        return run_build_pure_noble_os_nos7(args);
    }
    let enable_virtio = std::env::args().any(|a| a == "--virtio" || a == "--nos4");
    run_build_pure_noble_os_with_virtio(args, enable_virtio)
}

