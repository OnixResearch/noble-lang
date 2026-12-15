#![forbid(unsafe_code)]
use super::asm_bridge::*;
use super::asm_nos::*;
use super::asm_r5_hw::*;
use super::composed_root::*;
use super::elf_layout::*;
use super::layout::*;
use super::os_images::*;
use super::r5_composed::*;
use super::uefi_pe::*;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, CodeBodySubrange, SwLinkCalleeInput, SwLinkInputTable,
    UntrustedSwLinkSpec,
};
use crate::store_world_emit::compile_store_world_ssa_to_linked_elf;
use super::*;

fn count_call_targets(code: &[u8], target_vaddr: u64) -> usize {
    let mut count = 0usize;
    for idx in 0..code.len().saturating_sub(5) {
        if code[idx] == 0xe8 {
            let rel = i32::from_le_bytes([
                code[idx + 1],
                code[idx + 2],
                code[idx + 3],
                code[idx + 4],
            ]);
            let target = ((RX_LOAD_VADDR + (idx + 5) as u64) as i64) + i64::from(rel);
            if target == target_vaddr as i64 {
                count += 1;
            }
        }
    }
    count
}

#[test]
fn trampoline_assembles_under_512_bytes_with_valid_entry_and_calls() {
    let code = assemble_pvh_trampoline().expect("trampoline must assemble cleanly");
    assert!(
        code.len() <= MAX_TRAMPOLINE_BYTES,
        "trampoline {} B exceeds 511 B budget",
        code.len()
    );
    // Starts with cli; cld
    assert_eq!(&code[0..2], &[0xfa, 0xfc]);
    // Ends with ret (drain_tx helper)
    assert_eq!(*code.last().expect("non-empty"), 0xc3);

    // Verify exact two `call 0x0020_1000` sites point precisely to KERNEL_TEXT_VADDR
    let kernel_call_sites = count_call_targets(&code, KERNEL_TEXT_VADDR);
    assert_eq!(
        kernel_call_sites, 2,
        "expected exactly 2 calls to os_pure_kernel_step (BOOT_INIT + SHELL_STEP)"
    );
}

#[test]
fn builds_and_audits_zero_c_pure_noble_os_pvh_elf() {
    let img = build_pure_noble_os_image().expect("pure Noble OS image build must succeed");
    assert_eq!(img.verified_kernel_bytes.len(), EXPECTED_PURE_OS_KERNEL_LEN);
    assert_eq!(
        img.raw_linked_text_blake3,
        EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
    );
    assert_eq!(img.callees.len(), 7);
    assert_eq!(img.elf_bytes.len(), PURE_OS_ELF_TOTAL_BYTES);
    assert!(img.trampoline_bytes.len() <= MAX_TRAMPOLINE_BYTES);

    // Negative control 1: tampering 1 byte in PT_LOAD[0] kernel payload fails audit
    let mut tampered_payload = img.elf_bytes.clone();
    tampered_payload[RX_LOAD_FILE_OFFSET as usize + KERNEL_TEXT_OFFSET_IN_RX] ^= 0x01;
    let err = audit_pure_noble_os_pvh_elf(&tampered_payload, &img.verified_kernel_bytes)
        .expect_err("tampered kernel payload must fail audit");
    assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

    // Negative control 2: setting W+X on PT_LOAD[0] fails audit
    let mut wx_elf = img.elf_bytes.clone();
    write_u32_le(&mut wx_elf, 64 + 4, PF_R | PF_W | PF_X);
    let err = audit_pure_noble_os_pvh_elf(&wx_elf, &img.verified_kernel_bytes)
        .expect_err("W+X PT_LOAD must fail audit");
    assert_eq!(err.code, "E_PURE_OS_WX_VIOLATION");

    // Negative control 3: mapping stack guard page 0x0021B000 fails audit
    let mut bad_guard = img.elf_bytes.clone();
    let guard_pte_off = RW_LOAD_FILE_OFFSET as usize + 3 * PAGE_SIZE + 27 * 8;
    write_u64_le(&mut bad_guard, guard_pte_off, STACK_GUARD_VADDR | PTE_PRESENT);
    let err = audit_pure_noble_os_pvh_elf(&bad_guard, &img.verified_kernel_bytes)
        .expect_err("present stack guard page must fail audit");
    assert_eq!(err.code, "E_PURE_OS_GUARD_PAGE");
}

#[test]
fn builds_and_audits_nos4_virtio_mesh_pure_noble_os_pvh_elf() {
    let img =
        build_pure_noble_os_virtio_image().expect("NOS-4 VirtIO Pure Noble OS build must pass");
    let nf = img
        .net_frame_kernel_bytes
        .as_ref()
        .expect("os_net_frame bytes present");
    let br = img
        .blk_ring_kernel_bytes
        .as_ref()
        .expect("os_virtio_blk_ring bytes present");

    let verified_total = img.verified_kernel_bytes.len() + nf.len() + br.len();
    assert_eq!(verified_total, EXPECTED_NOS4_VERIFIED_BYTES);
    assert_eq!(img.callees.len() + 1, 10);
    assert!(img.virtio_blk_driver_enabled);
    assert!(img.virtio_net_mesh_enabled);
    assert_eq!(img.idt_vectors, 32);
    assert!(
        img.trampoline_bytes.len() <= MAX_NOS4_TRAMPOLINE_BYTES,
        "NOS-4 trampoline {} B exceeds {} B budget",
        img.trampoline_bytes.len(),
        MAX_NOS4_TRAMPOLINE_BYTES
    );
    let verified_pct =
        (verified_total as f64) / ((verified_total + img.trampoline_bytes.len()) as f64) * 100.0;
    assert!(
        verified_pct > 95.0,
        "NOS-4 verified code ratio {verified_pct:.3}% must exceed 95%"
    );

    // Verify call sites to all 3 Lean-proved kernel entrypoints
    assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 4);
    assert!(count_call_targets(&img.trampoline_bytes, NOS4_NET_FRAME_VADDR) >= 2);
    assert!(count_call_targets(&img.trampoline_bytes, NOS4_BLK_RING_VADDR) >= 2);

    let (_, idt_stubs_off) = assemble_nos4_trampoline().expect("reassemble");

    // Negative control 1: tampering 1 byte in os_net_frame payload fails audit
    let mut tampered_nf = img.elf_bytes.clone();
    tampered_nf[RX_LOAD_FILE_OFFSET as usize + NOS4_NET_FRAME_OFFSET_IN_RX] ^= 0x01;
    let err = audit_nos4_pvh_elf(&tampered_nf, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
        .expect_err("tampered os_net_frame must fail audit");
    assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

    // Negative control 2: tampering 1 byte in os_virtio_blk_ring payload fails audit
    let mut tampered_br = img.elf_bytes.clone();
    tampered_br[RX_LOAD_FILE_OFFSET as usize + NOS4_BLK_RING_OFFSET_IN_RX] ^= 0x01;
    let err = audit_nos4_pvh_elf(&tampered_br, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
        .expect_err("tampered os_virtio_blk_ring must fail audit");
    assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

    // Negative control 3: corrupting an IDT gate fails audit
    let mut bad_idt = img.elf_bytes.clone();
    let idt_gate_off = NOS4_RW_LOAD_FILE_OFFSET as usize + 4 * PAGE_SIZE + 0x100 + 13 * 16;
    bad_idt[idt_gate_off + 5] = 0x00; // clear Present bit on #GP gate
    let err = audit_nos4_pvh_elf(&bad_idt, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
        .expect_err("corrupted IDT gate must fail audit");
    assert_eq!(err.code, "E_PURE_OS_IDT_AUDIT");
}

#[test]
fn builds_and_audits_nos7_crypto_cow_smp_pure_noble_os_pvh_elf() {
    let img =
        build_pure_noble_os_nos7_image().expect("NOS-7 Pure Noble OS build must succeed");
    let nf = img.net_frame_kernel_bytes.as_ref().expect("os_net_frame");
    let br = img.blk_ring_kernel_bytes.as_ref().expect("os_virtio_blk_ring");
    let auth = img.blake3_auth_kernel_bytes.as_ref().expect("os_blake3_auth");
    let pol = img.cap_policy_kernel_bytes.as_ref().expect("os_cap_policy");
    let smp = img.smp_sched_kernel_bytes.as_ref().expect("os_smp_sched");

    let verified_total =
        img.verified_kernel_bytes.len() + nf.len() + br.len() + auth.len() + pol.len() + smp.len();
    assert_eq!(verified_total, EXPECTED_NOS7_VERIFIED_BYTES);
    assert_eq!(verified_total, 62_988);
    assert_eq!(img.callees.len() + 1, 13);
    assert!(img.boot_rx_self_verify_enabled);
    assert!(img.crypto_mesh_auth_enabled);
    assert!(img.noble_core_policy_enabled);
    assert!(img.code_over_wire_wx_enabled);
    assert!(img.smp_sched_enabled);
    assert!(
        img.trampoline_bytes.len() <= MAX_NOS7_TRAMPOLINE_BYTES,
        "NOS-7 trampoline {} B exceeds {} B budget",
        img.trampoline_bytes.len(),
        MAX_NOS7_TRAMPOLINE_BYTES
    );
    let verified_pct =
        (verified_total as f64) / ((verified_total + img.trampoline_bytes.len()) as f64) * 100.0;
    assert!(
        verified_pct > 94.0,
        "NOS-7 verified code ratio {verified_pct:.3}% must exceed 94%"
    );

    // Verify call sites to all 6 Lean-proved kernel entrypoints
    assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 3);
    assert!(count_call_targets(&img.trampoline_bytes, NOS4_NET_FRAME_VADDR) >= 2);
    assert!(count_call_targets(&img.trampoline_bytes, NOS4_BLK_RING_VADDR) >= 2);
    assert!(count_call_targets(&img.trampoline_bytes, NOS7_BLAKE3_AUTH_VADDR) >= 4);
    assert!(count_call_targets(&img.trampoline_bytes, NOS7_CAP_POLICY_VADDR) >= 2);
    assert!(count_call_targets(&img.trampoline_bytes, NOS7_SMP_SCHED_CODE_VADDR) >= 3);

    // Verify unseen capsule machine code is NOT anywhere in PT_LOAD[0]
    let rx_off = RX_LOAD_FILE_OFFSET as usize;
    let rx_slice = &img.elf_bytes[rx_off..rx_off + NOS7_RX_LOAD_SIZE];
    assert!(
        !rx_slice
            .windows(9)
            .any(|w| w == &NOS7_UNSEEN_CAPSULE_CODE[..9]),
        "unseen Code-Over-Wire capsule bytes must not exist in PT_LOAD[0]"
    );

    // Verify Code-Over-Wire staging page (page 62) starts strictly RW+NX (never W+X!)
    let pt_off = NOS7_RW_LOAD_FILE_OFFSET as usize + 3 * PAGE_SIZE;
    let stage_pte = read_u64_le(&img.elf_bytes, pt_off + NOS7_CODE_STAGE_PAGE_IDX * 8)
        .expect("read stage PTE");
    assert_eq!(
        stage_pte,
        NOS7_CODE_STAGE_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX
    );

    // Negative controls: tampering any of the 3 new Lean-proved kernels fails audit
    let (cfg_page, strs) =
        build_nos7_config_page(&img.verified_kernel_bytes).expect("cfg page");
    let (_, idt_stubs_off) = assemble_nos7_trampoline(&strs).expect("reassemble");
    let payloads = Nos7ElfPayloads {
        trampoline: &img.trampoline_bytes,
        verified_kernel: &img.verified_kernel_bytes,
        net_frame_kernel: nf,
        blk_ring_kernel: br,
        blake3_auth_kernel: auth,
        cap_policy_kernel: pol,
        smp_sched_kernel: smp,
        cfg_page: &cfg_page,
        idt_stubs_off,
    };
    for off in [
        NOS7_BLAKE3_AUTH_OFFSET_IN_RX,
        NOS7_CAP_POLICY_OFFSET_IN_RX,
        NOS7_SMP_SCHED_CODE_OFFSET_IN_RX,
    ] {
        let mut tampered = img.elf_bytes.clone();
        tampered[rx_off + off] ^= 0x01;
        let err = audit_nos7_pvh_elf(&tampered, &payloads)
            .expect_err("tampered NOS-7 kernel must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");
    }
}

#[test]
fn builds_and_audits_nos10_16kernel_pure_noble_os_pvh_elf() {
    let img =
        build_pure_noble_os_nos10_image().expect("NOS-10 Pure Noble OS build must succeed");
    let nf = img.net_frame_kernel_bytes.as_ref().expect("os_net_frame");
    let br = img.blk_ring_kernel_bytes.as_ref().expect("os_virtio_blk_ring");
    let auth = img.blake3_auth_kernel_bytes.as_ref().expect("os_blake3_auth");
    let pol = img.cap_policy_kernel_bytes.as_ref().expect("os_cap_policy");
    let smp = img.smp_sched_kernel_bytes.as_ref().expect("os_smp_sched");
    let aead = img.aead_chacha_kernel_bytes.as_ref().expect("os_aead_chacha");
    let merkle = img.merkle_cafs_kernel_bytes.as_ref().expect("os_merkle_cafs");
    let gossip = img.gossip_peer_kernel_bytes.as_ref().expect("os_gossip_peer");

    let verified_total = img.verified_kernel_bytes.len()
        + nf.len()
        + br.len()
        + auth.len()
        + pol.len()
        + smp.len()
        + aead.len()
        + merkle.len()
        + gossip.len();
    assert_eq!(verified_total, EXPECTED_NOS10_VERIFIED_BYTES);
    assert_eq!(verified_total, 75_205);
    assert_eq!(img.callees.len() + 1, 16);
    assert!(img.boot_rx_self_verify_enabled);
    assert!(img.smp_sched_enabled);
    assert!(
        img.trampoline_bytes.len() <= MAX_NOS7_TRAMPOLINE_BYTES,
        "NOS-10 trampoline {} B exceeds {} B budget",
        img.trampoline_bytes.len(),
        MAX_NOS7_TRAMPOLINE_BYTES
    );
    let verified_pct =
        (verified_total as f64) / ((verified_total + img.trampoline_bytes.len()) as f64) * 100.0;
    assert!(
        verified_pct > 96.0,
        "NOS-10 verified code ratio {verified_pct:.3}% must exceed 96%"
    );

    // Verify direct call sites to live Ring-0 kernels
    assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 2);
    assert!(count_call_targets(&img.trampoline_bytes, NOS7_BLAKE3_AUTH_VADDR) >= 1);
    assert!(count_call_targets(&img.trampoline_bytes, NOS7_CAP_POLICY_VADDR) >= 1);
    assert!(count_call_targets(&img.trampoline_bytes, NOS7_SMP_SCHED_CODE_VADDR) >= 3);
    assert!(count_call_targets(&img.trampoline_bytes, NOS10_AEAD_CHACHA_VADDR) >= 4);
    assert!(count_call_targets(&img.trampoline_bytes, NOS10_MERKLE_CAFS_VADDR) >= 5);
    assert!(count_call_targets(&img.trampoline_bytes, NOS10_GOSSIP_PEER_VADDR) >= 4);

    // Negative controls: tampering any of the 3 new NOS-10 kernels fails audit
    let rx_off = RX_LOAD_FILE_OFFSET as usize;
    let (cfg_page, strs) =
        build_nos10_config_page(&img.verified_kernel_bytes).expect("cfg page");
    let (_, idt_stubs_off) = assemble_nos10_trampoline(&strs).expect("reassemble");
    let payloads = Nos10ElfPayloads {
        trampoline: &img.trampoline_bytes,
        verified_kernel: &img.verified_kernel_bytes,
        net_frame_kernel: nf,
        blk_ring_kernel: br,
        blake3_auth_kernel: auth,
        cap_policy_kernel: pol,
        smp_sched_kernel: smp,
        aead_chacha_kernel: aead,
        merkle_cafs_kernel: merkle,
        gossip_peer_kernel: gossip,
        cfg_page: &cfg_page,
        idt_stubs_off,
    };
    for off in [
        NOS10_AEAD_CHACHA_OFFSET_IN_RX,
        NOS10_MERKLE_CAFS_OFFSET_IN_RX,
        NOS10_GOSSIP_PEER_OFFSET_IN_RX,
    ] {
        let mut tampered = img.elf_bytes.clone();
        tampered[rx_off + off] ^= 0x01;
        let err = audit_nos10_pvh_elf(&tampered, &payloads)
            .expect_err("tampered NOS-10 kernel must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");
    }
}

#[test]
fn builds_and_audits_zero_c_uefi_pe32_plus_image() {
    let img =
        build_pure_noble_os_uefi_image().expect("UEFI PE32+ Pure Noble OS build must succeed");
    let pe = &img.elf_bytes;
    assert_eq!(pe.len(), UEFI_PE_TOTAL_BYTES);
    assert_eq!(img.verified_kernel_bytes.len(), EXPECTED_PURE_OS_KERNEL_LEN);
    assert_eq!(
        img.raw_linked_text_blake3,
        EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
    );
    assert_eq!(&pe[0..2], b"MZ");
    assert_eq!(read_u32_le(pe, 0x3c).expect("lfanew"), UEFI_PE_LFANEW);
    assert_eq!(&pe[0x80..0x84], b"PE\0\0");
    assert_eq!(read_u16_le(pe, 0x84).expect("machine"), UEFI_COFF_MACHINE_AMD64);
    assert_eq!(read_u16_le(pe, 0x98).expect("opt magic"), UEFI_OPT_MAGIC_PE32_PLUS);
    assert_eq!(
        read_u16_le(pe, 0x98 + 68).expect("subsystem"),
        UEFI_SUBSYSTEM_EFI_APPLICATION
    );

    // Negative control 1: setting W+X on .text fails strict W^X audit
    let mut wx_text = pe.clone();
    let sh0_chars_off = 0x188 + 36;
    write_u32_le(&mut wx_text, sh0_chars_off, UEFI_SCN_TEXT_CHARS | UEFI_SCN_MEM_WRITE);
    let err = audit_uefi_pe32_plus(&wx_text, &img.verified_kernel_bytes)
        .expect_err("W+X .text must fail UEFI audit");
    assert_eq!(err.code, "E_PURE_OS_UEFI_WX_VIOLATION");

    // Negative control 2: setting W+X on .data fails strict W^X audit
    let mut wx_data = pe.clone();
    let sh1_chars_off = 0x188 + 40 + 36;
    write_u32_le(&mut wx_data, sh1_chars_off, UEFI_SCN_DATA_CHARS | UEFI_SCN_MEM_EXECUTE);
    let err = audit_uefi_pe32_plus(&wx_data, &img.verified_kernel_bytes)
        .expect_err("W+X .data must fail UEFI audit");
    assert_eq!(err.code, "E_PURE_OS_UEFI_WX_VIOLATION");

    // Negative control 3: tampering 1 bit in embedded Lean-proved kernel fails BLAKE3 audit
    let mut tampered_kern = pe.clone();
    tampered_kern[UEFI_TEXT_RAW_OFFSET as usize + UEFI_KERNEL_OFFSET_IN_TEXT] ^= 0x01;
    let err = audit_uefi_pe32_plus(&tampered_kern, &img.verified_kernel_bytes)
        .expect_err("tampered UEFI kernel must fail BLAKE3 audit");
    assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");
}

#[test]
fn builds_and_audits_r5_hw_live_nvme_gpu_irq_pvh_elf() {
    let img =
        build_pure_noble_os_r5_hw_image().expect("R5-HW Pure Noble OS build must succeed");
    let auth = img.blake3_auth_kernel_bytes.as_ref().expect("os_blake3_auth");
    let nvme = img.nvme_queue_kernel_bytes.as_ref().expect("os_nvme_queue");
    let gpu = img
        .gpu_compositor_kernel_bytes
        .as_ref()
        .expect("os_gpu_compositor");

    let verified_total =
        img.verified_kernel_bytes.len() + auth.len() + nvme.len() + gpu.len();
    assert_eq!(verified_total, EXPECTED_R5_HW_VERIFIED_BYTES);
    assert_eq!(verified_total, 52_782);
    assert_eq!(img.callees.len() + 1, 11);
    assert!(img.boot_rx_self_verify_enabled);
    assert!(img.nvme_driver_enabled);
    assert!(img.gpu_framebuffer_enabled);
    assert!(img.timer_irq_preemption_enabled);
    assert_eq!(img.idt_vectors, R5_IDT_VECTORS);
    assert!(
        img.trampoline_bytes.len() <= MAX_NOS7_TRAMPOLINE_BYTES,
        "R5-HW trampoline {} B exceeds {} B budget",
        img.trampoline_bytes.len(),
        MAX_NOS7_TRAMPOLINE_BYTES
    );

    // Verify direct call sites to all 4 Lean-proved kernel entrypoints
    assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 2);
    assert!(count_call_targets(&img.trampoline_bytes, R5_BLAKE3_AUTH_VADDR) >= 1);
    assert!(count_call_targets(&img.trampoline_bytes, R5_NVME_QUEUE_VADDR) >= 2);
    assert!(count_call_targets(&img.trampoline_bytes, R5_GPU_COMPOSITOR_VADDR) >= 2);

    let (cfg_page, strs) =
        build_r5_hw_config_page(&img.verified_kernel_bytes).expect("cfg page");
    let (_, idt_stubs_off, irq0_off, irq_spurious_off) =
        assemble_r5_hw_trampoline(&strs).expect("reassemble");
    let payloads = R5HwElfPayloads {
        trampoline: &img.trampoline_bytes,
        verified_kernel: &img.verified_kernel_bytes,
        blake3_auth_kernel: auth,
        nvme_queue_kernel: nvme,
        gpu_compositor_kernel: gpu,
        cfg_page: &cfg_page,
        idt_stubs_off,
        irq0_off,
        irq_spurious_off,
    };

    // Negative controls: tampering os_nvme_queue or os_gpu_compositor fails BLAKE3 audit
    let rx_off = RX_LOAD_FILE_OFFSET as usize;
    for off in [R5_NVME_QUEUE_OFFSET_IN_RX, R5_GPU_COMPOSITOR_OFFSET_IN_RX] {
        let mut tampered = img.elf_bytes.clone();
        tampered[rx_off + off] ^= 0x01;
        let err = audit_r5_hw_pvh_elf(&tampered, &payloads)
            .expect_err("tampered R5-HW kernel must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");
    }

    // Negative control: corrupting IRQ0 IDT vector 0x20 fails IDT audit
    let mut bad_idt = img.elf_bytes.clone();
    let irq0_gate_off = R5_RW_LOAD_FILE_OFFSET as usize + 4 * PAGE_SIZE + 0x100 + 0x20 * 16;
    bad_idt[irq0_gate_off + 5] = 0x00;
    let err = audit_r5_hw_pvh_elf(&bad_idt, &payloads)
        .expect_err("corrupted IRQ0 IDT gate must fail audit");
    assert_eq!(err.code, "E_PURE_OS_IDT_AUDIT");
}

#[test]
fn builds_and_passes_bridge_audit_for_composed_root_pvh_elf() {
    use crate::bridge_audit::{
        audit_bridge_closure, decode_direct_call_rel32_sites, BridgePolicy, VaddrRange,
    };
    use noble_pcc::loader_image::{LoaderImage, StaticPvh};

    let img = build_pure_noble_os_composed_root_image()
        .expect("composed-root Pure Noble OS PVH build must succeed");
    assert_eq!(img.os_step_vaddr, KERNEL_TEXT_VADDR);
    assert_eq!(img.callees.len(), 3);
    assert!(
        img.bridge_bytes.len() <= MAX_TRAMPOLINE_BYTES,
        "composed-root bridge {} B exceeds {} B budget",
        img.bridge_bytes.len(),
        MAX_TRAMPOLINE_BYTES
    );

    let loader_img = LoaderImage::<StaticPvh>::from_bytes(img.elf_bytes.clone(), 1)
        .expect("composed-root PVH ELF must pass LoaderImage<StaticPvh>::from_bytes");

    let root_range = VaddrRange::new(img.os_step_vaddr, img.root_caller_len as u64);
    let nonroot_ranges: Vec<VaddrRange> = img
        .callees
        .iter()
        .map(|c| VaddrRange::new(c.vaddr, c.byte_len as u64))
        .collect();
    let mut proven_ranges = Vec::with_capacity(1 + nonroot_ranges.len());
    proven_ranges.push(root_range);
    proven_ranges.extend_from_slice(&nonroot_ranges);

    let policy = BridgePolicy {
        pvh_boot_entry_vaddr: RX_LOAD_VADDR,
        pm32_boot_range: Some(VaddrRange::new(RX_LOAD_VADDR, img.pm32_boot_len as u64)),
        idt_entry_vaddrs: img.idt_entry_vaddrs.clone(),
        bridge_rx_range: VaddrRange::new(RX_LOAD_VADDR, img.bridge_bytes.len() as u64),
        os_step_vaddr: img.os_step_vaddr,
        root_rx_range: root_range,
        admitted_nonroot_ranges: nonroot_ranges,
        proven_body_ranges: proven_ranges,
        allow_int3_trap_padding: true,
    };

    let witness = audit_bridge_closure(&loader_img, &policy)
        .expect("composed-root PVH ELF MUST pass audit_bridge_closure with zero bypass");
    assert_eq!(
        witness.bridge_to_nonroot_subsystem_edges(),
        0,
        "composed-root bridge MUST have 0 direct non-root subsystem edges"
    );
    assert_eq!(
        witness.bridge_to_root_edges(),
        2,
        "expected exactly 2 bridge->root exits (boot_init + event_loop)"
    );
    assert_eq!(witness.os_step_vaddr(), KERNEL_TEXT_VADDR);
    assert_eq!(witness.pvh_boot_entry_vaddr(), RX_LOAD_VADDR);

    // Confirm dispatch actually moved into Noble: decode direct `call rel32` sites inside
    // `os_step_root_exec` and verify every child subsystem entrypoint is called by the root.
    let root_rx = loader_img
        .rx_range(root_range.start, root_range.len)
        .expect("root rx_range");
    let root_calls = decode_direct_call_rel32_sites(&loader_img, &root_rx)
        .expect("decode direct calls inside os_step_root_exec");
    let call_targets: std::collections::BTreeSet<u64> =
        root_calls.iter().map(|s| s.target_vaddr).collect();
    for c in &img.callees {
        assert!(
            call_targets.contains(&c.vaddr),
            "composed root os_step_root_exec missing direct call to child `{}` at 0x{:x}",
            c.fn_name,
            c.vaddr
        );
    }
}

#[test]
fn legacy_r5_hw_pvh_elf_rejected_by_bridge_audit_with_direct_subsystem_call() {
    use crate::bridge_audit::{
        audit_bridge_closure, BridgePolicy, VaddrRange, E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
    };
    use noble_pcc::loader_image::{LoaderImage, StaticPvh};

    let img =
        build_pure_noble_os_r5_hw_image().expect("R5-HW Pure Noble OS build must succeed");
    let auth = img.blake3_auth_kernel_bytes.as_ref().expect("os_blake3_auth");
    let nvme = img.nvme_queue_kernel_bytes.as_ref().expect("os_nvme_queue");
    let gpu = img
        .gpu_compositor_kernel_bytes
        .as_ref()
        .expect("os_gpu_compositor");

    let (_, strs) = build_r5_hw_config_page(&img.verified_kernel_bytes).expect("cfg page");
    let (_, idt_stubs_off, irq0_off, irq_spurious_off) =
        assemble_r5_hw_trampoline(&strs).expect("reassemble");
    let mut idt_set = std::collections::BTreeSet::new();
    for delta in [0usize, 4, 8, 12] {
        idt_set.insert(RX_LOAD_VADDR + (idt_stubs_off + delta) as u64);
    }
    idt_set.insert(RX_LOAD_VADDR + irq0_off as u64);
    idt_set.insert(RX_LOAD_VADDR + irq_spurious_off as u64);
    let idt_entry_vaddrs: Vec<u64> = idt_set.into_iter().collect();

    // Exact 32-bit PVH boot stub length in `assemble_r5_hw_trampoline`: ends right after
    // `0xEA off32 0x0008` far jump (`61` bytes).
    const R5_PM32_BOOT_LEN: u64 = 61;

    let loader_img = LoaderImage::<StaticPvh>::from_bytes(img.elf_bytes.clone(), 1)
        .expect("legacy R5-HW PVH ELF must parse in LoaderImage<StaticPvh>");
    let root_range = VaddrRange::new(KERNEL_TEXT_VADDR, img.verified_kernel_bytes.len() as u64);
    let nonroot_ranges = vec![
        VaddrRange::new(R5_BLAKE3_AUTH_VADDR, auth.len() as u64),
        VaddrRange::new(R5_NVME_QUEUE_VADDR, nvme.len() as u64),
        VaddrRange::new(R5_GPU_COMPOSITOR_VADDR, gpu.len() as u64),
    ];
    let mut proven_ranges = Vec::with_capacity(4);
    proven_ranges.push(root_range);
    proven_ranges.extend_from_slice(&nonroot_ranges);

    let policy = BridgePolicy {
        pvh_boot_entry_vaddr: RX_LOAD_VADDR,
        pm32_boot_range: Some(VaddrRange::new(RX_LOAD_VADDR, R5_PM32_BOOT_LEN)),
        idt_entry_vaddrs,
        bridge_rx_range: VaddrRange::new(RX_LOAD_VADDR, img.trampoline_bytes.len() as u64),
        os_step_vaddr: KERNEL_TEXT_VADDR,
        root_rx_range: root_range,
        admitted_nonroot_ranges: nonroot_ranges,
        proven_body_ranges: proven_ranges,
        allow_int3_trap_padding: true,
    };

    let err = audit_bridge_closure(&loader_img, &policy)
        .expect_err("legacy R5-HW bypass trampoline MUST be rejected by audit_bridge_closure");
    assert_eq!(
        err.code, E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
        "expected E_BRIDGE_DIRECT_SUBSYSTEM_CALL for legacy R5-HW trampoline, got {} ({})",
        err.code, err.message
    );
}

#[test]
fn composed_root_acceptance_gpu_auth_draw_and_nvme_behavior() {
    use std::collections::BTreeMap;

    use crate::store_world_emit::eval_store_world_ssa_with_link_inputs;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut link_table = SwLinkInputTable::new();
    let mut child_asts = BTreeMap::new();
    for (_label, src) in COMPOSED_ROOT_CHILD_SOURCES {
        let parsed = parse_store_world_ssa(src, &reg).expect("parse child");
        let art = compile_store_world_ssa_to_linked_elf(src, None).expect("compile child");
        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed,
            text_bytes: art.linked_text_bytes,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: art.linked_text_len as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: None,
        })
        .expect("SwLinkCalleeInput");
        child_asts.insert(art.raw_linked_text_blake3, parsed);
        link_table.register(link_in).expect("register child");
    }

    let world_base = 0x10_0000u64;
    let io_base = 0x20_0000u64;
    let mut mem: BTreeMap<u64, u8> = BTreeMap::new();

    let write_u64 = |m: &mut BTreeMap<u64, u8>, addr: u64, val: u64| {
        for (i, b) in val.to_le_bytes().into_iter().enumerate() {
            m.insert(addr + i as u64, b);
        }
    };
    let read_u64 = |m: &BTreeMap<u64, u8>, addr: u64| -> u64 {
        let mut bytes = [0u8; 8];
        for (i, slot) in bytes.iter_mut().enumerate() {
            *slot = m.get(&(addr + i as u64)).copied().unwrap_or(0);
        }
        u64::from_le_bytes(bytes)
    };
    let read_u32 = |m: &BTreeMap<u64, u8>, addr: u64| -> u32 {
        let mut bytes = [0u8; 4];
        for (i, slot) in bytes.iter_mut().enumerate() {
            *slot = m.get(&(addr + i as u64)).copied().unwrap_or(0);
        }
        u32::from_le_bytes(bytes)
    };
    let snapshot_range = |m: &BTreeMap<u64, u8>, base: u64, len: usize| -> Vec<u8> {
        (0..len)
            .map(|i| m.get(&(base + i as u64)).copied().unwrap_or(0))
            .collect()
    };
    let clear_io = |m: &mut BTreeMap<u64, u8>| {
        for off in 0..128u64 {
            m.insert(io_base + off, 0);
        }
    };

    // 1. EVENT_BOOT_INIT (event=0): mints GPU cap (slot 0) + NVMe cap (slot 1) + grants GPU cap.
    clear_io(&mut mem);
    let rc_boot = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 0, 2048],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("EVENT_BOOT_INIT");
    assert_eq!(rc_boot, 0, "boot init must succeed");
    let gpu_slot = read_u64(&mem, io_base + 96);
    let gpu_epoch = read_u64(&mem, io_base + 104);
    let nvme_packed = read_u64(&mem, io_base + 112);
    let nvme_slot = nvme_packed >> 32;
    let nvme_epoch = nvme_packed & 0xffff_ffff;
    assert_eq!(gpu_slot, 0);
    assert_eq!(gpu_epoch, 1);
    assert_eq!(nvme_slot, 1);
    assert_eq!(nvme_epoch, 2);

    // 2. EVENT_GPU_AUTH_DRAW (event=2): CREATE_SURFACE (sub_op=1) with valid GPU cap.
    clear_io(&mut mem);
    write_u64(&mut mem, io_base, gpu_slot);
    write_u64(&mut mem, io_base + 8, gpu_epoch);
    write_u64(&mut mem, io_base + 24, 1); // OP_CREATE_SURFACE
    write_u64(&mut mem, io_base + 32, 0); // surf_id = 0
    write_u64(&mut mem, io_base + 48, 2); // x = 2
    write_u64(&mut mem, io_base + 56, 3); // y = 3
    write_u64(&mut mem, io_base + 64, 4); // w = 4
    write_u64(&mut mem, io_base + 72, 4); // h = 4
    write_u64(&mut mem, io_base + 80, 0xFF11_2233); // rgba
    let surf_gen = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 2, 0],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("GPU create surface");
    assert_eq!(surf_gen, 1, "created surface generation must be 1");

    // 3. EVENT_GPU_AUTH_DRAW (event=2): COMPOSITE (sub_op=5) updates framebuffer!
    clear_io(&mut mem);
    write_u64(&mut mem, io_base, gpu_slot);
    write_u64(&mut mem, io_base + 8, gpu_epoch);
    write_u64(&mut mem, io_base + 24, 5); // OP_COMPOSITE
    write_u64(&mut mem, io_base + 32, 0); // surf_id = 0
    write_u64(&mut mem, io_base + 40, surf_gen); // expected_gen = 1
    let pix = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 2, 0],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("GPU composite");
    assert_eq!(pix, 16, "4x4 surface must write 16 pixels");
    let fb_base = world_base + 4096 + 1088;
    let pixel_2_3 = read_u32(&mem, fb_base + ((3 * 16 + 2) * 4) as u64);
    assert_eq!(pixel_2_3, 0xFF11_2233);

    // 4. Negative control A: stale/wrong cap epoch is DENIED with ZERO framebuffer mutation!
    let fb_before_bad_epoch = snapshot_range(&mem, fb_base, 1024);
    clear_io(&mut mem);
    write_u64(&mut mem, io_base, gpu_slot);
    write_u64(&mut mem, io_base + 8, gpu_epoch + 99); // wrong epoch!
    write_u64(&mut mem, io_base + 24, 3); // OP_DRAW_RECT
    write_u64(&mut mem, io_base + 32, 0);
    write_u64(&mut mem, io_base + 40, surf_gen);
    write_u64(&mut mem, io_base + 48, 0xDEAD_BEEF);
    let rc_bad_epoch = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 2, 0],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("denied GPU draw");
    assert!(
        (rc_bad_epoch as i64) < 0,
        "stale epoch GPU draw MUST be denied, got {}",
        rc_bad_epoch as i64
    );
    assert_eq!(
        snapshot_range(&mem, fb_base, 1024),
        fb_before_bad_epoch,
        "denied GPU draw MUST NOT mutate framebuffer"
    );

    // 4b. Negative control A2: OP_KERNEL_GRANT_CAP (sub_op=0) is unreachable via EVENT_GPU_AUTH_DRAW!
    clear_io(&mut mem);
    write_u64(&mut mem, io_base, gpu_slot);
    write_u64(&mut mem, io_base + 8, gpu_epoch);
    write_u64(&mut mem, io_base + 24, 0); // forbidden sub_op=0
    let rc_forbid_op0 = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 2, 0],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("forbidden sub_op=0");
    assert_eq!(
        rc_forbid_op0 as i64, -2,
        "EVENT_GPU_AUTH_DRAW must reject sub_op=0 with ERR_INVALID_OP (-2)"
    );
    assert_eq!(
        snapshot_range(&mem, fb_base, 1024),
        fb_before_bad_epoch,
        "rejected sub_op=0 MUST NOT mutate framebuffer"
    );

    // 5. Negative control B: revoking GPU cap via EVENT_CAP_OP (op=4) denies subsequent draw!
    clear_io(&mut mem);
    write_u64(&mut mem, io_base, gpu_slot);
    write_u64(&mut mem, io_base + 8, gpu_epoch);
    write_u64(&mut mem, io_base + 24, 4); // REVOKE
    let rc_rev = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 1, 0],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("revoke GPU cap");
    assert_eq!(rc_rev, 0);

    clear_io(&mut mem);
    write_u64(&mut mem, io_base, gpu_slot);
    write_u64(&mut mem, io_base + 8, gpu_epoch);
    write_u64(&mut mem, io_base + 24, 5); // OP_COMPOSITE with revoked cap!
    write_u64(&mut mem, io_base + 32, 0);
    write_u64(&mut mem, io_base + 40, surf_gen);
    let rc_after_rev = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 2, 0],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("post-revoke GPU composite");
    assert!(
        (rc_after_rev as i64) < 0,
        "revoked GPU cap MUST be denied, got {}",
        rc_after_rev as i64
    );
    assert_eq!(
        snapshot_range(&mem, fb_base, 1024),
        fb_before_bad_epoch,
        "post-revoke GPU op MUST NOT mutate framebuffer"
    );

    // 6. EVENT_NVME_QUEUE_OP (event=3): valid NVMe WRITE submit advances SQ tail!
    clear_io(&mut mem);
    write_u64(&mut mem, io_base, nvme_slot);
    write_u64(&mut mem, io_base + 8, nvme_epoch);
    write_u64(&mut mem, io_base + 24, 1); // SUBMIT_NVME_CMD
    write_u64(&mut mem, io_base + 32, 1); // opcode = WRITE
    write_u64(&mut mem, io_base + 40, 1); // nsid = 1
    write_u64(&mut mem, io_base + 48, 4); // slba = 4
    write_u64(&mut mem, io_base + 56, 2); // nlb = 2
    write_u64(&mut mem, io_base + 64, 0x0022_3000); // 4096-aligned PRP1
    let rc_nvme_ok = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 3, 0],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("NVMe submit");
    assert_eq!(rc_nvme_ok, 0, "authorized NVMe submit must succeed");
    assert_eq!(
        read_u64(&mem, io_base + 112),
        1,
        "new NVMe sq_tail must advance to 1"
    );

    // 7. Negative control C: wrong-cap NVMe submit is DENIED with ZERO NVMe state mutation!
    let nvme_base = world_base + 8192;
    let nvme_before_denied = snapshot_range(&mem, nvme_base, 1344);
    clear_io(&mut mem);
    write_u64(&mut mem, io_base, gpu_slot); // wrong cap slot (revoked GPU cap)!
    write_u64(&mut mem, io_base + 8, gpu_epoch);
    write_u64(&mut mem, io_base + 24, 1); // SUBMIT_NVME_CMD
    write_u64(&mut mem, io_base + 32, 1);
    write_u64(&mut mem, io_base + 40, 1);
    write_u64(&mut mem, io_base + 48, 8);
    write_u64(&mut mem, io_base + 56, 1);
    write_u64(&mut mem, io_base + 64, 0x0022_3000);
    let rc_nvme_denied = eval_store_world_ssa_with_link_inputs(
        OS_STEP_ROOT_COMPOSED_SSA,
        [world_base, io_base, 3, 0],
        &mut mem,
        &link_table,
        &child_asts,
    )
    .expect("denied NVMe submit");
    assert!(
        (rc_nvme_denied as i64) < 0,
        "unauthorized NVMe submit MUST be denied, got {}",
        rc_nvme_denied as i64
    );
    assert_eq!(
        snapshot_range(&mem, nvme_base, 1344),
        nvme_before_denied,
        "denied NVMe submit MUST NOT mutate NVMe queue state"
    );
}

#[test]
fn pure_noble_os_contains_zero_synthetic_proof_record_fabrication() {
    let full_src = [
        include_str!("mod.rs"),
        include_str!("layout.rs"),
        include_str!("asm_bridge.rs"),
        include_str!("asm_nos.rs"),
        include_str!("asm_r5_hw.rs"),
        include_str!("elf_layout.rs"),
        include_str!("uefi_pe.rs"),
        include_str!("os_images.rs"),
        include_str!("composed_root.rs"),
        include_str!("r5_composed.rs"),
    ]
    .join("\n");
    let prod_src = full_src.split("#[cfg(test)]").next().unwrap_or(&full_src);
    let code_only: String = prod_src
        .lines()
        .filter(|line| {
            let t = line.trim_start();
            !t.starts_with("//!") && !t.starts_with("///") && !t.starts_with("//")
        })
        .collect::<Vec<_>>()
        .join("\n");
    for forbidden in ["independent_kernel_verified", "StoreWorldCalleeRecord"] {
        assert!(
            !code_only.contains(forbidden),
            "TCB VIOLATION: untrusted pure_noble_os.rs must NEVER contain `{forbidden}`!"
        );
    }
}

#[test]
fn r5_composed_leaves_pass_os_roles_and_derive_v2_sw_import_ids() {
    use noble_ssa::os_roles::{
        check_os_node, CheckedNodeRoleKind, ExactImportCatalog, NodeRole, ParamRole,
        ProfileNodeRule,
    };

    let bundle =
        build_r5_composed_role_policy_bundle().expect("derive r5 composed role policy bundle");
    println!("CAP_IMPORT_ID={}", bundle.cap_import_id.to_hex());
    println!("GPU_IMPORT_ID={}", bundle.gpu_import_id.to_hex());
    println!(
        "NVME_BOOT_INIT_IMPORT_ID={}",
        bundle.nvme_boot_init_import_id.to_hex()
    );
    println!(
        "NVME_QUEUE_V2_IMPORT_ID={}",
        bundle.nvme_queue_v2_import_id.to_hex()
    );

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let empty_catalog = ExactImportCatalog::new();

    // Check `os_nvme_boot_init.nssa` as Primitive owning `nvme_state`.
    let boot_init_prog =
        parse_store_world_ssa(OS_NVME_BOOT_INIT_SSA, &reg).expect("parse os_nvme_boot_init");
    let boot_init_rule = ProfileNodeRule {
        node_name: "os_nvme_boot_init_exec".to_string(),
        role: NodeRole::Primitive {
            authority_id: "nvme_queue_authority".to_string(),
            exclusive_state_region: bundle.nvme_spec.clone(),
            allows_mmio_volatile: false,
            allowed_imports: Vec::new(),
            exported_permit_kind: None,
        },
        param_roles: vec![
            ParamRole::ProtectedRegion(bundle.nvme_spec.clone()),
            ParamRole::ScratchBuffer {
                len_bytes: 128,
                writable: true,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
        ],
        allow_pure_builtins: false,
    };
    let checked_bi = check_os_node(&boot_init_prog, &boot_init_rule, &empty_catalog)
        .expect("os_nvme_boot_init MUST pass os_roles::check_os_node");
    assert_eq!(checked_bi.role_kind(), CheckedNodeRoleKind::Primitive);

    // Check `os_nvme_queue_v2.nssa` as Primitive owning `nvme_state`.
    let nvme_v2_prog =
        parse_store_world_ssa(OS_NVME_QUEUE_V2_SSA, &reg).expect("parse os_nvme_queue_v2");
    let nvme_v2_rule = ProfileNodeRule {
        node_name: "os_nvme_queue_v2_exec".to_string(),
        role: NodeRole::Primitive {
            authority_id: "nvme_queue_authority".to_string(),
            exclusive_state_region: bundle.nvme_spec.clone(),
            allows_mmio_volatile: false,
            allowed_imports: Vec::new(),
            exported_permit_kind: None,
        },
        param_roles: vec![
            ParamRole::ProtectedRegion(bundle.nvme_spec.clone()),
            ParamRole::ScratchBuffer {
                len_bytes: 128,
                writable: true,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
        ],
        allow_pure_builtins: false,
    };
    let checked_nvme = check_os_node(&nvme_v2_prog, &nvme_v2_rule, &empty_catalog)
        .expect("os_nvme_queue_v2 MUST pass os_roles::check_os_node");
    assert_eq!(checked_nvme.role_kind(), CheckedNodeRoleKind::Primitive);

    // Compile `os_step_root_nvme_auth_v2.nssa` in `CanonicalLinkedPcc` with all 4 v2 `SwImportId`s!
    let compiled = compile_r5_composed_root_kernel(KERNEL_TEXT_VADDR)
        .expect("compile os_step_root_nvme_auth_v2 in CanonicalLinkedPcc");
    println!(
        "COMPOSED_ROOT: caller_len={} linked_len={} frame_bytes={} static_stack_bound={}",
        compiled.caller_len,
        compiled.linked_text_bytes.len(),
        compiled.frame_bytes,
        compiled.static_stack_bound_bytes
    );
    for c in &compiled.callees {
        println!(
            "  CALLEE: {} ({}) off={} len={} vaddr=0x{:x}",
            c.name, c.fn_name, c.target_offset_in_linked, c.byte_len, c.vaddr
        );
    }
    assert_eq!(compiled.callees.len(), 4);

    // Verify `os_step_root_nvme_auth_v2.nssa` against `os_roles::check_os_node` via
    // `ExactImportCatalog` derived strictly from `SwImportRolePolicy`!
    use noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_exact_imports;
    use noble_ssa::os_roles::{
        ArenaSubregion, ArenaSubregionKind, EventDispatchSpec, E_OS_FORGED_PERMIT,
        E_OS_PERMIT_REQUEST_MISMATCH,
    };
    let cap_prog = parse_store_world_ssa(OS_CAP_ARENA_SSA, &reg).expect("parse cap");
    let gpu_prog = parse_store_world_ssa(OS_GPU_COMPOSITOR_AUTH_SSA, &reg).expect("parse gpu");
    let mut catalog = ExactImportCatalog::new();
    for (prog, label) in [
        (&cap_prog, "os_cap_arena_exec"),
        (&gpu_prog, "os_gpu_compositor_auth_exec"),
        (&boot_init_prog, "os_nvme_boot_init_exec"),
        (&nvme_v2_prog, "os_nvme_queue_v2_exec"),
    ] {
        let p_b3 = noble_ssa::nssa_store_world_ir::compute_portable_store_world_prog_blake3(
            prog,
        )
        .expect("portable hash");
        let binding = bundle
            .role_policy
            .binding_for_portable_prog(&p_b3)
            .expect("policy must contain child");
        let (_id, contract, effects) =
            derive_sw_import_id_with_role_binding(prog, binding).expect("derive id");
        catalog
            .register(label, prog, contract, effects)
            .expect("register into ExactImportCatalog");
    }

    let root_rule = ProfileNodeRule {
        node_name: "os_step_root_nvme_auth_exec".to_string(),
        role: NodeRole::Root {
            entry_event_dispatch: EventDispatchSpec {
                event_arg_idx: 2,
                required_event_ids: vec![0, 1, 2, 3],
            },
            allowed_imports: vec![
                bundle.cap_import_id,
                bundle.gpu_import_id,
                bundle.nvme_boot_init_import_id,
                bundle.nvme_queue_v2_import_id,
            ],
            required_services: vec![
                bundle.cap_import_id,
                bundle.gpu_import_id,
                bundle.nvme_boot_init_import_id,
                bundle.nvme_queue_v2_import_id,
            ],
        },
        param_roles: vec![
            ParamRole::WorldArena {
                len_bytes: 16384,
                subregions: vec![
                    ArenaSubregion {
                        start_offset: 0,
                        len_bytes: 2048,
                        kind: ArenaSubregionKind::Protected(bundle.cap_spec.clone()),
                    },
                    ArenaSubregion {
                        start_offset: 2048,
                        len_bytes: 2048,
                        kind: ArenaSubregionKind::Scratch { writable: true },
                    },
                    ArenaSubregion {
                        start_offset: 4096,
                        len_bytes: 4096,
                        kind: ArenaSubregionKind::Protected(bundle.gpu_spec.clone()),
                    },
                    ArenaSubregion {
                        start_offset: 8192,
                        len_bytes: 4096,
                        kind: ArenaSubregionKind::Protected(bundle.nvme_spec.clone()),
                    },
                ],
            },
            ParamRole::ScratchBuffer {
                len_bytes: 128,
                writable: true,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
        ],
        allow_pure_builtins: false,
    };

    let root_prog = parse_store_world_ssa_with_exact_imports(
        OS_STEP_ROOT_NVME_AUTH_V2_SSA,
        &reg,
        &catalog,
    )
    .expect("parse os_step_root_nvme_auth_v2 with exact imports");
    let checked_root = check_os_node(&root_prog, &root_rule, &catalog)
        .expect("os_step_root_nvme_auth_v2 MUST pass os_roles::check_os_node");
    assert_eq!(checked_root.role_kind(), CheckedNodeRoleKind::Root);
    assert_eq!(checked_root.consumed_permits().len(), 1);

    // Negative control 1: forging permit via MINT (op=1) instead of CHECK (op=2) MUST fail closed!
    let bad_mint_src = OS_STEP_ROOT_NVME_AUTH_V2_SSA.replace(
        &format!(
            "%n_auth_rc = call_sw @os_cap_arena_exec#{}(%p_cap, %io, %c2, %c0)",
            bundle.cap_import_id.to_hex()
        ),
        &format!(
            "%n_auth_rc = call_sw @os_cap_arena_exec#{}(%p_cap, %io, %c1, %c0)",
            bundle.cap_import_id.to_hex()
        ),
    );
    let bad_mint_prog =
        parse_store_world_ssa_with_exact_imports(&bad_mint_src, &reg, &catalog)
            .expect("parse bad mint");
    let err_mint = check_os_node(&bad_mint_prog, &root_rule, &catalog)
        .expect_err("forged MINT permit MUST be rejected");
    assert_eq!(err_mint.code(), E_OS_FORGED_PERMIT);

    // Negative control 2: TOCTOU mutation of %io between CHECK and sink MUST fail closed!
    let bad_toctou_src = OS_STEP_ROOT_NVME_AUTH_V2_SSA.replace(
        &format!(
            "%nvme_rc = call_sw @os_nvme_queue_v2_exec#{}(%p_nvme, %io, %req_sub_op, %n_auth_rc)",
            bundle.nvme_queue_v2_import_id.to_hex()
        ),
        &format!(
            "buf.store.u64 %io, %c32, %c1\n                %nvme_rc = call_sw @os_nvme_queue_v2_exec#{}(%p_nvme, %io, %req_sub_op, %n_auth_rc)",
            bundle.nvme_queue_v2_import_id.to_hex()
        ),
    );
    let bad_toctou_prog =
        parse_store_world_ssa_with_exact_imports(&bad_toctou_src, &reg, &catalog)
            .expect("parse bad toctou");
    let err_toctou = check_os_node(&bad_toctou_prog, &root_rule, &catalog)
        .expect_err("TOCTOU write to %io between CHECK and NVMe sink MUST be rejected");
    assert_eq!(err_toctou.code(), E_OS_PERMIT_REQUEST_MISMATCH);
}

#[test]
fn builds_and_audits_r5_hw_composed_pvh_elf() {
    let img = build_pure_noble_os_r5_composed_image()
        .expect("--r5-hw-composed PVH ELF MUST build and pass audit_composed_nvme_bridge");
    let spec = img.bridge_audit_spec();
    let audit = crate::bridge_audit::audit_composed_nvme_bridge(&img.elf_bytes, &spec)
        .expect("audit_composed_nvme_bridge MUST succeed");
    println!(
        "R5_COMPOSED_ELF: elf_bytes={} bridge_bytes={} pm32_boot_len={} rt_entry=0x{:x} total_rx={} proven_body={} padding={} unverified_rx={} submit_tx={} poll_tx={} nonroot_edges={}",
        img.elf_bytes.len(),
        img.bridge_bytes.len(),
        img.pm32_boot_len,
        img.runtime_loop_entry_vaddr,
        img.total_exec_rx_bytes,
        img.proven_body_union_bytes,
        img.padding_bytes,
        img.unverified_rx_bytes,
        audit.verified_submit_tx_count(),
        audit.verified_poll_tx_count(),
        audit.bridge_to_nonroot_subsystem_edges(),
    );
    assert!(img.bridge_bytes.len() <= PVH_NOTE_OFFSET_IN_RX);
    assert_eq!(audit.bridge_to_nonroot_subsystem_edges(), 0);
    assert!(audit.boot_mmio_mapper_audited());
    assert!(audit.boot_region_unreachable_from_runtime());
    assert_eq!(audit.verified_submit_tx_count(), 1);
    assert_eq!(audit.verified_poll_tx_count(), 1);
    assert_eq!(audit.proven_body_bytes(), img.proven_body_union_bytes);
    assert_eq!(audit.unverified_rx_bytes(), img.unverified_rx_bytes);
    assert!(
        img.unverified_rx_bytes < 58_007,
        "unverified_rx_bytes ({}) MUST be strictly < 58,007 B predecessor ceiling!",
        img.unverified_rx_bytes
    );
}

#[test]
fn r5_composed_root_matches_all_16_frozen_dossier_oracle_vectors() {
    use std::collections::BTreeMap;
    use crate::store_world_emit::eval_store_world_ssa_with_link_inputs;

    let dossier_json: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json"
    ))
    .expect("parse frozen r5-composed-auth-nvme dossier");
    let vectors = dossier_json["dossier"]["oracle_vectors"]
        .as_array()
        .expect("oracle_vectors array");
    assert_eq!(vectors.len(), 16);

    let bundle = build_r5_composed_role_policy_bundle().expect("role policy bundle");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut link_table = SwLinkInputTable::new();
    let mut child_asts: BTreeMap<String, noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram> =
        BTreeMap::new();

    for (src, import_id) in [
        (OS_CAP_ARENA_SSA, bundle.cap_import_id),
        (OS_GPU_COMPOSITOR_AUTH_SSA, bundle.gpu_import_id),
        (OS_NVME_BOOT_INIT_SSA, bundle.nvme_boot_init_import_id),
        (OS_NVME_QUEUE_V2_SSA, bundle.nvme_queue_v2_import_id),
    ] {
        let parsed = parse_store_world_ssa(src, &reg).expect("parse child");
        let art = compile_store_world_ssa_to_linked_elf(src, None).expect("compile child");
        let import_b3 = Blake3Hex::parse(&import_id.to_hex()).expect("hex");
        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed,
            text_bytes: art.linked_text_bytes,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: art.linked_text_len as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: Some(import_b3),
        })
        .expect("link_in");
        child_asts.insert(art.raw_linked_text_blake3.clone(), parsed.clone());
        child_asts.insert(import_id.to_hex(), parsed);
        link_table.register(link_in).expect("register child");
    }

    let write_u64_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64| {
        for (i, b) in val.to_le_bytes().into_iter().enumerate() {
            mem.insert(addr + i as u64, b);
        }
    };
    let write_u16_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u16| {
        for (i, b) in val.to_le_bytes().into_iter().enumerate() {
            mem.insert(addr + i as u64, b);
        }
    };
    let read_u64_mem = |mem: &BTreeMap<u64, u8>, addr: u64| -> u64 {
        let mut buf = [0u8; 8];
        for (i, slot) in buf.iter_mut().enumerate() {
            *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
        }
        u64::from_le_bytes(buf)
    };
    let read_u32_mem = |mem: &BTreeMap<u64, u8>, addr: u64| -> u32 {
        let mut buf = [0u8; 4];
        for (i, slot) in buf.iter_mut().enumerate() {
            *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
        }
        u32::from_le_bytes(buf)
    };
    let snap = |mem: &BTreeMap<u64, u8>, base: u64, len: usize| -> Vec<u8> {
        (0..len)
            .map(|i| mem.get(&(base + i as u64)).copied().unwrap_or(0))
            .collect()
    };

    let world_base: u64 = 0x10_0000;
    let io_base: u64 = 0x20_0000;
    let nvme_base: u64 = world_base + 8192;
    let meta_base: u64 = world_base + 2240;

    for vec_obj in vectors {
        let name = vec_obj["name"].as_str().expect("name");
        let inp = &vec_obj["input"];
        let exp = &vec_obj["expected"];

        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        let booted = inp["booted"].as_bool().unwrap();
        let event = inp["event"].as_u64().unwrap();
        let sub_op = inp["sub_op"].as_u64().unwrap();
        let cap_live = inp["cap_live"].as_bool().unwrap();
        let cap_revoked = inp["cap_revoked"].as_bool().unwrap();
        let cap_slot_valid = inp["cap_slot_valid"].as_bool().unwrap();
        let cap_epoch = inp["cap_epoch"].as_u64().unwrap();
        let req_epoch = inp["req_epoch"].as_u64().unwrap();
        let cap_scheme = inp["cap_scheme"].as_u64().unwrap();
        let cap_rights = inp["cap_rights"].as_u64().unwrap();
        let opcode = inp["opcode"].as_u64().unwrap();
        let nsid: u64 = inp["nsid"].as_str().unwrap().parse().unwrap();
        let slba: u64 = inp["slba"].as_str().unwrap().parse().unwrap();
        let nlb: u64 = inp["nlb"].as_str().unwrap().parse().unwrap();
        let prp1: u64 = inp["prp1"].as_str().unwrap().parse().unwrap();
        let max_lba: u64 = inp["max_lba"].as_str().unwrap().parse().unwrap();
        let sq_tail: u64 = inp["sq_tail"].as_str().unwrap().parse().unwrap();
        let cq_head: u64 = inp["cq_head"].as_str().unwrap().parse().unwrap();
        let cq_phase: u64 = inp["cq_phase"].as_str().unwrap().parse().unwrap();
        let submitted: u64 = inp["submitted"].as_str().unwrap().parse().unwrap();
        let completed: u64 = inp["completed"].as_str().unwrap().parse().unwrap();
        let cqe_status: u16 = inp["cqe_status"].as_str().unwrap().parse().unwrap();

        // Set booted flag in root_meta[0]
        write_u64_mem(&mut mem, meta_base, u64::from(booted));

        // Populate cap_arena slot 0 at world + 64
        let slot_idx: u64 = if cap_slot_valid { 0 } else { 99 };
        if cap_slot_valid {
            let in_use = u64::from(cap_live && !cap_revoked);
            write_u64_mem(&mut mem, world_base + 64, in_use);
            write_u64_mem(&mut mem, world_base + 72, cap_scheme);
            write_u64_mem(&mut mem, world_base + 80, cap_rights);
            write_u64_mem(&mut mem, world_base + 88, cap_epoch);
        }

        // Populate nvme_state header at world + 8192
        write_u64_mem(&mut mem, nvme_base, 16); // qsize
        write_u64_mem(&mut mem, nvme_base + 8, sq_tail);
        write_u64_mem(&mut mem, nvme_base + 16, cq_head);
        write_u64_mem(&mut mem, nvme_base + 24, cq_phase);
        write_u64_mem(&mut mem, nvme_base + 32, max_lba);
        write_u64_mem(&mut mem, nvme_base + 40, submitted);
        write_u64_mem(&mut mem, nvme_base + 48, completed);
        // Pre-root 16B CQE ingress slot at 1088 + 16*(cq_head & 15)
        let cqe_off = 1088 + 16 * (cq_head & 15);
        write_u16_mem(&mut mem, nvme_base + cqe_off + 14, cqe_status);

        let nvme_before = snap(&mem, nvme_base, 1344);

        // Populate unified 128B io mailbox
        write_u64_mem(&mut mem, io_base, slot_idx);
        write_u64_mem(&mut mem, io_base + 8, req_epoch);
        write_u64_mem(&mut mem, io_base + 24, sub_op);
        write_u64_mem(&mut mem, io_base + 32, opcode);
        write_u64_mem(&mut mem, io_base + 40, nsid);
        write_u64_mem(&mut mem, io_base + 48, slba);
        write_u64_mem(&mut mem, io_base + 56, nlb);
        write_u64_mem(&mut mem, io_base + 64, prp1);

        let rc = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_NVME_AUTH_V2_SSA,
            [world_base, io_base, event, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .unwrap_or_else(|e| panic!("eval failed on vector `{name}`: {e}"));

        let exp_rc = exp["rc"].as_i64().unwrap();
        assert_eq!(rc as i64, exp_rc, "vector `{name}` rc mismatch");

        let exp_st = &exp["state"];
        assert_eq!(
            read_u64_mem(&mem, nvme_base + 8),
            exp_st["sq_tail"].as_str().unwrap().parse::<u64>().unwrap(),
            "vector `{name}` sq_tail mismatch"
        );
        assert_eq!(
            read_u64_mem(&mem, nvme_base + 16),
            exp_st["cq_head"].as_str().unwrap().parse::<u64>().unwrap(),
            "vector `{name}` cq_head mismatch"
        );
        assert_eq!(
            read_u64_mem(&mem, nvme_base + 24),
            exp_st["cq_phase"].as_str().unwrap().parse::<u64>().unwrap(),
            "vector `{name}` cq_phase mismatch"
        );
        assert_eq!(
            read_u64_mem(&mem, nvme_base + 40),
            exp_st["submitted"].as_str().unwrap().parse::<u64>().unwrap(),
            "vector `{name}` submitted mismatch"
        );
        assert_eq!(
            read_u64_mem(&mem, nvme_base + 48),
            exp_st["completed"].as_str().unwrap().parse::<u64>().unwrap(),
            "vector `{name}` completed mismatch"
        );

        if exp["root_nvme_write_footprint"]["kind"].as_str().unwrap() == "none" {
            assert_eq!(
                snap(&mem, nvme_base, 1344),
                nvme_before,
                "vector `{name}` MUST preserve nvme_state identically from root entry!"
            );
        }
        if let Some(sqe) = exp_st["sqe"].as_object() {
            let slot: u64 = sqe["slot"].as_str().unwrap().parse().unwrap();
            let sqe_addr = nvme_base + 64 + 64 * slot;
            assert_eq!(
                u64::from(read_u32_mem(&mem, sqe_addr)),
                sqe["cdw0"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` sqe.cdw0 mismatch"
            );
            assert_eq!(
                u64::from(read_u32_mem(&mem, sqe_addr + 4)),
                sqe["nsid"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` sqe.nsid mismatch"
            );
            assert_eq!(
                read_u64_mem(&mem, sqe_addr + 24),
                sqe["prp1"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` sqe.prp1 mismatch"
            );
            assert_eq!(
                read_u64_mem(&mem, sqe_addr + 40),
                sqe["slba"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` sqe.slba mismatch"
            );
            assert_eq!(
                u64::from(read_u32_mem(&mem, sqe_addr + 48)),
                sqe["cdw12"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` sqe.cdw12 mismatch"
            );
        }
    }
}

#[test]
fn builds_and_audits_r5_hw_composed_pvh_elf_with_alternate_nvme_queue_candidate() {
    use crate::store_world_emit::eval_store_world_ssa_with_link_inputs;
    use crate::bridge_audit::audit_composed_nvme_bridge_for_image;
    use noble_pcc::loader_image::{LoaderImage, StaticPvh};
    use std::collections::BTreeMap;

    // Genuinely different valid alternate NVMe queue `.nssa` implementation:
    // - Distinct function name, reversed POLL-first dispatch order, nested guard checks
    //   instead of flat bitwise-AND fold, and distinct compiled machine length (!= 3,523 B).
    const ALT_NVME_QUEUE_SSA: &str = r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_queue_alt_fixture_exec(buf.u8 %dev, buf.u8 %mb, %cmd: i64, %grant: i64) -> i64 {
  %k0 = const 0
  %k1 = const 1
  %k2 = const 2
  %k4 = const 4
  %k6 = const 6
  %k8 = const 8
  %k15 = const 15
  %k16 = const 16
  %k24 = const 24
  %k32 = const 32
  %k40 = const 40
  %k48 = const 48
  %k56 = const 56
  %k64 = const 64
  %k96 = const 96
  %k104 = const 104
  %k112 = const 112
  %k4095 = const 4095
  %mask_cid = const 0xFFFF
  %mask_sf = const 0xFFFE
  %mask_sq = const 0x3C0
  %mask_cq = const 0xF0
  %rc_bad = const -95
  %rc_err = const -96
  %rc_full = const -97

  %sq_cdw0 = i64.add %dev, 64
  %sq_nsid = i64.add %dev, 68
  %sq_r0 = i64.add %dev, 72
  %sq_mptr = i64.add %dev, 80
  %sq_prp1 = i64.add %dev, 88
  %sq_prp2 = i64.add %dev, 96
  %sq_slba = i64.add %dev, 104
  %sq_cdw12 = i64.add %dev, 112
  %sq_cdw13 = i64.add %dev, 116
  %sq_cdw14 = i64.add %dev, 120
  %cq_cid_p = i64.add %dev, 1100
  %cq_stat_p = i64.add %dev, 1102

  let mut %out_rc = copy %rc_bad
  %qs = buf.load.u64 %dev, %k0
  %qs_valid = i64.eq %qs, %k16
  if %qs_valid {
%is_poll = i64.eq %cmd, %k2
if %is_poll {
  %head0 = buf.load.u64 %dev, %k16
  %phase0 = buf.load.u64 %dev, %k24
  %cidx = i64.and %head0, %k15
  %csh = i64.shl %cidx, %k4
  %coff = i64.and %csh, %mask_cq
  %got_cid = buf.load.u16 %cq_cid_p, %coff
  %got_stat = buf.load.u16 %cq_stat_p, %coff
  %pbit = i64.and %got_stat, %k1
  %pmatch = i64.eq %pbit, %phase0
  if %pmatch {
    %h1 = i64.add %head0, %k1
    %head1 = i64.and %h1, %k15
    %did_wrap = i64.eq %head1, %k0
    %phase1 = i64.xor %phase0, %did_wrap
    buf.store.u64 %dev, %k16, %head1
    buf.store.u64 %dev, %k24, %phase1
    %comp0 = buf.load.u64 %dev, %k48
    %comp1 = i64.add %comp0, %k1
    buf.store.u64 %dev, %k48, %comp1
    buf.store.u64 %mb, %k96, %got_cid
    buf.store.u64 %mb, %k104, %head1
    buf.store.u64 %mb, %k112, %phase1
    %sf_bits = i64.and %got_stat, %mask_sf
    %sf_zero = i64.eq %sf_bits, %k0
    if %sf_zero {
      %out_rc = copy %k0
    } else {
      %out_rc = copy %rc_err
    }
  } else {
    %out_rc = copy %k1
  }
} else {
  %is_submit = i64.eq %cmd, %k1
  if %is_submit {
    %opc = buf.load.u64 %mb, %k32
    %opc_ok = i64.ule %opc, %k2
    if %opc_ok {
      %ns = buf.load.u64 %mb, %k40
      %ns_ok = i64.eq %ns, %k1
      if %ns_ok {
        %prp = buf.load.u64 %mb, %k64
        %prp_lo = i64.and %prp, %k4095
        %prp_ok = i64.eq %prp_lo, %k0
        if %prp_ok {
          %nlb = buf.load.u64 %mb, %k56
          %nlb_lo = i64.ule %k1, %nlb
          %nlb_hi = i64.ule %nlb, %k8
          %nlb_ok = i64.and %nlb_lo, %nlb_hi
          if %nlb_ok {
            %slba = buf.load.u64 %mb, %k48
            %maxl = buf.load.u64 %dev, %k32
            %slba_ok = i64.ule %slba, %maxl
            if %slba_ok {
              %rem = i64.sub %maxl, %slba
              %range_ok = i64.ule %nlb, %rem
              if %range_ok {
                %sub0 = buf.load.u64 %dev, %k40
                %cmp0 = buf.load.u64 %dev, %k48
                %in_fl = i64.sub %sub0, %cmp0
                %room = i64.ult %in_fl, %k16
                if %room {
                  %tail0 = buf.load.u64 %dev, %k8
                  %sidx = i64.and %tail0, %k15
                  %ssh = i64.shl %sidx, %k6
                  %soff = i64.and %ssh, %mask_sq
                  %cid = i64.and %sub0, %mask_cid
                  %cid_sh = i64.shl %cid, %k16
                  %cdw0 = i64.or %cid_sh, %opc
                  %cdw12 = i64.sub %nlb, %k1
                  buf.store.u32 %sq_cdw0, %soff, %cdw0
                  buf.store.u32 %sq_nsid, %soff, %ns
                  buf.store.u64 %sq_r0, %soff, %k0
                  buf.store.u64 %sq_mptr, %soff, %k0
                  buf.store.u64 %sq_prp1, %soff, %prp
                  buf.store.u64 %sq_prp2, %soff, %k0
                  buf.store.u64 %sq_slba, %soff, %slba
                  buf.store.u32 %sq_cdw12, %soff, %cdw12
                  buf.store.u32 %sq_cdw13, %soff, %k0
                  buf.store.u64 %sq_cdw14, %soff, %k0
                  %t1 = i64.add %tail0, %k1
                  %tail1 = i64.and %t1, %k15
                  buf.store.u64 %dev, %k8, %tail1
                  %sub1 = i64.add %sub0, %k1
                  buf.store.u64 %dev, %k40, %sub1
                  buf.store.u64 %mb, %k104, %cid
                  buf.store.u64 %mb, %k112, %tail1
                  %out_rc = copy %k0
                } else {
                  %out_rc = copy %rc_full
                }
              } else {
              }
            } else {
            }
          } else {
          }
        } else {
        }
      } else {
      }
    } else {
    }
  } else {
  }
}
  } else {
  }
  ret %out_rc
}
"#;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog_a = parse_store_world_ssa(OS_NVME_QUEUE_V2_SSA, &reg).expect("parse A");
    let prog_b = parse_store_world_ssa(ALT_NVME_QUEUE_SSA, &reg).expect("parse B");
    assert_ne!(
        prog_b.ssa_blake3(),
        prog_a.ssa_blake3(),
        "alternate candidate canonical_ssa_blake3 must differ from Candidate A"
    );

    let img_a = build_pure_noble_os_r5_composed_image().expect("build Image A");
    let img_b = build_pure_noble_os_r5_composed_image_with_nvme_ssa(ALT_NVME_QUEUE_SSA)
        .expect("build Image B with alternate NVMe queue candidate");

    assert_eq!(img_b.callees.len(), 4);
    let child3_b = &img_b.callees[3];
    assert_eq!(child3_b.target_offset_in_linked, R5C_CHILD3_NVME_QUEUE_OFFSET);
    assert_eq!(child3_b.vaddr, R5C_CHILD3_NVME_QUEUE_VADDR);
    assert_ne!(
        child3_b.byte_len, 3_523,
        "alternate candidate compiled length must differ from Candidate A (3523 B)"
    );
    assert!(child3_b.byte_len <= R5C_CHILD3_MAX_CODE_BYTES);
    assert!(img_b.static_stack_bound_bytes <= R5C_ROOT_MAX_STACK_BYTES);
    assert_ne!(
        img_b.elf_blake3, img_a.elf_blake3,
        "alternate candidate image_blake3 must differ from Candidate A"
    );

    // Verify exact `0xCC` padding across ALL 4 inter-function gaps AND ALL trailing bytes
    // `[10368 + cand_len .. 16384)`, plus deterministic reverse-scan extraction ending in `0xC3`.
    let kern_file_off = RX_LOAD_FILE_OFFSET as usize + KERNEL_TEXT_OFFSET_IN_RX;
    let kern_window = &img_b.elf_bytes[kern_file_off..kern_file_off + R5C_KERNEL_RX_WINDOW_BYTES];
    for (gap_start, gap_end) in R5C_INTER_FUNCTION_GAPS {
        assert!(
            kern_window[gap_start..gap_end].iter().all(|&b| b == 0xCC),
            "gap [{gap_start}..{gap_end}) must be 0xCC"
        );
    }
    let cand_end = R5C_CHILD3_NVME_QUEUE_OFFSET + child3_b.byte_len;
    let cand_bytes = &kern_window[R5C_CHILD3_NVME_QUEUE_OFFSET..cand_end];
    assert_eq!(cand_bytes.last(), Some(&0xC3));
    assert!(
        kern_window[cand_end..R5C_KERNEL_RX_WINDOW_BYTES]
            .iter()
            .all(|&b| b == 0xCC),
        "all trailing bytes after Child 3 up to 16384 must be 0xCC"
    );
    // Zero-hint reverse scan from 16384 recovers exact cand_len!
    let mut scan_end = R5C_KERNEL_RX_WINDOW_BYTES;
    while scan_end > R5C_CHILD3_NVME_QUEUE_OFFSET && kern_window[scan_end - 1] == 0xCC {
        scan_end -= 1;
    }
    assert_eq!(scan_end - R5C_CHILD3_NVME_QUEUE_OFFSET, child3_b.byte_len);

    // Verify LoaderImage<StaticPvh> + bound `audit_composed_nvme_bridge_for_image`.
    let loader_img = LoaderImage::<StaticPvh>::from_bytes(img_b.elf_bytes.clone(), 1)
        .expect("alternate PVH ELF must pass LoaderImage<StaticPvh>::from_bytes");
    let spec_b = img_b.bridge_audit_spec();
    let receipt_b = audit_composed_nvme_bridge_for_image(&loader_img, &spec_b)
        .expect("alternate PVH ELF must pass audit_composed_nvme_bridge_for_image");
    assert_eq!(receipt_b.bridge_to_nonroot_subsystem_edges(), 0);
    assert_eq!(receipt_b.verified_submit_tx_count(), 1);
    assert_eq!(receipt_b.verified_poll_tx_count(), 1);
    assert_eq!(receipt_b.unverified_rx_bytes(), img_b.unverified_rx_bytes);

    // Cross-check the reconstructed composed root with alternate Child 3 against all 16
    // frozen dossier oracle vectors!
    let prep_b = prepare_r5_composed_inputs_with_nvme_ssa(ALT_NVME_QUEUE_SSA)
        .expect("prepare composed inputs for alternate candidate");
    let mut child_asts: BTreeMap<String, noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram> =
        BTreeMap::new();
    for (src, import_id) in [
        (OS_CAP_ARENA_SSA, prep_b.role_bundle.cap_import_id),
        (OS_GPU_COMPOSITOR_AUTH_SSA, prep_b.role_bundle.gpu_import_id),
        (OS_NVME_BOOT_INIT_SSA, prep_b.role_bundle.nvme_boot_init_import_id),
        (ALT_NVME_QUEUE_SSA, prep_b.role_bundle.nvme_queue_v2_import_id),
    ] {
        let parsed = parse_store_world_ssa(src, &reg).expect("parse child");
        let art = compile_store_world_ssa_to_linked_elf(src, None).expect("compile child");
        child_asts.insert(art.raw_linked_text_blake3.clone(), parsed.clone());
        child_asts.insert(import_id.to_hex(), parsed);
    }

    let dossier_json: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json"
    ))
    .expect("parse frozen dossier");
    let vectors = dossier_json["dossier"]["oracle_vectors"]
        .as_array()
        .expect("oracle_vectors");
    assert_eq!(vectors.len(), 16);

    let write_u64_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64| {
        for (i, b) in val.to_le_bytes().into_iter().enumerate() {
            mem.insert(addr + i as u64, b);
        }
    };
    let write_u16_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u16| {
        for (i, b) in val.to_le_bytes().into_iter().enumerate() {
            mem.insert(addr + i as u64, b);
        }
    };
    let world_base: u64 = 0x10_0000;
    let io_base: u64 = 0x20_0000;
    let nvme_base: u64 = world_base + 8192;
    let meta_base: u64 = world_base + 2240;

    for vec_obj in vectors {
        let name = vec_obj["name"].as_str().expect("name");
        let inp = &vec_obj["input"];
        let exp = &vec_obj["expected"];
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        write_u64_mem(&mut mem, meta_base, u64::from(inp["booted"].as_bool().unwrap()));
        let cap_slot_valid = inp["cap_slot_valid"].as_bool().unwrap();
        let slot_idx: u64 = if cap_slot_valid { 0 } else { 99 };
        if cap_slot_valid {
            let in_use = u64::from(
                inp["cap_live"].as_bool().unwrap() && !inp["cap_revoked"].as_bool().unwrap(),
            );
            write_u64_mem(&mut mem, world_base + 64, in_use);
            write_u64_mem(&mut mem, world_base + 72, inp["cap_scheme"].as_u64().unwrap());
            write_u64_mem(&mut mem, world_base + 80, inp["cap_rights"].as_u64().unwrap());
            write_u64_mem(&mut mem, world_base + 88, inp["cap_epoch"].as_u64().unwrap());
        }
        let cq_head: u64 = inp["cq_head"].as_str().unwrap().parse().unwrap();
        write_u64_mem(&mut mem, nvme_base, 16);
        write_u64_mem(&mut mem, nvme_base + 8, inp["sq_tail"].as_str().unwrap().parse().unwrap());
        write_u64_mem(&mut mem, nvme_base + 16, cq_head);
        write_u64_mem(&mut mem, nvme_base + 24, inp["cq_phase"].as_str().unwrap().parse().unwrap());
        write_u64_mem(&mut mem, nvme_base + 32, inp["max_lba"].as_str().unwrap().parse().unwrap());
        write_u64_mem(&mut mem, nvme_base + 40, inp["submitted"].as_str().unwrap().parse().unwrap());
        write_u64_mem(&mut mem, nvme_base + 48, inp["completed"].as_str().unwrap().parse().unwrap());
        let cqe_off = 1088 + 16 * (cq_head & 15);
        write_u16_mem(
            &mut mem,
            nvme_base + cqe_off + 14,
            inp["cqe_status"].as_str().unwrap().parse().unwrap(),
        );
        write_u64_mem(&mut mem, io_base, slot_idx);
        write_u64_mem(&mut mem, io_base + 8, inp["req_epoch"].as_u64().unwrap());
        write_u64_mem(&mut mem, io_base + 24, inp["sub_op"].as_u64().unwrap());
        write_u64_mem(&mut mem, io_base + 32, inp["opcode"].as_u64().unwrap());
        write_u64_mem(&mut mem, io_base + 40, inp["nsid"].as_str().unwrap().parse().unwrap());
        write_u64_mem(&mut mem, io_base + 48, inp["slba"].as_str().unwrap().parse().unwrap());
        write_u64_mem(&mut mem, io_base + 56, inp["nlb"].as_str().unwrap().parse().unwrap());
        write_u64_mem(&mut mem, io_base + 64, inp["prp1"].as_str().unwrap().parse().unwrap());

        let rc = eval_store_world_ssa_with_link_inputs(
            &prep_b.root_ssa,
            [world_base, io_base, inp["event"].as_u64().unwrap(), 0],
            &mut mem,
            &prep_b.link_table,
            &child_asts,
        )
        .unwrap_or_else(|e| panic!("alternate candidate eval failed on `{name}`: {e}"));
        assert_eq!(
            rc as i64,
            exp["rc"].as_i64().unwrap(),
            "alternate candidate vector `{name}` rc mismatch"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let sil = crate::store_world_regalloc::run_r5_composed_nvme_guarded_silicon_parity(
            ALT_NVME_QUEUE_SSA,
            1_000,
        )
        .expect("alternate candidate MUST pass parameterized PROT_NONE Zen 5 silicon parity");
        assert_eq!(sil.mismatches, 0);
        assert_eq!(sil.clobbers, 0);
        assert_eq!(sil.total_calls, 1_000);
    }
}

#[test]
fn os_bridge_lap_roundtrips_all_8_trampolines_byte_identical() {
    use crate::x86_typed::decode_stream_os_bridge;
    let img_base = build_pure_noble_os_image().unwrap();
    let img_nos4 = build_pure_noble_os_virtio_image().unwrap();
    let img_nos7 = build_pure_noble_os_nos7_image().unwrap();
    let img_nos10 = build_pure_noble_os_nos10_image().unwrap();
    let img_r5hw = build_pure_noble_os_r5_hw_image().unwrap();
    let img_uefi = build_pure_noble_os_uefi_image().unwrap();
    let img_comp = build_pure_noble_os_composed_root_image().unwrap();
    let img_r5c = build_pure_noble_os_r5_composed_image().unwrap();

    let golden: [(&str, &[u8], &str, &str); 8] = [
        (
            "base_pvh",
            &img_base.trampoline_bytes,
            "52628d9c38b8e8ce5e874ce29d7665d41b658763153b25271c4013d0d8df15e6",
            "5e8274564ff80e7465405b14c43ba7d9c411814852883483eaa30707c3446380",
        ),
        (
            "nos4",
            &img_nos4.trampoline_bytes,
            "fc89b747af8b9627af246e474874bec3d1c1fa6376ac290e8f176ea57db399ce",
            "d9eb91665d9ec5baac96085caaf776e852aed18aac5246a9510b6a597c7164bd",
        ),
        (
            "nos7",
            &img_nos7.trampoline_bytes,
            "28eb507e5b3859cda8bc6ae90038519a82d0b854db9ffa4ffd2d97500a304d3e",
            "14e02cadba783023b55672a349bcb3535ffd90d25130d7b954e6c3768187d412",
        ),
        (
            "nos10",
            &img_nos10.trampoline_bytes,
            "0c32c897f80a0f03e22edd4c75e233e8ff710639b206d0f813b3a1a9a5f095c0",
            "cee55fbed24e195b930ce7e48afdc419fd024e8a1a8509b886ff10063a252277",
        ),
        (
            "r5_hw",
            &img_r5hw.trampoline_bytes,
            "da7db8cfa04825ac8ed03ab790283826aa38ce8fa73282e0a9b9c9b3bf7ca8c4",
            "a8af80cd6bb824f78cf5fabb7c1c031972db068698029b6a7d5bf37880000243",
        ),
        (
            "uefi",
            &img_uefi.trampoline_bytes,
            "29e800daa6b3295df7673fb35764b5bf609ccdf95eb5cb955d425c3dd99a6280",
            "a7e28f61245f03469625acefada16e1f18e9890853cd5f4695c1168143aa8e32",
        ),
        (
            "composed_root",
            &img_comp.bridge_bytes,
            "02b82e87df617056a34457a60cf4c8d5aef7ab1b0d6ab7a47020802cefbb4bae",
            "02429f7fa99ae328ef8b24f4bd99839c8b59ae97f40ce04550e6c95417bc90bd",
        ),
        (
            "r5_composed",
            &img_r5c.bridge_bytes,
            "e28734d207774469d4090d4c5b44b6b8fd5db11613166ac30b2ffeb9373e25f8",
            "e57608ef93009ce262d46a4a8f647d0b01743b40a76172bd93f560a33ec65fb2",
        ),
    ];
    let elf_b3s = [
        &img_base.elf_blake3,
        &img_nos4.elf_blake3,
        &img_nos7.elf_blake3,
        &img_nos10.elf_blake3,
        &img_r5hw.elf_blake3,
        &img_uefi.elf_blake3,
        &img_comp.elf_blake3,
        &img_r5c.elf_blake3,
    ];

    let mut total_decoded = 0usize;
    for ((name, bytes, exp_tb3, exp_eb3), actual_eb3) in golden.iter().zip(elf_b3s.iter()) {
        assert_eq!(
            noble_ssa::ir::blake3_domain("trampoline/v1", bytes),
            *exp_tb3,
            "trampoline `{name}` bytes diverged from golden!"
        );
        assert_eq!(
            actual_eb3.as_str(),
            *exp_eb3,
            "image `{name}` ELF/PE bytes diverged from golden!"
        );
        let slices: Vec<&[u8]> = match *name {
            "uefi" => vec![&bytes[..bytes.len() - 34]],
            "nos4" => vec![&bytes[..47], &bytes[61..2066], &bytes[2102..]],
            _ => vec![&bytes[..47], &bytes[61..]],
        };
        for (idx, sl) in slices.into_iter().enumerate() {
            let insts = decode_stream_os_bridge(sl).unwrap_or_else(|e| {
                panic!("decode_stream_os_bridge failed on `{name}` slice {idx}: {e}")
            });
            let mut reencoded = Vec::with_capacity(sl.len());
            for inst in &insts {
                inst.encode(&mut reencoded)
                    .unwrap_or_else(|e| panic!("re-encode failed on `{name}` `{inst:?}`: {e}"));
            }
            assert_eq!(
                reencoded, sl,
                "LAP roundtrip mismatch on `{name}` slice {idx}"
            );
            total_decoded += insts.len();
        }
    }
    assert_eq!(total_decoded, 4227);
}
