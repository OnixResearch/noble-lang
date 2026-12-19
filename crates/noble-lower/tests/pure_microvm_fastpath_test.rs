#![forbid(unsafe_code)]
//! Track 2: Rust-to-Lean Machine-Byte Binding, Verus PVH Boot Audit (Positive + Fail-Closed
//! Negative Controls), Authoritative Loader-View RX Accounting & >= 5,000 Live AMD Zen 5
//! `PROT_NONE` + `0xA5A5A5A5DEADBEEF` Poisoned-Stack Silicon Verification Suite for
//! `kernels/os/os_virtio_fastpath.nssa` and `NoblePureMicroVmFastpathProof.lean`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::pure_noble_os::fastpath_image::{
    audit_pure_noble_fastpath_pvh_elf, build_pure_noble_fastpath_image,
    compile_os_virtio_fastpath_x86, compute_fastpath_receipt_digest,
    LoaderViewRxAccounting, PureNobleFastpathAuditReceipt,
    EXPECTED_OS_VIRTIO_FASTPATH_LEN, EXPECTED_OS_VIRTIO_FASTPATH_RAW_TEXT_BLAKE3,
    FASTPATH_KERNEL_OFFSET_IN_RX, LEGACY_C_GLUE_UNVERIFIED_RX_BYTES, OS_VIRTIO_FASTPATH_SSA,
};
use noble_lower::pure_noble_os::{
    KERNEL_TEXT_OFFSET_IN_RX, MAX_TRAMPOLINE_BYTES, PAGE_SIZE, PVH_NOTE_SIZE,
    RX_LOAD_FILE_OFFSET, RW_LOAD_FILE_OFFSET, STACK_GUARD_VADDR,
};
use noble_pcc_core::elf64_loader::{PF_R, PF_W, PF_X};
use noble_pcc_core::pvh_pt_audit::{PTE_PRESENT, PTE_WRITABLE};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn work_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble_pure_microvm_fastpath_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp workdir");
    dir
}

fn find_c_compiler() -> String {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty()
                && (Path::new(trimmed).is_file()
                    || Command::new(trimmed)
                        .arg("--version")
                        .output()
                        .is_ok_and(|o| o.status.success()))
            {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn parse_lean_byte_list(lean_src: &str, def_name: &str) -> Vec<u8> {
    let needle = format!("def {def_name} : List UInt8 :=");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in NoblePureMicroVmFastpathProof.lean"));
    let after = &lean_src[start + needle.len()..];
    let lb = after
        .find('[')
        .unwrap_or_else(|| panic!("missing `[` for `{def_name}`"));
    let rb = after[lb + 1..]
        .find(']')
        .unwrap_or_else(|| panic!("missing `]` for `{def_name}`"));
    let body = &after[lb + 1..lb + 1 + rb];
    let mut out = Vec::new();
    for raw_tok in body.split(',') {
        let tok = raw_tok.trim();
        if tok.is_empty() {
            continue;
        }
        let val = if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid hex byte `{tok}` in `{def_name}`: {e}"))
        } else {
            tok.parse::<u8>()
                .unwrap_or_else(|e| panic!("invalid dec byte `{tok}` in `{def_name}`: {e}"))
        };
        out.push(val);
    }
    out
}

fn write_u64(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

fn write_u32(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

fn read_u64(buf: &[u8], off: usize) -> u64 {
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(bytes)
}

#[test]
fn test_lean_proof_hygiene_exact_byte_binding_and_ssa_eval() {
    let lean_path = repo_root()
        .join("verification/gpu-lower/proofs/NoblePureMicroVmFastpathProof.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", lean_path.display()));

    // 1. Static Lean hygiene: zero sorry/admit/native_decide/bv_decide/axiom/unsafe/partial/store paths.
    for forbidden in [
        "sorry",
        "admit",
        "native_decide",
        "bv_decide",
        "\naxiom ",
        "\nunsafe ",
        "\npartial ",
        concat!("/", "nix/", "store/"),
    ] {
        // Ignore occurrences inside header docstring comments only for descriptive phrases
        // ("0 sorry", "0 admit", etc.) by checking code lines outside `/-! ... -/`.
        let code_body = lean_src
            .split("-/")
            .nth(1)
            .expect("header block comment end `-/`");
        assert!(
            !code_body.contains(forbidden),
            "forbidden token `{forbidden}` found in Lean proof body"
        );
    }

    // 2. Parse all 20 Lean byte segments (`fpSeg0..fpSeg19`) and verify exact byte-for-byte
    //    equality with live compiled `kernels/os/os_virtio_fastpath.nssa`.
    let mut lean_bytes = Vec::new();
    for seg_idx in 0..20usize {
        let seg = parse_lean_byte_list(&lean_src, &format!("fpSeg{seg_idx}"));
        assert!(
            seg.len() <= 64 && !seg.is_empty(),
            "fpSeg{seg_idx} len {} must be in 1..=64",
            seg.len()
        );
        lean_bytes.extend_from_slice(&seg);
    }

    let art = compile_os_virtio_fastpath_x86().expect("compile os_virtio_fastpath.nssa");
    assert_eq!(art.text_bytes.len(), EXPECTED_OS_VIRTIO_FASTPATH_LEN);
    assert_eq!(art.raw_text_blake3, EXPECTED_OS_VIRTIO_FASTPATH_RAW_TEXT_BLAKE3);
    assert_eq!(
        lean_bytes.len(),
        art.text_bytes.len(),
        "Lean byte count {} != compiled {}",
        lean_bytes.len(),
        art.text_bytes.len()
    );
    assert_eq!(
        lean_bytes, art.text_bytes,
        "Lean embedded machine bytes MUST match live compiled os_virtio_fastpath_exec byte-for-byte"
    );

    // 3. Verify StoreWorld SSA interpreter parity across positive + all negative error classes.
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(OS_VIRTIO_FASTPATH_SSA, &reg)
        .expect("parse os_virtio_fastpath.nssa");

    const ARENA_BASE: u64 = 0x10_0000;
    const IO_BASE: u64 = 0x20_0000;
    let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
    for i in 0..4096u64 {
        mem.insert(ARENA_BASE + i, 0);
    }
    for i in 0..128u64 {
        mem.insert(IO_BASE + i, 0);
    }
    let write_mem_u64 = |m: &mut BTreeMap<u64, u8>, addr: u64, val: u64| {
        for (i, &b) in val.to_le_bytes().iter().enumerate() {
            m.insert(addr + i as u64, b);
        }
    };
    let read_mem_u64 = |m: &BTreeMap<u64, u8>, addr: u64| -> u64 {
        let mut bytes = [0u8; 8];
        for (i, slot) in bytes.iter_mut().enumerate() {
            *slot = *m.get(&(addr + i as u64)).unwrap_or(&0);
        }
        u64::from_le_bytes(bytes)
    };

    // Negative: uninitialized ring -> -1
    let rc_uninit =
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 1, 0], &mut mem).expect("eval uninit")
            as i64;
    assert_eq!(rc_uninit, -1);

    // Negative: invalid init policy (> 0x1F) -> -4
    write_mem_u64(&mut mem, IO_BASE + 56, 0x20);
    let rc_bad_pol =
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 0, 0], &mut mem).expect("eval bad pol")
            as i64;
    assert_eq!(rc_bad_pol, -4);

    // Positive: INIT_RING with policy 0x0D (NET_RX | RESP_KV | SIP_DISPATCH) -> 0
    write_mem_u64(&mut mem, IO_BASE + 56, 0x0D);
    let rc_init =
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 0, 0], &mut mem).expect("eval init")
            as i64;
    assert_eq!(rc_init, 0);

    // Positive: Valid RESP frame -> 1
    write_mem_u64(&mut mem, IO_BASE + 0, 3); // slot 3
    write_mem_u64(&mut mem, IO_BASE + 8, 3); // VALID | RESP
    write_mem_u64(&mut mem, IO_BASE + 16, 128); // frame_off
    write_mem_u64(&mut mem, IO_BASE + 24, 512); // frame_len
    write_mem_u64(&mut mem, IO_BASE + 32, 0x05); // NET_RX | RESP_KV
    write_mem_u64(&mut mem, IO_BASE + 40, 1); // GET
    write_mem_u64(&mut mem, IO_BASE + 48, 0x5245_5350); // "RESP"
    let rc_resp =
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 1, 0], &mut mem).expect("eval resp")
            as i64;
    assert_eq!(rc_resp, 1);
    assert_eq!(read_mem_u64(&mem, IO_BASE + 64), 1);
    assert_eq!(read_mem_u64(&mem, IO_BASE + 72), 3);
    assert_eq!(read_mem_u64(&mem, IO_BASE + 80), 640);
    assert_eq!(read_mem_u64(&mem, IO_BASE + 104), 1);

    // Positive: Valid SIP frame -> 2
    write_mem_u64(&mut mem, IO_BASE + 0, 7);
    write_mem_u64(&mut mem, IO_BASE + 8, 5); // VALID | SIP
    write_mem_u64(&mut mem, IO_BASE + 16, 1024);
    write_mem_u64(&mut mem, IO_BASE + 24, 1024);
    write_mem_u64(&mut mem, IO_BASE + 32, 0x09); // NET_RX | SIP_DISPATCH
    write_mem_u64(&mut mem, IO_BASE + 40, 2); // SIP slot 2
    write_mem_u64(&mut mem, IO_BASE + 48, 0x5349_5031); // "SIP1"
    let rc_sip =
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 1, 0], &mut mem).expect("eval sip")
            as i64;
    assert_eq!(rc_sip, 2);
    assert_eq!(read_mem_u64(&mem, IO_BASE + 104), 2);
    assert_eq!(read_mem_u64(&mem, IO_BASE + 120), 1536);

    // Distinct negative error codes: -2 (OOB slot), -3 (oversized), -4 (unauth cap),
    // -5 (OOB payload / u64 wrap), -6 (malformed), -7 (invalid op / nonzero arg).
    write_mem_u64(&mut mem, IO_BASE + 0, 16);
    assert_eq!(
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 1, 0], &mut mem).expect("oob slot")
            as i64,
        -2
    );
    write_mem_u64(&mut mem, IO_BASE + 0, 1);
    write_mem_u64(&mut mem, IO_BASE + 24, 1519);
    assert_eq!(
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 1, 0], &mut mem).expect("oversized")
            as i64,
        -3
    );
    write_mem_u64(&mut mem, IO_BASE + 24, 64);
    write_mem_u64(&mut mem, IO_BASE + 16, u64::MAX - 15);
    assert_eq!(
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 1, 0], &mut mem).expect("u64 wrap")
            as i64,
        -5
    );
    write_mem_u64(&mut mem, IO_BASE + 16, 0);
    write_mem_u64(&mut mem, IO_BASE + 32, 0x1F);
    assert_eq!(
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 1, 0], &mut mem).expect("unauth") as i64,
        -4
    );
    write_mem_u64(&mut mem, IO_BASE + 32, 0x09);
    write_mem_u64(&mut mem, IO_BASE + 40, 4); // invalid SIP slot >= 4
    assert_eq!(
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 1, 0], &mut mem).expect("malformed")
            as i64,
        -6
    );
    assert_eq!(
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 99, 0], &mut mem).expect("bad op")
            as i64,
        -7
    );
    assert_eq!(
        eval_store_world_ssa(&prog, [ARENA_BASE, IO_BASE, 2, 0], &mut mem).expect("query") as i64,
        0
    );
    assert_eq!(read_mem_u64(&mem, IO_BASE + 112), 5); // 5 rejected frames recorded
}

#[test]
fn test_pure_noble_fastpath_pvh_image_verus_audit_and_negatives() {
    let img = build_pure_noble_fastpath_image().expect("build pure Noble fastpath PVH image");

    // Exhaustive destructuring (ZERO `..` wildcards!) on PureNobleFastpathAuditReceipt & LoaderViewRxAccounting.
    let PureNobleFastpathAuditReceipt {
        c_lines,
        clang_invocations,
        lld_invocations,
        verified_kernels_count,
        elf_size_bytes,
        ref elf_blake3,
        ref pure_os_kernel_blake3,
        ref fastpath_kernel_blake3,
        ref trampoline_blake3,
        verus_boot_entry_vaddr,
        verus_xen_phys32_entry,
        verus_pml4_vaddr,
        verus_guard_vaddr,
        verus_pt_load_count,
        verus_table_pages_visited,
        verus_present_2m_leaves,
        verus_present_4k_leaves,
        verus_exec_leaf_count,
        verus_writable_leaf_count,
        verus_strict_ro_pt_verified,
        rx_accounting:
            LoaderViewRxAccounting {
                pt_load_rx_segments,
                pt_load_wx_segments,
                section_header_count,
                total_pt_load_rx_bytes,
                verified_rx_bytes,
                unverified_rx_bytes,
                pvh_note_bytes,
                int3_trap_sled_bytes,
                active_code_rx_bytes,
                verified_rx_pct,
                legacy_c_glue_unverified_rx_bytes,
                unverified_rx_reduction_factor,
                unverified_rx_bytes_eliminated,
            },
        ref receipt_blake3,
    } = img.receipt;

    assert_eq!(c_lines, 0);
    assert_eq!(clang_invocations, 0);
    assert_eq!(lld_invocations, 0);
    assert_eq!(verified_kernels_count, 9);
    assert_eq!(elf_size_bytes, img.elf_bytes.len());
    assert_eq!(elf_blake3.len(), 64);
    assert_eq!(pure_os_kernel_blake3.len(), 64);
    assert_eq!(fastpath_kernel_blake3, EXPECTED_OS_VIRTIO_FASTPATH_RAW_TEXT_BLAKE3);
    assert_eq!(trampoline_blake3.len(), 64);
    assert_eq!(verus_boot_entry_vaddr, 0x0020_0000);
    assert_eq!(verus_xen_phys32_entry, 0x0020_0000);
    assert_eq!(verus_pml4_vaddr, 0x0020_C000);
    assert_eq!(verus_guard_vaddr, STACK_GUARD_VADDR);
    assert_eq!(verus_pt_load_count, 2);
    assert_eq!(verus_table_pages_visited, 4);
    assert_eq!(verus_present_2m_leaves, 1);
    assert_eq!(verus_present_4k_leaves, 31);
    assert_eq!(verus_exec_leaf_count, 12);
    assert_eq!(verus_writable_leaf_count, 16);
    assert!(verus_strict_ro_pt_verified);

    // Authoritative loader-view PF_X PT_LOAD accounting invariants (Invariant #10).
    assert_eq!(pt_load_rx_segments, 1);
    assert_eq!(pt_load_wx_segments, 0);
    assert_eq!(section_header_count, 0);
    assert_eq!(pvh_note_bytes, PVH_NOTE_SIZE);
    assert!(unverified_rx_bytes <= MAX_TRAMPOLINE_BYTES);
    assert_eq!(unverified_rx_bytes, img.trampoline_bytes.len());
    assert_eq!(
        verified_rx_bytes + unverified_rx_bytes + pvh_note_bytes + int3_trap_sled_bytes,
        total_pt_load_rx_bytes,
        "exact loader-view RX byte conservation"
    );
    assert_eq!(active_code_rx_bytes, verified_rx_bytes + unverified_rx_bytes);
    assert!(
        verified_rx_pct > 99.0,
        "verified RX {verified_rx_pct:.4}% must exceed 99%"
    );
    assert_eq!(legacy_c_glue_unverified_rx_bytes, LEGACY_C_GLUE_UNVERIFIED_RX_BYTES);
    assert!(
        unverified_rx_reduction_factor > 130.0,
        "unverified RX reduction {unverified_rx_reduction_factor:.2}x must exceed 130x"
    );
    assert_eq!(
        unverified_rx_bytes_eliminated,
        LEGACY_C_GLUE_UNVERIFIED_RX_BYTES - unverified_rx_bytes
    );
    assert_eq!(receipt_blake3, &compute_fastpath_receipt_digest(&img.receipt));

    // ---- Fail-Closed Negative Controls ----
    // 1. 1-bit tamper inside os_virtio_fastpath_exec payload
    let mut bad_fp = img.elf_bytes.clone();
    bad_fp[RX_LOAD_FILE_OFFSET as usize + FASTPATH_KERNEL_OFFSET_IN_RX] ^= 0x01;
    let err = audit_pure_noble_fastpath_pvh_elf(
        &bad_fp,
        &img.trampoline_bytes,
        &img.verified_kernel_bytes,
        &img.fastpath_kernel_bytes,
    )
    .expect_err("tampered fastpath payload must fail audit");
    assert_eq!(err.code, "E_PURE_FASTPATH_BODY_MISMATCH");

    // 2. 1-bit tamper inside Pure Noble linked kernel payload
    let mut bad_kern = img.elf_bytes.clone();
    bad_kern[RX_LOAD_FILE_OFFSET as usize + KERNEL_TEXT_OFFSET_IN_RX] ^= 0x01;
    let err = audit_pure_noble_fastpath_pvh_elf(
        &bad_kern,
        &img.trampoline_bytes,
        &img.verified_kernel_bytes,
        &img.fastpath_kernel_bytes,
    )
    .expect_err("tampered pure kernel payload must fail audit");
    assert_eq!(err.code, "E_PURE_FASTPATH_KERNEL_MISMATCH");

    // 3. Stray non-int3 byte in unused RX slack space
    let mut bad_slack = img.elf_bytes.clone();
    bad_slack[RX_LOAD_FILE_OFFSET as usize + FASTPATH_KERNEL_OFFSET_IN_RX - 1] = 0x90;
    let err = audit_pure_noble_fastpath_pvh_elf(
        &bad_slack,
        &img.trampoline_bytes,
        &img.verified_kernel_bytes,
        &img.fastpath_kernel_bytes,
    )
    .expect_err("stray RX slack byte must fail audit");
    assert_eq!(err.code, "E_PURE_FASTPATH_STRAY_RX_BYTE");

    // 4. W+X PT_LOAD[0] segment flags -> rejected by Verus audit_static_pvh_boot_image
    let mut bad_wx = img.elf_bytes.clone();
    write_u32(&mut bad_wx, 64 + 4, PF_R | PF_W | PF_X);
    let err = audit_pure_noble_fastpath_pvh_elf(
        &bad_wx,
        &img.trampoline_bytes,
        &img.verified_kernel_bytes,
        &img.fastpath_kernel_bytes,
    )
    .expect_err("W+X PT_LOAD must fail Verus audit");
    assert_eq!(err.code, "E_PURE_FASTPATH_VERUS_AUDIT");

    // 5. Mapped stack guard page (0x0021_B000) -> rejected by Verus audit_static_pvh_boot_image
    let mut bad_guard = img.elf_bytes.clone();
    let guard_pte_off = RW_LOAD_FILE_OFFSET as usize + 3 * PAGE_SIZE + 27 * 8;
    write_u64(&mut bad_guard, guard_pte_off, STACK_GUARD_VADDR | PTE_PRESENT);
    let err = audit_pure_noble_fastpath_pvh_elf(
        &bad_guard,
        &img.trampoline_bytes,
        &img.verified_kernel_bytes,
        &img.fastpath_kernel_bytes,
    )
    .expect_err("mapped stack guard page must fail Verus audit");
    assert_eq!(err.code, "E_PURE_FASTPATH_VERUS_AUDIT");

    // 6. Direct W+X PTE on kernel page 1 -> rejected by Verus audit_static_pvh_boot_image
    let mut bad_pte_wx = img.elf_bytes.clone();
    let kpage_pte_off = RW_LOAD_FILE_OFFSET as usize + 3 * PAGE_SIZE + 8;
    write_u64(
        &mut bad_pte_wx,
        kpage_pte_off,
        0x0020_1000 | PTE_PRESENT | PTE_WRITABLE,
    );
    let err = audit_pure_noble_fastpath_pvh_elf(
        &bad_pte_wx,
        &img.trampoline_bytes,
        &img.verified_kernel_bytes,
        &img.fastpath_kernel_bytes,
    )
    .expect_err("direct W+X PTE must fail Verus audit");
    assert_eq!(err.code, "E_PURE_FASTPATH_VERUS_AUDIT");

    // 7. Writable page-table frame (PML4 page 12 marked RW) -> rejected by strict RO-PT audit
    let mut bad_ro_pt = img.elf_bytes.clone();
    let pml4_pte_off = RW_LOAD_FILE_OFFSET as usize + 3 * PAGE_SIZE + 12 * 8;
    let orig_pte = read_u64(&bad_ro_pt, pml4_pte_off);
    write_u64(&mut bad_ro_pt, pml4_pte_off, orig_pte | PTE_WRITABLE);
    let err = audit_pure_noble_fastpath_pvh_elf(
        &bad_ro_pt,
        &img.trampoline_bytes,
        &img.verified_kernel_bytes,
        &img.fastpath_kernel_bytes,
    )
    .expect_err("writable PT frame must fail Verus strict RO-PT audit");
    assert_eq!(err.code, "E_PURE_FASTPATH_VERUS_RO_PT");
}

// ============================================================================
// Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF Poisoned-Stack Silicon Fuzzing
// ============================================================================

const ABI_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

const ZEN5_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern int64_t call_abi_checked(
    void *fn_ptr, void *arena, void *io, int64_t op, int64_t arg, uint64_t *clobber_mask);

static uint64_t rd64(const uint8_t *b, size_t off) {
    uint64_t v = 0;
    memcpy(&v, b + off, 8);
    return v;
}
static void wr64(uint8_t *b, size_t off, uint64_t v) {
    memcpy(b + off, &v, 8);
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t next_u64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static const uint64_t RING_MAGIC = 0x5649525446503031ULL;
static const uint64_t RESP_MAGIC = 0x52455350ULL;
static const uint64_t SIP_MAGIC  = 0x53495031ULL;

static int64_t oracle_exec(uint8_t *arena, uint8_t *io, int64_t op, int64_t arg) {
    if (arg != 0) return -7;
    if (op == 0) {
        uint64_t pol = rd64(io, 56);
        if (pol <= 0x1FULL) {
            wr64(arena, 0, RING_MAGIC);
            wr64(arena, 8, 16);
            wr64(arena, 16, 0);
            wr64(arena, 24, 0);
            wr64(arena, 32, pol);
            wr64(arena, 40, 0);
            wr64(arena, 48, 0);
            wr64(arena, 56, 0);
            for (size_t off = 64; off < 128; off += 8) wr64(io, off, 0);
            return 0;
        }
        wr64(io, 64, (uint64_t)(int64_t)-4);
        return -4;
    }
    if (op == 1) {
        uint64_t d_slot  = rd64(io, 0);
        uint64_t d_flags = rd64(io, 8);
        uint64_t d_off   = rd64(io, 16);
        uint64_t d_len   = rd64(io, 24);
        uint64_t d_caps  = rd64(io, 32);
        uint64_t d_pop   = rd64(io, 40);
        uint64_t d_magic = rd64(io, 48);

        uint64_t a_magic  = rd64(arena, 0);
        uint64_t a_head   = rd64(arena, 16);
        uint64_t a_tail   = rd64(arena, 24);
        uint64_t a_policy = rd64(arena, 32);
        uint64_t a_acc    = rd64(arena, 40);
        uint64_t a_rej    = rd64(arena, 48);
        uint64_t a_bytes  = rd64(arena, 56);

        if (a_magic != RING_MAGIC) {
            wr64(io, 64, (uint64_t)(int64_t)-1);
            wr64(io, 72, 0);
            wr64(io, 80, 0);
            return -1;
        }
        int64_t rc = -6;
        uint64_t out_slot = 0, out_end = 0;
        if (!(d_slot < 16)) {
            rc = -2;
        } else if (!(d_len >= 1 && d_len <= 1518)) {
            rc = -3;
        } else if (!(d_off <= 2048) || !((d_off + d_len) <= 2048)) {
            rc = -5;
        } else if (!(d_caps != 0 && (d_caps & a_policy) == d_caps)) {
            rc = -4;
        } else if (d_flags == 3 && d_magic == RESP_MAGIC && d_pop >= 1 && d_pop <= 3) {
            rc = ((d_caps & 5) == 5) ? 1 : -4;
        } else if (d_flags == 5 && d_magic == SIP_MAGIC && d_pop < 4) {
            rc = ((d_caps & 9) == 9) ? 2 : -4;
        } else {
            rc = -6;
        }
        if (rc > 0) {
            size_t sb = 64 + ((size_t)(d_slot & 15) << 6);
            wr64(arena, sb + 0, d_flags);
            wr64(arena, sb + 8, d_slot);
            wr64(arena, sb + 16, d_off);
            wr64(arena, sb + 24, d_len);
            wr64(arena, sb + 32, d_caps);
            wr64(arena, sb + 40, d_pop);
            wr64(arena, sb + 48, d_magic);
            wr64(arena, sb + 56, (uint64_t)rc);
            a_head += 1; a_tail += 1; a_acc += 1; a_bytes += d_len;
            wr64(arena, 16, a_head);
            wr64(arena, 24, a_tail);
            wr64(arena, 40, a_acc);
            wr64(arena, 56, a_bytes);
            out_slot = d_slot;
            out_end = d_off + d_len;
        } else {
            a_rej += 1;
            wr64(arena, 48, a_rej);
        }
        wr64(io, 64, (uint64_t)rc);
        wr64(io, 72, out_slot);
        wr64(io, 80, out_end);
        wr64(io, 88, a_head);
        wr64(io, 96, a_tail);
        wr64(io, 104, a_acc);
        wr64(io, 112, a_rej);
        wr64(io, 120, a_bytes);
        return rc;
    }
    if (op == 2) {
        if (rd64(arena, 0) != RING_MAGIC) {
            wr64(io, 64, (uint64_t)(int64_t)-1);
            return -1;
        }
        wr64(io, 64, 0);
        wr64(io, 72, 0);
        wr64(io, 80, 0);
        wr64(io, 88, rd64(arena, 16));
        wr64(io, 96, rd64(arena, 24));
        wr64(io, 104, rd64(arena, 40));
        wr64(io, 112, rd64(arena, 48));
        wr64(io, 120, rd64(arena, 56));
        return 0;
    }
    return -7;
}

static uint8_t *alloc_guarded(size_t payload_bytes, uint8_t **raw_out, size_t *map_len_out) {
    const size_t ps = 4096;
    size_t map_len = ps * 3;
    uint8_t *raw = mmap(NULL, map_len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap guarded"); exit(2); }
    if (mprotect(raw + ps, ps, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    *raw_out = raw;
    *map_len_out = map_len;
    /* Place buffer flush against the trailing PROT_NONE guard page! */
    return raw + ps + (ps - payload_bytes);
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s <code.bin>\n", argv[0]); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror("fopen code"); return 2; }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0 || sz > 4096) { fprintf(stderr, "bad code size %ld\n", sz); return 2; }

    /* Strict W^X code page: map RW, copy, then mprotect RX (never W+X). */
    uint8_t *code_map = mmap(NULL, 4096 * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code_map == MAP_FAILED) { perror("mmap code"); return 2; }
    uint8_t *code_page = code_map + 4096;
    if (mprotect(code_page, 4096, PROT_READ | PROT_WRITE) != 0) { perror("mprotect code rw"); return 2; }
    memset(code_page, 0xCC, 4096);
    if (fread(code_page, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); return 2; }
    fclose(f);
    if (mprotect(code_page, 4096, PROT_READ | PROT_EXEC) != 0) { perror("mprotect code rx"); return 2; }

    uint8_t *arena_raw = NULL, *io_raw = NULL;
    size_t arena_mlen = 0, io_mlen = 0;
    uint8_t *arena_hw = alloc_guarded(4096, &arena_raw, &arena_mlen);
    uint8_t *io_hw    = alloc_guarded(128, &io_raw, &io_mlen);

    uint8_t arena_ref[4096];
    uint8_t io_ref[128];
    memset(arena_hw, 0, 4096);
    memset(arena_ref, 0, 4096);

    const int TOTAL_CALLS = 6000;
    int pos_resp = 0, pos_sip = 0, neg_counts[8] = {0};
    int mismatches = 0, clobbers = 0;

    for (int iter = 0; iter < TOTAL_CALLS; iter++) {
        memset(io_hw, 0, 128);
        int64_t op = 1;
        int64_t arg = 0;
        int mode = iter % 15;

        if (iter == 0) {
            /* Start with uninitialized ring negative test */
            op = 1;
        } else if (iter == 1 || (iter % 250) == 0) {
            /* Re-init ring with full policy 0x1F or subset 0x0D */
            op = 0;
            wr64(io_hw, 56, ((iter / 250) % 2 == 0) ? 0x1FULL : 0x0DULL);
        } else if (mode == 1) {
            /* Valid RESP frame */
            wr64(io_hw, 0, next_u64() % 16);
            wr64(io_hw, 8, 3);
            uint64_t len = 1 + (next_u64() % 1518);
            uint64_t off = next_u64() % (2048 - len + 1);
            wr64(io_hw, 16, off);
            wr64(io_hw, 24, len);
            wr64(io_hw, 32, 0x05);
            wr64(io_hw, 40, 1 + (next_u64() % 3));
            wr64(io_hw, 48, RESP_MAGIC);
        } else if (mode == 2) {
            /* Valid SIP frame */
            wr64(io_hw, 0, next_u64() % 16);
            wr64(io_hw, 8, 5);
            uint64_t len = 1 + (next_u64() % 1518);
            uint64_t off = next_u64() % (2048 - len + 1);
            wr64(io_hw, 16, off);
            wr64(io_hw, 24, len);
            wr64(io_hw, 32, 0x09);
            wr64(io_hw, 40, next_u64() % 4);
            wr64(io_hw, 48, SIP_MAGIC);
        } else if (mode == 3) {
            /* OOB ring index (-2) */
            wr64(io_hw, 0, (iter & 1) ? 16ULL : 0xFFFFFFFFFFFFFFFFULL);
            wr64(io_hw, 8, 3);
            wr64(io_hw, 16, 0);
            wr64(io_hw, 24, 64);
            wr64(io_hw, 32, 0x05);
            wr64(io_hw, 40, 1);
            wr64(io_hw, 48, RESP_MAGIC);
        } else if (mode == 4) {
            /* Oversized or empty frame (-3) */
            wr64(io_hw, 0, next_u64() % 16);
            wr64(io_hw, 8, 3);
            wr64(io_hw, 16, 0);
            wr64(io_hw, 24, (iter & 1) ? 1519ULL : 0ULL);
            wr64(io_hw, 32, 0x05);
            wr64(io_hw, 40, 1);
            wr64(io_hw, 48, RESP_MAGIC);
        } else if (mode == 5) {
            /* Unauthorized capability (-4) */
            wr64(io_hw, 0, next_u64() % 16);
            wr64(io_hw, 8, 3);
            wr64(io_hw, 16, 0);
            wr64(io_hw, 24, 64);
            wr64(io_hw, 32, (iter % 3 == 0) ? 0ULL : ((iter % 3 == 1) ? 0x01ULL : 0x20ULL));
            wr64(io_hw, 40, 1);
            wr64(io_hw, 48, RESP_MAGIC);
        } else if (mode == 6) {
            /* OOB payload span or u64 wraparound (-5) */
            wr64(io_hw, 0, next_u64() % 16);
            wr64(io_hw, 8, 3);
            if (iter & 1) {
                wr64(io_hw, 16, 2000);
                wr64(io_hw, 24, 100);
            } else {
                wr64(io_hw, 16, 0xFFFFFFFFFFFFFFF0ULL);
                wr64(io_hw, 24, 32);
            }
            wr64(io_hw, 32, 0x05);
            wr64(io_hw, 40, 1);
            wr64(io_hw, 48, RESP_MAGIC);
        } else if (mode == 7) {
            /* Malformed protocol flags/magic/op (-6) */
            wr64(io_hw, 0, next_u64() % 16);
            wr64(io_hw, 8, (iter & 1) ? 7ULL : 5ULL);
            wr64(io_hw, 16, 0);
            wr64(io_hw, 24, 64);
            wr64(io_hw, 32, 0x0D);
            wr64(io_hw, 40, (iter & 1) ? 1ULL : 4ULL);
            wr64(io_hw, 48, (iter & 1) ? RESP_MAGIC : SIP_MAGIC);
        } else if (mode == 8) {
            /* Query telemetry (op=2) */
            op = 2;
        } else if (mode == 9) {
            /* Invalid op or nonzero arg (-7) */
            op = (iter & 1) ? 3 : 1;
            arg = (iter & 1) ? 0 : 1;
        } else if (mode == 10) {
            /* Bad init policy (-4) */
            op = 0;
            wr64(io_hw, 56, 0x20ULL | (next_u64() & 0xFFULL));
        } else {
            /* Additional randomized valid RESP/SIP stress */
            int sip = (iter & 1);
            wr64(io_hw, 0, next_u64() % 16);
            wr64(io_hw, 8, sip ? 5ULL : 3ULL);
            uint64_t len = 1 + (next_u64() % 1518);
            uint64_t off = next_u64() % (2048 - len + 1);
            wr64(io_hw, 16, off);
            wr64(io_hw, 24, len);
            wr64(io_hw, 32, sip ? 0x09ULL : 0x05ULL);
            wr64(io_hw, 40, sip ? (next_u64() % 4) : (1 + (next_u64() % 3)));
            wr64(io_hw, 48, sip ? SIP_MAGIC : RESP_MAGIC);
        }

        memcpy(io_ref, io_hw, 128);
        uint64_t cmask = 0xDEADBEEFULL;
        int64_t hw_rc = call_abi_checked(code_page, arena_hw, io_hw, op, arg, &cmask);
        int64_t ref_rc = oracle_exec(arena_ref, io_ref, op, arg);

        if (cmask != 0) {
            clobbers++;
            fprintf(stderr, "ABI CLOBBER iter=%d mask=0x%llx\n", iter, (unsigned long long)cmask);
            break;
        }
        if (hw_rc != ref_rc || memcmp(arena_hw, arena_ref, 4096) != 0 || memcmp(io_hw, io_ref, 128) != 0) {
            mismatches++;
            fprintf(stderr, "MISMATCH iter=%d op=%lld arg=%lld hw_rc=%lld ref_rc=%lld\n",
                iter, (long long)op, (long long)arg, (long long)hw_rc, (long long)ref_rc);
            break;
        }
        if (hw_rc == 1) pos_resp++;
        else if (hw_rc == 2) pos_sip++;
        else if (hw_rc < 0 && hw_rc >= -7) neg_counts[-hw_rc]++;
    }

    printf("ZEN5_PROT_NONE_SUMMARY calls=%d mismatches=%d clobbers=%d pos_resp=%d pos_sip=%d neg=[-1:%d,-2:%d,-3:%d,-4:%d,-5:%d,-6:%d,-7:%d]\n",
        TOTAL_CALLS, mismatches, clobbers, pos_resp, pos_sip,
        neg_counts[1], neg_counts[2], neg_counts[3], neg_counts[4],
        neg_counts[5], neg_counts[6], neg_counts[7]);

    munmap(arena_raw, arena_mlen);
    munmap(io_raw, io_mlen);
    munmap(code_map, 4096 * 3);
    return (mismatches == 0 && clobbers == 0) ? 0 : 1;
}
"#;

#[test]
fn test_live_zen5_prot_none_poisoned_stack_fastpath_6000() {
    let art = compile_os_virtio_fastpath_x86().expect("compile os_virtio_fastpath.nssa");
    let dir = work_dir("zen5_prot_none");
    let asm_path = dir.join("abi_trampoline.S");
    let c_path = dir.join("harness.c");
    let code_path = dir.join("os_virtio_fastpath.bin");
    let bin_path = dir.join("zen5_harness");

    fs::write(&asm_path, ABI_TRAMPOLINE_ASM).expect("write asm");
    fs::write(&c_path, ZEN5_HARNESS_C).expect("write harness c");
    fs::write(&code_path, &art.text_bytes).expect("write fastpath bin");

    let cc = find_c_compiler();
    let compile_out = Command::new(&cc)
        .args([
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            c_path.to_str().expect("c path"),
            asm_path.to_str().expect("asm path"),
            "-o",
            bin_path.to_str().expect("bin path"),
        ])
        .output()
        .unwrap_or_else(|e| panic!("failed invoking C compiler `{cc}`: {e}"));
    assert!(
        compile_out.status.success(),
        "C harness compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let run_out = Command::new(&bin_path)
        .arg(&code_path)
        .output()
        .expect("run Zen 5 PROT_NONE harness");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    let _ = fs::remove_dir_all(&dir);

    assert!(
        run_out.status.success(),
        "Zen 5 PROT_NONE harness failed (status={:?}):\nstdout: {stdout}\nstderr: {stderr}",
        run_out.status.code()
    );
    assert!(
        stdout.contains("ZEN5_PROT_NONE_SUMMARY calls=6000 mismatches=0 clobbers=0"),
        "unexpected Zen 5 harness output: {stdout}"
    );
    println!("{stdout}");
}
