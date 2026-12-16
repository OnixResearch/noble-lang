#![forbid(unsafe_code)]
//! Wave 54 Track 3 E2E Verification:
//! 1. Canonical `NSTO` v1 binary emission for real x86-64 (`store_world_regalloc`) and
//!    AArch64 (`aarch64_lower`) kernel bundles — ZERO ELF64 `ET_DYN` / `PT_DYNAMIC` / `ld.so`.
//! 2. Two-level `ArtifactBaseTable` + cross-artifact caller stub emission (`RipRelativeBaseSlot`
//!    and `BaseTableRegister`) + fail-closed zero-rebuild hot-swap subsumption (`c_new ⊑ c_old`).
//! 3. Live AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` poisoned-stack execution of real
//!    compiled x86-64 `NSTO` v1 artifacts (`>= 5,000` v1 calls + live zero-rebuild atomic
//!    hot-swap `body_offset = 64 -> 192` with `0` caller bytes changed + `>= 2,500` v2 calls +
//!    forked `SIGSEGV` negative controls on RO `ArtifactBaseTable`, `PROT_NONE` data guard,
//!    and retired v1 RX page).
//! 4. Deterministic `O(artifacts)` vs `O(symbols)` scaling benchmark across
//!    `S = 16, 256, 1024, 4096` entries over `K = 4` artifacts.

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use noble_lower::aarch64_lower::BuiltinAarch64Kernel;
use noble_lower::store_linked_emit::{
    compute_nsto_artifact_blake3, compute_nsto_code_blake3, emit_aarch64_caller_stub,
    emit_aarch64_nsto_from_builtins, emit_nsto_v1, emit_x86_caller_stub,
    emit_x86_nsto_from_store_world_sources, emit_x86_rip_caller_nsto_artifact,
    emit_x86_scaling_nsto_artifact, parse_and_check_nsto_v1, ArtifactBaseTable, CallerStubSpec,
    NstoDepSpec, NstoDigest, NstoEntryInput, NstoIsa, StoreLinkedBundle, X86CallerStubMode,
    X86NstoKernelBuildMode, X86StoreWorldNstoInput, COMPILER_TRUST_ROLE_UNTRUSTED,
    NSTO_BUNDLE_SCHEMA, NSTO_HEADER_SIZE, NSTO_MAGIC, NSTO_PAGE_SIZE, NSTO_TRAMPOLINE_STRIDE,
    NSTO_VERSION,
};
use noble_lower::x86_typed::{Gpr, RegAllocInst};
use noble_verify_core::store_linked::{
    compute_nsto_artifact_blake3 as core_compute_nsto_artifact_blake3,
    compute_nsto_code_blake3 as core_compute_nsto_code_blake3, parse_and_verify_nsto,
    parse_and_verify_nsto_pinned, ArtifactBaseTableCore,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn read_crypto_kernel(name: &str) -> String {
    let path = repo_root().join(format!("kernels/crypto/{name}.nssa"));
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", path.display()))
}

fn minimal_x86_ret_body(ret_imm: u32) -> Vec<u8> {
    let mut body = Vec::with_capacity(8);
    RegAllocInst::MovImm32Z {
        dst: Gpr::Rax,
        imm: ret_imm,
    }
    .encode(&mut body)
    .expect("encode MovImm32Z");
    RegAllocInst::Ret.encode(&mut body).expect("encode Ret");
    body
}

#[test]
fn nsto_v1_wire_format_x86_and_aarch64_real_kernels_and_zero_elf_dyn() {
    let src_ct = read_crypto_kernel("rfc8439_ct_verify");
    let src_sel = read_crypto_kernel("mlkem1024_ct_select");
    let src_gate = read_crypto_kernel("ml_dsa87_verify_gate");
    let src_chacha = read_crypto_kernel("chacha20_block");

    let c_ct = NstoDigest::derive_contract_id("rfc8439_ct_verify", "crypto/v1");
    let c_sel = NstoDigest::derive_contract_id("mlkem1024_ct_select", "crypto/v1");
    let c_gate = NstoDigest::derive_contract_id("ml_dsa87_verify_gate", "crypto/v1");
    let c_chacha = NstoDigest::derive_contract_id("chacha20_block", "crypto/v1");

    let inputs = [
        X86StoreWorldNstoInput {
            symbol_name: "rfc8439_ct_verify",
            contract_id: c_ct,
            ssa_source: &src_ct,
            cap_mask: 0x000F,
            build_mode: X86NstoKernelBuildMode::RegallocBaseline,
        },
        X86StoreWorldNstoInput {
            symbol_name: "mlkem1024_ct_select",
            contract_id: c_sel,
            ssa_source: &src_sel,
            cap_mask: 0x000F,
            build_mode: X86NstoKernelBuildMode::RegallocBaseline,
        },
        X86StoreWorldNstoInput {
            symbol_name: "ml_dsa87_verify_gate",
            contract_id: c_gate,
            ssa_source: &src_gate,
            cap_mask: 0x000F,
            build_mode: X86NstoKernelBuildMode::RegallocBaseline,
        },
        X86StoreWorldNstoInput {
            symbol_name: "chacha20_block",
            contract_id: c_chacha,
            ssa_source: &src_chacha,
            cap_mask: 0x001F,
            build_mode: X86NstoKernelBuildMode::RegallocBaseline,
        },
    ];

    let (x86_art, compiled) =
        emit_x86_nsto_from_store_world_sources(Vec::new(), &inputs).expect("emit x86 NSTO");
    assert_eq!(compiled.len(), 4);
    assert_eq!(x86_art.schema, NSTO_BUNDLE_SCHEMA);
    assert_eq!(x86_art.compiler_trust_role, COMPILER_TRUST_ROLE_UNTRUSTED);
    assert!(!x86_art.execution_admitted);
    assert!(!x86_art.independent_kernel_verified);
    assert_eq!(x86_art.isa, NstoIsa::X86_64Baseline);
    assert_eq!(&x86_art.nsto_bytes[0..8], &NSTO_MAGIC);
    assert_ne!(&x86_art.nsto_bytes[0..4], b"\x7fELF");
    assert_eq!(
        u32::from_le_bytes(x86_art.nsto_bytes[8..12].try_into().expect("ver")),
        NSTO_VERSION
    );
    assert_eq!(
        u32::from_le_bytes(x86_art.nsto_bytes[12..16].try_into().expect("flags")),
        0
    );
    assert_eq!(
        u32::from_le_bytes(x86_art.nsto_bytes[16..20].try_into().expect("isa")),
        3
    );
    assert_eq!(
        u32::from_le_bytes(x86_art.nsto_bytes[20..24].try_into().expect("entries")),
        4
    );
    assert_eq!(
        u32::from_le_bytes(x86_art.nsto_bytes[24..28].try_into().expect("deps")),
        0
    );
    assert_eq!(
        u32::from_le_bytes(x86_art.nsto_bytes[28..32].try_into().expect("stride")),
        NSTO_TRAMPOLINE_STRIDE
    );
    assert_eq!(
        x86_art.code_offset + x86_art.code_len,
        x86_art.nsto_bytes.len() as u64
    );
    assert_eq!(
        x86_art.artifact_blake3,
        compute_nsto_artifact_blake3(&x86_art.nsto_bytes)
    );
    assert_eq!(
        x86_art.code_blake3,
        compute_nsto_code_blake3(&x86_art.rx_code_bytes)
    );
    assert_ne!(x86_art.artifact_blake3, x86_art.code_blake3);
    let core_x86 = parse_and_verify_nsto_pinned(
        &x86_art.nsto_bytes,
        x86_art.artifact_blake3.as_bytes(),
    )
    .expect("noble-verify-core must verify x86_art");
    assert_eq!(core_x86.code_blake3(), *x86_art.code_blake3.as_bytes());
    assert_eq!(core_x86.unverified_code_bytes(), 0);

    // Check every fixed 8-byte x86-64 trampoline: [0xE9, rel32_le, 0xCC, 0xCC, 0xCC] — ZERO 0xFF!
    for (idx, rec) in x86_art.entries.iter().enumerate() {
        let off = idx * 8;
        let slot = &x86_art.rx_code_bytes[off..off + 8];
        assert_eq!(slot[0], 0xE9, "slot {idx} must be direct jmp rel32");
        assert_ne!(slot[0], 0xFF, "slot {idx} must NEVER use 0xFF indirect jump");
        assert_eq!(&slot[5..8], &[0xCC, 0xCC, 0xCC]);
        let rel32 = i32::from_le_bytes([slot[1], slot[2], slot[3], slot[4]]);
        assert_eq!(off as i64 + 5 + i64::from(rel32), i64::from(rec.body_offset));
    }

    // Check real AArch64 bundle with all 10 production built-in kernels (`isa_wire_id = 4`).
    let (a64_art, lowered) =
        emit_aarch64_nsto_from_builtins(Vec::new(), &BuiltinAarch64Kernel::ALL, 0x0007)
            .expect("emit aarch64 NSTO");
    assert_eq!(lowered.len(), 10);
    assert_eq!(a64_art.isa, NstoIsa::Aarch64Neon);
    assert!(!a64_art.execution_admitted);
    assert!(!a64_art.independent_kernel_verified);
    assert_eq!(
        u32::from_le_bytes(a64_art.nsto_bytes[16..20].try_into().expect("isa")),
        4
    );
    assert_eq!(
        u32::from_le_bytes(a64_art.nsto_bytes[20..24].try_into().expect("entries")),
        10
    );
    assert_eq!(
        a64_art.artifact_blake3,
        compute_nsto_artifact_blake3(&a64_art.nsto_bytes)
    );
    assert_eq!(
        a64_art.code_blake3,
        compute_nsto_code_blake3(&a64_art.rx_code_bytes)
    );
    let core_a64 = parse_and_verify_nsto_pinned(
        &a64_art.nsto_bytes,
        a64_art.artifact_blake3.as_bytes(),
    )
    .expect("noble-verify-core must verify a64_art");
    assert_eq!(core_a64.code_blake3(), *a64_art.code_blake3.as_bytes());
    assert_eq!(core_a64.unverified_code_bytes(), 0);
    for (idx, rec) in a64_art.entries.iter().enumerate() {
        let off = idx * 8;
        let slot = &a64_art.rx_code_bytes[off..off + 8];
        assert_eq!(
            &slot[4..8],
            &[0x00, 0x00, 0x20, 0xD4],
            "AArch64 slot {idx} trailing word must be BRK #0"
        );
        let b_word = u32::from_le_bytes([slot[0], slot[1], slot[2], slot[3]]);
        assert_eq!(b_word >> 26, 0b000101, "AArch64 slot {idx} must be B imm26");
        let imm26 = b_word & 0x03FF_FFFF;
        assert_eq!(off as u32 + imm26 * 4, rec.body_offset);
    }

    // Verify AArch64 and x86-64 caller stub LAP roundtrip & fail-closed register checks.
    let a64_stub = emit_aarch64_caller_stub(3, 9).expect("emit aarch64 caller stub");
    assert!(a64_stub.lap_roundtrip_verified);
    assert_eq!(a64_stub.isa, NstoIsa::Aarch64Neon);
    assert_eq!(a64_stub.stub_byte_len % 4, 0);

    let x86_reg_stub = emit_x86_caller_stub(
        X86CallerStubMode::BaseTableRegister {
            base_table_reg_enc: Gpr::R8.enc(),
        },
        0,
        2,
    )
    .expect("emit x86 register stub");
    assert!(x86_reg_stub.lap_roundtrip_verified);

    let bad_rax = emit_x86_caller_stub(
        X86CallerStubMode::BaseTableRegister {
            base_table_reg_enc: Gpr::Rax.enc(),
        },
        0,
        0,
    )
    .expect_err("rax cannot be base table register");
    assert_eq!(bad_rax.code(), "E_NSTO_INVALID_STUB_REG");

    let bad_rsp = emit_x86_caller_stub(
        X86CallerStubMode::BaseTableRegister {
            base_table_reg_enc: Gpr::Rsp.enc(),
        },
        0,
        0,
    )
    .expect_err("rsp cannot be base table register");
    assert_eq!(bad_rsp.code(), "E_NSTO_INVALID_STUB_REG");
}

#[test]
fn nsto_hotswap_subsumption_accepts_shifted_body_offset_and_rejects_violations() {
    let src_ct = read_crypto_kernel("rfc8439_ct_verify");
    let src_sel = read_crypto_kernel("mlkem1024_ct_select");
    let src_gate = read_crypto_kernel("ml_dsa87_verify_gate");

    // Build Dependency v1 with 8 entries -> trampoline table = 64 B -> slot 0 body_offset == 64!
    let mut v1_entries: Vec<NstoEntryInput> = Vec::new();
    let base_contracts: Vec<NstoDigest> = (0..24)
        .map(|i| NstoDigest::derive_contract_id(&format!("dep_fn_{i}"), "hotswap-contract/v1"))
        .collect();

    let (real_v1, _) = emit_x86_nsto_from_store_world_sources(
        Vec::new(),
        &[
            X86StoreWorldNstoInput {
                symbol_name: "rfc8439_ct_verify",
                contract_id: base_contracts[0],
                ssa_source: &src_ct,
                cap_mask: 0x00FF,
                build_mode: X86NstoKernelBuildMode::RegallocBaseline,
            },
            X86StoreWorldNstoInput {
                symbol_name: "mlkem1024_ct_select",
                contract_id: base_contracts[1],
                ssa_source: &src_sel,
                cap_mask: 0x00FF,
                build_mode: X86NstoKernelBuildMode::RegallocBaseline,
            },
            X86StoreWorldNstoInput {
                symbol_name: "ml_dsa87_verify_gate",
                contract_id: base_contracts[2],
                ssa_source: &src_gate,
                cap_mask: 0x00FF,
                build_mode: X86NstoKernelBuildMode::RegallocBaseline,
            },
        ],
    )
    .expect("compile v1 real kernels");

    for i in 0..3 {
        let rec = &real_v1.entries[i];
        let b_start = rec.body_offset as usize;
        let b_end = b_start + rec.body_len as usize;
        v1_entries.push(NstoEntryInput {
            symbol_name: rec.symbol_name.clone(),
            contract_id: base_contracts[i],
            body_bytes: real_v1.rx_code_bytes[b_start..b_end].to_vec(),
            stack_bound_bytes: rec.stack_bound_bytes.max(64),
            cap_mask: 0x00FF,
        });
    }
    for i in 3..8 {
        v1_entries.push(NstoEntryInput {
            symbol_name: format!("dep_fn_{i}"),
            contract_id: base_contracts[i],
            body_bytes: minimal_x86_ret_body(100 + i as u32),
            stack_bound_bytes: 32,
            cap_mask: 0x00FF,
        });
    }
    let dep_v1 = emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), v1_entries).expect("emit dep_v1");
    assert_eq!(dep_v1.entries[0].body_offset, 64);

    // Build Dependency v2 with 24 entries -> trampoline table = 192 B -> slot 0 body_offset == 192!
    // Uses rewrite_opt optimized bodies + tighter capabilities (0x003F ⊆ 0x00FF) and <= stack.
    let (real_v2, _) = emit_x86_nsto_from_store_world_sources(
        Vec::new(),
        &[
            X86StoreWorldNstoInput {
                symbol_name: "rfc8439_ct_verify",
                contract_id: base_contracts[0],
                ssa_source: &src_ct,
                cap_mask: 0x003F,
                build_mode: X86NstoKernelBuildMode::RewriteOptimized,
            },
            X86StoreWorldNstoInput {
                symbol_name: "mlkem1024_ct_select",
                contract_id: base_contracts[1],
                ssa_source: &src_sel,
                cap_mask: 0x003F,
                build_mode: X86NstoKernelBuildMode::RewriteOptimized,
            },
            X86StoreWorldNstoInput {
                symbol_name: "ml_dsa87_verify_gate",
                contract_id: base_contracts[2],
                ssa_source: &src_gate,
                cap_mask: 0x003F,
                build_mode: X86NstoKernelBuildMode::RewriteOptimized,
            },
        ],
    )
    .expect("compile v2 rewrite_opt kernels");

    let mut v2_entries: Vec<NstoEntryInput> = Vec::new();
    for i in 0..3 {
        let rec = &real_v2.entries[i];
        let b_start = rec.body_offset as usize;
        let b_end = b_start + rec.body_len as usize;
        v2_entries.push(NstoEntryInput {
            symbol_name: rec.symbol_name.clone(),
            contract_id: base_contracts[i],
            body_bytes: real_v2.rx_code_bytes[b_start..b_end].to_vec(),
            stack_bound_bytes: rec.stack_bound_bytes.min(dep_v1.entries[i].stack_bound_bytes),
            cap_mask: 0x003F,
        });
    }
    for i in 3..24 {
        v2_entries.push(NstoEntryInput {
            symbol_name: format!("dep_fn_{i}"),
            contract_id: base_contracts[i],
            body_bytes: minimal_x86_ret_body(200 + i as u32),
            stack_bound_bytes: 16,
            cap_mask: 0x003F,
        });
    }
    let dep_v2 = emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), v2_entries.clone())
        .expect("emit dep_v2");
    assert_eq!(dep_v2.entries[0].body_offset, 192);
    assert_ne!(dep_v1.artifact_blake3, dep_v2.artifact_blake3);

    let abi_id = NstoDigest::derive_abi_id(NstoIsa::X86_64Baseline, "sysv-store-world/v1");
    let mut table = ArtifactBaseTable::new();
    let dep_slot = table
        .register_artifact(&dep_v1, abi_id, 0x1000_0000)
        .expect("register dep_v1");
    assert_eq!(dep_slot, 0);
    assert_eq!(
        table.resolve_trampoline_addr(0, 2).expect("resolve slot 2"),
        0x1000_0000 + 16
    );

    // Negative control 1: capability escalation (`E_NSTO_HOTSWAP_CAP_ESCALATION`).
    let mut bad_cap_entries = v2_entries.clone();
    bad_cap_entries[1].cap_mask = 0x01FF; // bit 8 escalated beyond 0x00FF!
    let bad_cap_art =
        emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), bad_cap_entries).expect("emit bad_cap");
    let cap_err = table
        .plan_zero_rebuild_hotswap(0, &bad_cap_art, 0x2000_0000)
        .expect_err("must reject capability escalation");
    assert_eq!(cap_err.code(), "E_NSTO_HOTSWAP_CAP_ESCALATION");

    // Negative control 2: stack widening (`E_NSTO_HOTSWAP_STACK_WIDENED`).
    let mut bad_stack_entries = v2_entries.clone();
    bad_stack_entries[0].stack_bound_bytes = dep_v1.entries[0].stack_bound_bytes + 16;
    let bad_stack_art = emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), bad_stack_entries)
        .expect("emit bad_stack");
    let stack_err = table
        .plan_zero_rebuild_hotswap(0, &bad_stack_art, 0x2000_0000)
        .expect_err("must reject stack widening");
    assert_eq!(stack_err.code(), "E_NSTO_HOTSWAP_STACK_WIDENED");

    // Negative control 3: contract mismatch (`E_NSTO_HOTSWAP_CONTRACT_MISMATCH`).
    let mut bad_contract_entries = v2_entries.clone();
    bad_contract_entries[2].contract_id =
        NstoDigest::derive_contract_id("forged_contract", "evil/v1");
    let bad_contract_art = emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), bad_contract_entries)
        .expect("emit bad_contract");
    let contract_err = table
        .plan_zero_rebuild_hotswap(0, &bad_contract_art, 0x2000_0000)
        .expect_err("must reject contract mismatch");
    assert_eq!(contract_err.code(), "E_NSTO_HOTSWAP_CONTRACT_MISMATCH");

    // Negative control 4: entry shrink (`E_NSTO_HOTSWAP_ENTRY_SHRINK`).
    let shrunk_art = emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), v2_entries[0..4].to_vec())
        .expect("emit shrunk");
    let shrink_err = table
        .plan_zero_rebuild_hotswap(0, &shrunk_art, 0x2000_0000)
        .expect_err("must reject entry count shrink");
    assert_eq!(shrink_err.code(), "E_NSTO_HOTSWAP_ENTRY_SHRINK");

    // Negative control 5: tamper trampoline with indirect 0xFF gadget -> fail-closed!
    let mut forged = dep_v2.nsto_bytes.clone();
    let tramp0_off = dep_v2.code_offset as usize;
    forged[tramp0_off] = 0xFF;
    forged[tramp0_off + 1] = 0xE0;
    let tamper_err = parse_and_check_nsto_v1(&forged).expect_err("must reject 0xFF trampoline");
    assert_eq!(tamper_err.code(), "E_NSTO_FORGED_TRAMPOLINE");

    // Negative control 6: non-zero reserved field in entry table -> fail-closed!
    let mut bad_res = dep_v2.nsto_bytes.clone();
    let res_off = NSTO_HEADER_SIZE + 56;
    bad_res[res_off] = 1;
    let res_err = parse_and_check_nsto_v1(&bad_res).expect_err("must reject non-zero reserved");
    assert_eq!(res_err.code(), "E_NSTO_NONZERO_RESERVED");

    // Negative control 7: aliasing hot-swap against retiring slot VA -> fail-closed!
    let alias_err = table
        .plan_zero_rebuild_hotswap(0, &dep_v2, 0x1000_0000)
        .expect_err("must reject hot-swap aliasing retiring slot");
    assert_eq!(alias_err.code(), "E_NSTO_BASE_OVERLAP");

    // Cross-crate verification against `noble_verify_core::store_linked::ArtifactBaseTableCore`.
    let core_v1 = parse_and_verify_nsto(&dep_v1.nsto_bytes).expect("core verify dep_v1");
    let core_v2 = parse_and_verify_nsto(&dep_v2.nsto_bytes).expect("core verify dep_v2");
    let mut core_table = ArtifactBaseTableCore::new();
    core_table
        .register_artifact(0x1000_0000, core_v1)
        .expect("core register dep_v1");
    assert_eq!(
        *table.table_blake3().as_bytes(),
        core_table.table_blake3(),
        "noble-lower and noble-verify-core table_blake3 must match bit-for-bit before hot-swap"
    );

    // Positive zero-rebuild atomic hot-swap (`body_offset 64 -> 192`).
    let plan = table
        .plan_zero_rebuild_hotswap(0, &dep_v2, 0x2000_0000)
        .expect("valid monotone hot-swap plan");
    assert!(!plan.execution_admitted);
    assert!(!plan.independent_kernel_verified);
    assert_eq!(plan.caller_bytes_changed, 0);
    assert_eq!(plan.relocation_writes_required, 1);
    assert_eq!(plan.entry_deltas[0].old_body_offset, 64);
    assert_eq!(plan.entry_deltas[0].new_body_offset, 192);
    assert_eq!(plan.old_generation, 1);
    assert_eq!(plan.new_generation, 2);
    assert_ne!(plan.table_blake3_before, plan.table_blake3_after);

    let after_digest = table
        .apply_zero_rebuild_hotswap(&plan, &dep_v2)
        .expect("apply hot-swap");
    let core_gen = core_table
        .hot_swap_artifact(0, 0x2000_0000, core_v2)
        .expect("core hot-swap dep_v1 -> dep_v2");
    assert_eq!(core_gen, 2);
    assert_eq!(after_digest, plan.table_blake3_after);
    assert_eq!(
        *after_digest.as_bytes(),
        core_table.table_blake3(),
        "noble-lower and noble-verify-core table_blake3 must match bit-for-bit after hot-swap"
    );
    assert_eq!(
        table.resolve_trampoline_addr(0, 0).expect("resolve v2 slot 0"),
        0x2000_0000
    );
    assert_eq!(table.to_raw_u64_table()[0], 0x2000_0000);
}

#[test]
fn live_zen5_prot_none_two_level_base_table_and_zero_rebuild_hotswap() {
    let src_ct = read_crypto_kernel("rfc8439_ct_verify");
    let src_sel = read_crypto_kernel("mlkem1024_ct_select");
    let src_gate = read_crypto_kernel("ml_dsa87_verify_gate");

    let contracts: Vec<NstoDigest> = (0..24)
        .map(|i| NstoDigest::derive_contract_id(&format!("zen5_slot_{i}"), "zen5-storeld/v1"))
        .collect();

    // 1. Compile real baseline kernels for Dependency v1 (`entry_count = 8`, slot 0 `body_offset == 64`).
    let (v1_real, _) = emit_x86_nsto_from_store_world_sources(
        Vec::new(),
        &[
            X86StoreWorldNstoInput {
                symbol_name: "rfc8439_ct_verify",
                contract_id: contracts[0],
                ssa_source: &src_ct,
                cap_mask: 0x00FF,
                build_mode: X86NstoKernelBuildMode::RegallocBaseline,
            },
            X86StoreWorldNstoInput {
                symbol_name: "mlkem1024_ct_select",
                contract_id: contracts[1],
                ssa_source: &src_sel,
                cap_mask: 0x00FF,
                build_mode: X86NstoKernelBuildMode::RegallocBaseline,
            },
            X86StoreWorldNstoInput {
                symbol_name: "ml_dsa87_verify_gate",
                contract_id: contracts[2],
                ssa_source: &src_gate,
                cap_mask: 0x00FF,
                build_mode: X86NstoKernelBuildMode::RegallocBaseline,
            },
        ],
    )
    .expect("compile v1 kernels");

    let mut v1_entries = Vec::with_capacity(8);
    let mut ref_bodies: Vec<Vec<u8>> = Vec::with_capacity(3);
    for i in 0..3 {
        let rec = &v1_real.entries[i];
        let slice = v1_real.rx_code_bytes[rec.body_offset as usize..(rec.body_offset + rec.body_len) as usize].to_vec();
        ref_bodies.push(slice.clone());
        v1_entries.push(NstoEntryInput {
            symbol_name: rec.symbol_name.clone(),
            contract_id: contracts[i],
            body_bytes: slice,
            stack_bound_bytes: rec.stack_bound_bytes.max(64),
            cap_mask: 0x00FF,
        });
    }
    for i in 3..8 {
        v1_entries.push(NstoEntryInput {
            symbol_name: format!("zen5_aux_v1_{i}"),
            contract_id: contracts[i],
            body_bytes: minimal_x86_ret_body(0x1000 + i as u32),
            stack_bound_bytes: 32,
            cap_mask: 0x00FF,
        });
    }
    let dep_v1 = emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), v1_entries).expect("emit dep_v1");
    assert_eq!(
        dep_v1.entries[0].body_offset, 64,
        "Dependency v1 slot 0 must start at exact body_offset = 64"
    );

    // 2. Compile real rewrite_opt kernels for Dependency v2 (`entry_count = 24`, slot 0 `body_offset == 192`).
    let (v2_real, _) = emit_x86_nsto_from_store_world_sources(
        Vec::new(),
        &[
            X86StoreWorldNstoInput {
                symbol_name: "rfc8439_ct_verify",
                contract_id: contracts[0],
                ssa_source: &src_ct,
                cap_mask: 0x007F,
                build_mode: X86NstoKernelBuildMode::RewriteOptimized,
            },
            X86StoreWorldNstoInput {
                symbol_name: "mlkem1024_ct_select",
                contract_id: contracts[1],
                ssa_source: &src_sel,
                cap_mask: 0x007F,
                build_mode: X86NstoKernelBuildMode::RewriteOptimized,
            },
            X86StoreWorldNstoInput {
                symbol_name: "ml_dsa87_verify_gate",
                contract_id: contracts[2],
                ssa_source: &src_gate,
                cap_mask: 0x007F,
                build_mode: X86NstoKernelBuildMode::RewriteOptimized,
            },
        ],
    )
    .expect("compile v2 rewrite_opt kernels");

    let mut v2_entries = Vec::with_capacity(24);
    let mut distinct_body_count = 0usize;
    for i in 0..3 {
        let rec = &v2_real.entries[i];
        let slice = v2_real.rx_code_bytes
            [rec.body_offset as usize..(rec.body_offset + rec.body_len) as usize]
            .to_vec();
        if slice != ref_bodies[i] {
            distinct_body_count += 1;
        }
        v2_entries.push(NstoEntryInput {
            symbol_name: rec.symbol_name.clone(),
            contract_id: contracts[i],
            body_bytes: slice,
            stack_bound_bytes: rec.stack_bound_bytes.min(dep_v1.entries[i].stack_bound_bytes),
            cap_mask: 0x007F,
        });
    }
    assert!(
        distinct_body_count >= 2,
        "expected >= 2 real crypto kernels with distinct rewrite_opt body bytes in v2, got {distinct_body_count}"
    );
    assert_ne!(
        v2_entries[0].body_bytes, ref_bodies[0],
        "slot 0 (rfc8439_ct_verify) must have distinct body bytes in v2"
    );
    for i in 3..24 {
        v2_entries.push(NstoEntryInput {
            symbol_name: format!("zen5_aux_v2_{i}"),
            contract_id: contracts[i],
            body_bytes: minimal_x86_ret_body(0x2000 + i as u32),
            stack_bound_bytes: 16,
            cap_mask: 0x007F,
        });
    }
    let dep_v2 = emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), v2_entries).expect("emit dep_v2");
    assert_eq!(
        dep_v2.entries[0].body_offset, 192,
        "Dependency v2 slot 0 must start at exact shifted body_offset = 192"
    );

    // 3. Emit Caller `NSTO` v1 artifact with 3 RIP-relative stubs targeting `+4096` RO `ArtifactBaseTable`.
    let dep_abi = NstoDigest::derive_abi_id(NstoIsa::X86_64Baseline, "sysv-store-world/v1");
    let caller_stubs_spec = [
        CallerStubSpec {
            symbol_name: "call_rfc8439_ct_verify".to_string(),
            contract_id: NstoDigest::derive_contract_id("call_rfc8439_ct_verify", "caller/v1"),
            dep_slot: 0,
            target_slot_index: 0,
            stack_bound_bytes: dep_v1.entries[0].stack_bound_bytes + 16,
            cap_mask: 0x00FF,
        },
        CallerStubSpec {
            symbol_name: "call_mlkem1024_ct_select".to_string(),
            contract_id: NstoDigest::derive_contract_id("call_mlkem1024_ct_select", "caller/v1"),
            dep_slot: 0,
            target_slot_index: 1,
            stack_bound_bytes: dep_v1.entries[1].stack_bound_bytes + 16,
            cap_mask: 0x00FF,
        },
        CallerStubSpec {
            symbol_name: "call_ml_dsa87_verify_gate".to_string(),
            contract_id: NstoDigest::derive_contract_id("call_ml_dsa87_verify_gate", "caller/v1"),
            dep_slot: 0,
            target_slot_index: 2,
            stack_bound_bytes: dep_v1.entries[2].stack_bound_bytes + 16,
            cap_mask: 0x00FF,
        },
    ];
    let (caller_nsto, caller_stubs) = emit_x86_rip_caller_nsto_artifact(
        vec![NstoDepSpec {
            dep_artifact_blake3: dep_v1.artifact_blake3,
            dep_abi_id: dep_abi,
        }],
        &caller_stubs_spec,
        NSTO_PAGE_SIZE as i32,
    )
    .expect("emit RIP-relative caller NSTO");
    assert!(caller_nsto.rx_code_bytes.len() <= NSTO_PAGE_SIZE as usize);

    // Cross-crate TCB verification: `dep_v1`, `dep_v2`, and `caller_nsto` MUST all pass
    // Verus-backed `noble_verify_core::store_linked::parse_and_verify_nsto`, with exact
    // whole-file `artifact_blake3 = BLAKE3(nsto_bytes)`, exact `code_blake3`, exact caller
    // dependency pin, and bit-for-bit `table_blake3()` parity before and after hot-swap!
    let core_dep_v1 = parse_and_verify_nsto_pinned(
        &dep_v1.nsto_bytes,
        dep_v1.artifact_blake3.as_bytes(),
    )
    .expect("noble-verify-core must verify dep_v1");
    let core_dep_v2 = parse_and_verify_nsto_pinned(
        &dep_v2.nsto_bytes,
        dep_v2.artifact_blake3.as_bytes(),
    )
    .expect("noble-verify-core must verify dep_v2");
    let core_caller = parse_and_verify_nsto_pinned(
        &caller_nsto.nsto_bytes,
        caller_nsto.artifact_blake3.as_bytes(),
    )
    .expect("noble-verify-core must verify caller_nsto");

    assert_eq!(
        *dep_v1.artifact_blake3.as_bytes(),
        core_compute_nsto_artifact_blake3(&dep_v1.nsto_bytes)
    );
    assert_eq!(
        *dep_v1.code_blake3.as_bytes(),
        core_compute_nsto_code_blake3(&dep_v1.rx_code_bytes)
    );
    assert_eq!(core_dep_v1.code_blake3(), *dep_v1.code_blake3.as_bytes());
    assert_eq!(
        *dep_v2.artifact_blake3.as_bytes(),
        core_compute_nsto_artifact_blake3(&dep_v2.nsto_bytes)
    );
    assert_eq!(core_dep_v2.code_blake3(), *dep_v2.code_blake3.as_bytes());
    assert_eq!(
        *caller_nsto.artifact_blake3.as_bytes(),
        core_compute_nsto_artifact_blake3(&caller_nsto.nsto_bytes)
    );
    assert_eq!(core_caller.code_blake3(), *caller_nsto.code_blake3.as_bytes());
    assert_eq!(core_caller.deps().len(), 1);
    assert_eq!(
        core_caller.deps()[0].dep_artifact_blake3,
        *dep_v1.artifact_blake3.as_bytes()
    );
    assert_eq!(
        core_caller.deps()[0].dep_artifact_blake3,
        core_dep_v1.artifact_blake3()
    );
    assert_eq!(
        core_caller.deps()[0].dep_artifact_blake3,
        core_compute_nsto_artifact_blake3(&dep_v1.nsto_bytes)
    );

    // Also validate planner bundle + hot-swap plan in Rust before running live silicon,
    // verifying bit-for-bit `table_blake3()` parity with `noble_verify_core::ArtifactBaseTableCore`.
    let mut base_table = ArtifactBaseTable::new();
    let slot0 = base_table
        .register_artifact(&dep_v1, dep_abi, 0x1000_0000)
        .expect("register v1");
    assert_eq!(slot0, 0);

    let mut core_base_table = ArtifactBaseTableCore::new();
    let core_slot0 = core_base_table
        .register_artifact(0x1000_0000, core_dep_v1)
        .expect("core register v1");
    assert_eq!(core_slot0, 0);
    assert_eq!(
        *base_table.table_blake3().as_bytes(),
        core_base_table.table_blake3(),
        "ArtifactBaseTable::table_blake3 must match ArtifactBaseTableCore::table_blake3 bit-for-bit"
    );

    let bundle = StoreLinkedBundle::assemble(
        caller_nsto.clone(),
        vec![dep_v1.clone()],
        caller_stubs,
        &base_table,
    )
    .expect("assemble StoreLinkedBundle");
    assert!(!bundle.execution_admitted);
    assert!(!bundle.independent_kernel_verified);
    assert_eq!(
        *bundle.table_blake3.as_bytes(),
        core_base_table.table_blake3()
    );
    let plan = base_table
        .plan_zero_rebuild_hotswap(0, &dep_v2, 0x2000_0000)
        .expect("plan live hot-swap");
    assert_eq!(plan.caller_bytes_changed, 0);
    assert_eq!(plan.relocation_writes_required, 1);
    let applied_table_digest = base_table
        .apply_zero_rebuild_hotswap(&plan, &dep_v2)
        .expect("apply live hot-swap plan");
    let core_next_gen = core_base_table
        .hot_swap_artifact(0, 0x2000_0000, core_dep_v2)
        .expect("core hot-swap v1 -> v2");
    assert_eq!(core_next_gen, 2);
    assert_eq!(plan.new_generation, 2);
    assert_eq!(
        *applied_table_digest.as_bytes(),
        core_base_table.table_blake3(),
        "post-hotswap ArtifactBaseTable::table_blake3 must match ArtifactBaseTableCore bit-for-bit"
    );

    // Also emit a BaseTableRegister (r8) stub for slot 0 to prove both addressing modes on Zen 5.
    let r8_stub = emit_x86_caller_stub(
        X86CallerStubMode::BaseTableRegister {
            base_table_reg_enc: Gpr::R8.enc(),
        },
        0,
        0,
    )
    .expect("emit r8 base-table stub");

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

.globl call_abi_checked_with_base_r8
.type call_abi_checked_with_base_r8, @function
call_abi_checked_with_base_r8:
    /* SysV args: rdi=fn, rsi=a0, rdx=a1, rcx=a2, r8=base_table_ptr, r9=clobber_mask */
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
    xorq %rcx, %rcx
    /* r8 holds base_table_ptr untouched */

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop_r8:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop_r8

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
    je .Lok_r8_rbx
    orq $1, %rcx
.Lok_r8_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_r8_rbp
    orq $2, %rcx
.Lok_r8_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r8_r12
    orq $4, %rcx
.Lok_r8_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r8_r13
    orq $8, %rcx
.Lok_r8_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r8_r14
    orq $16, %rcx
.Lok_r8_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r8_r15
    orq $32, %rcx
.Lok_r8_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_r8_rsp
    orq $64, %rcx
.Lok_r8_rsp:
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
.size call_abi_checked_with_base_r8, .-call_abi_checked_with_base_r8
.section .note.GNU-stack,"",@progbits
"#;

    const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

extern uint64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

extern uint64_t call_abi_checked_with_base_r8(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t base_table_ptr,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap rw"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes };
    return g;
}

static size_t read_file_into(const char *path, uint8_t *dst, size_t max_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0 || (size_t)sz > max_len) {
        fprintf(stderr, "bad bin size %ld for %s (max %zu)\n", sz, path, max_len);
        exit(2);
    }
    rewind(f);
    size_t n = (size_t)sz;
    if (fread(dst, 1, n, f) != n) { perror("fread"); exit(2); }
    fclose(f);
    return n;
}

static GuardedMem load_guarded_rx(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    fclose(f);
    size_t n = (size_t)sz;
    size_t pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(pages);
    memset(g.data, 0xCC, pages);
    read_file_into(path, g.data, pages);
    if (mprotect(g.data, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    if (out_len) *out_len = n;
    return g;
}

static uint64_t fnv1a_64(const uint8_t *p, size_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)p[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static void fill_rand(uint8_t *p, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; i++) {
        p[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
    }
}

static int expect_fork_sigsegv_write(volatile uint64_t *ptr) {
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 0; }
    if (pid == 0) {
        *ptr = 0xDEADBEEFCAFEBABEULL;
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid) { perror("waitpid"); return 0; }
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV;
}

static int expect_fork_sigsegv_read(const volatile uint8_t *ptr) {
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 0; }
    if (pid == 0) {
        volatile uint8_t v = *ptr;
        (void)v;
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid) { perror("waitpid"); return 0; }
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV;
}

static void run_three_kernel_suite(
    const char *phase_name,
    uint8_t *caller_rx,
    uint8_t *ref_bins[3],
    uint64_t calls_per_kernel,
    uint64_t *rng
) {
    /* 0. rfc8439_ct_verify (slot 0) */
    {
        GuardedMem t_m[2], o_m[2];
        for (int v = 0; v < 2; v++) {
            t_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls_per_kernel; i++) {
            size_t t_off = (i & 1) ? (4096 - 64) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            fill_rand(t_m[0].data + t_off, 64, rng);
            fill_rand(o_m[0].data + o_off, 64, rng);
            memcpy(t_m[0].data + t_off + 16, t_m[0].data + t_off, 16);
            if (i & 1) t_m[0].data[t_off + 16 + (i % 16)] ^= (uint8_t)(1U << (i & 7));
            memcpy(t_m[1].data + t_off, t_m[0].data + t_off, 64);
            memcpy(o_m[1].data + o_off, o_m[0].data + o_off, 64);

            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(
                ref_bins[0],
                (uint64_t)(uintptr_t)(t_m[0].data + t_off),
                (uint64_t)(uintptr_t)(o_m[0].data + o_off),
                0, 0, &c0
            );
            uint64_t r1 = call_abi_checked(
                caller_rx + 0 * 8,
                (uint64_t)(uintptr_t)(t_m[1].data + t_off),
                (uint64_t)(uintptr_t)(o_m[1].data + o_off),
                0, 0, &c1
            );
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != r1 || memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0) mis++;
        }
        printf("PHASE %s rfc8439_ct_verify %llu %llu %llu\n",
               phase_name, (unsigned long long)calls_per_kernel, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 1. mlkem1024_ct_select (slot 1) */
    {
        GuardedMem k_m[2], o_m[2];
        for (int v = 0; v < 2; v++) {
            k_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls_per_kernel; i++) {
            size_t k_off = (i & 1) ? (4096 - 128) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            fill_rand(k_m[0].data + k_off, 128, rng);
            fill_rand(o_m[0].data + o_off, 64, rng);
            memcpy(k_m[1].data + k_off, k_m[0].data + k_off, 128);
            memcpy(o_m[1].data + o_off, o_m[0].data + o_off, 64);
            uint64_t ct_eq = (i & 1) ? 0ULL : (xorshift64(rng) | 1ULL);
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(
                ref_bins[1],
                (uint64_t)(uintptr_t)(k_m[0].data + k_off),
                (uint64_t)(uintptr_t)(o_m[0].data + o_off),
                ct_eq, 0, &c0
            );
            uint64_t r1 = call_abi_checked(
                caller_rx + 1 * 8,
                (uint64_t)(uintptr_t)(k_m[1].data + k_off),
                (uint64_t)(uintptr_t)(o_m[1].data + o_off),
                ct_eq, 0, &c1
            );
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != r1 || memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0) mis++;
        }
        printf("PHASE %s mlkem1024_ct_select %llu %llu %llu\n",
               phase_name, (unsigned long long)calls_per_kernel, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 2. ml_dsa87_verify_gate (slot 2) */
    {
        GuardedMem ct_m[2], o_m[2];
        for (int v = 0; v < 2; v++) {
            ct_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls_per_kernel; i++) {
            size_t ct_off = (i & 1) ? (4096 - 128) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            fill_rand(ct_m[0].data + ct_off, 64, rng);
            memcpy(ct_m[0].data + ct_off + 64, ct_m[0].data + ct_off, 64);
            fill_rand(o_m[0].data + o_off, 64, rng);
            if (i % 4 == 1) ct_m[0].data[ct_off + 64 + (i % 64)] ^= (uint8_t)(1U << (i & 7));
            memcpy(ct_m[1].data + ct_off, ct_m[0].data + ct_off, 128);
            memcpy(o_m[1].data + o_off, o_m[0].data + o_off, 64);
            uint64_t z_norm = (i % 5 == 0) ? 524168ULL : ((i % 5 == 1) ? 524167ULL : (i * 97ULL) % 524168ULL);
            uint64_t hint_cnt = (i % 7 == 0) ? 76ULL : ((i % 7 == 1) ? 75ULL : (i % 75ULL));
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(
                ref_bins[2],
                (uint64_t)(uintptr_t)(ct_m[0].data + ct_off),
                (uint64_t)(uintptr_t)(o_m[0].data + o_off),
                z_norm, hint_cnt, &c0
            );
            uint64_t r1 = call_abi_checked(
                caller_rx + 2 * 8,
                (uint64_t)(uintptr_t)(ct_m[1].data + ct_off),
                (uint64_t)(uintptr_t)(o_m[1].data + o_off),
                z_norm, hint_cnt, &c1
            );
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != r1 || memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0) mis++;
        }
        printf("PHASE %s ml_dsa87_verify_gate %llu %llu %llu\n",
               phase_name, (unsigned long long)calls_per_kernel, (unsigned long long)mis, (unsigned long long)clob);
    }
}

int main(int argc, char **argv) {
    /* argv[1]=caller_rx, argv[2]=dep_v1_rx, argv[3]=dep_v2_rx, argv[4]=r8_stub_rx, argv[5..7]=ref_0..2 */
    if (argc != 8) {
        fprintf(stderr, "expected 7 args, got %d\n", argc - 1);
        return 2;
    }

    /* Map contiguous 2-page guarded caller+base_table region:
       [PROT_NONE][page0: caller RX][page1: ArtifactBaseTable RO][PROT_NONE] */
    GuardedMem caller_and_table = alloc_guarded_rw(8192);
    uint8_t *caller_rx = caller_and_table.data;
    uint64_t *base_table = (uint64_t *)(caller_and_table.data + 4096);
    memset(caller_rx, 0xCC, 4096);
    memset(base_table, 0, 4096);
    size_t caller_len = read_file_into(argv[1], caller_rx, 4096);

    size_t dep_v1_len = 0, dep_v2_len = 0;
    GuardedMem dep_v1 = load_guarded_rx(argv[2], &dep_v1_len);
    GuardedMem dep_v2 = load_guarded_rx(argv[3], &dep_v2_len);
    GuardedMem r8_stub = load_guarded_rx(argv[4], NULL);
    GuardedMem ref0 = load_guarded_rx(argv[5], NULL);
    GuardedMem ref1 = load_guarded_rx(argv[6], NULL);
    GuardedMem ref2 = load_guarded_rx(argv[7], NULL);
    uint8_t *refs[3] = { ref0.data, ref1.data, ref2.data };

    /* Seal Caller RX page (W^X: NEVER writable again!) */
    if (mprotect(caller_rx, 4096, PROT_READ | PROT_EXEC) != 0) { perror("mprotect caller rx"); return 2; }
    uint64_t caller_hash_before = fnv1a_64(caller_rx, caller_len);

    /* Populate ArtifactBaseTable[0] = dep_v1.data and seal page read-only (PROT_READ)! */
    __atomic_store_n(&base_table[0], (uint64_t)(uintptr_t)dep_v1.data, __ATOMIC_RELEASE);
    if (mprotect(base_table, 4096, PROT_READ) != 0) { perror("mprotect base_table ro"); return 2; }

    /* Negative control 1: write to PROT_READ ArtifactBaseTable page MUST trap SIGSEGV! */
    if (!expect_fork_sigsegv_write(&base_table[0])) {
        fprintf(stderr, "RO ArtifactBaseTable write negative control did not trap SIGSEGV\n");
        return 3;
    }
    printf("NEG_CONTROL RO_BASE_TABLE_WRITE SIGSEGV_OK\n");

    /* Negative control 2: read past PROT_NONE guard page MUST trap SIGSEGV! */
    if (!expect_fork_sigsegv_read(caller_and_table.data + 8192)) {
        fprintf(stderr, "PROT_NONE guard read negative control did not trap SIGSEGV\n");
        return 3;
    }
    printf("NEG_CONTROL PROT_NONE_GUARD_READ SIGSEGV_OK\n");

    uint64_t rng = 0x54F1700987CAFE54ULL;

    /* Phase A: 6,000 live Zen 5 calls through RIP-relative Caller -> RO BaseTable[0] -> Dep v1 (body_offset=64) */
    run_three_kernel_suite("v1_rip_rel", caller_rx, refs, 2000, &rng);

    /* Also exercise BaseTableRegister (r8) stub for 500 live guarded calls on v1 */
    {
        GuardedMem t_m[2], o_m[2];
        for (int v = 0; v < 2; v++) {
            t_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t mis = 0, clob = 0;
        for (uint64_t i = 0; i < 500; i++) {
            size_t t_off = (i & 1) ? (4096 - 64) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            fill_rand(t_m[0].data + t_off, 64, &rng);
            fill_rand(o_m[0].data + o_off, 64, &rng);
            memcpy(t_m[0].data + t_off + 16, t_m[0].data + t_off, 16);
            if (i & 1) t_m[0].data[t_off + 16 + (i % 16)] ^= 0x04;
            memcpy(t_m[1].data + t_off, t_m[0].data + t_off, 64);
            memcpy(o_m[1].data + o_off, o_m[0].data + o_off, 64);
            uint64_t c0 = 0, c1 = 0;
            uint64_t r0 = call_abi_checked(
                refs[0],
                (uint64_t)(uintptr_t)(t_m[0].data + t_off),
                (uint64_t)(uintptr_t)(o_m[0].data + o_off),
                0, 0, &c0
            );
            uint64_t r1 = call_abi_checked_with_base_r8(
                r8_stub.data,
                (uint64_t)(uintptr_t)(t_m[1].data + t_off),
                (uint64_t)(uintptr_t)(o_m[1].data + o_off),
                0,
                (uint64_t)(uintptr_t)base_table,
                &c1
            );
            if (c0 != 0 || c1 != 0) clob++;
            if (r0 != r1 || memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0) mis++;
        }
        printf("PHASE v1_base_r8 rfc8439_ct_verify 500 %llu %llu\n",
               (unsigned long long)mis, (unsigned long long)clob);
    }

    /* Phase B: Live zero-rebuild atomic hot-swap (v1 -> v2, body_offset 64 -> 192).
       Caller RX page is NEVER touched (0 bytes changed!). */
    if (mprotect(base_table, 4096, PROT_READ | PROT_WRITE) != 0) { perror("mprotect base_table rw"); return 2; }
    __atomic_store_n(&base_table[0], (uint64_t)(uintptr_t)dep_v2.data, __ATOMIC_RELEASE);
    if (mprotect(base_table, 4096, PROT_READ) != 0) { perror("mprotect base_table ro2"); return 2; }

    /* Seal retired Dep v1 RX page to PROT_NONE: proves on live silicon ZERO v2 calls touch v1! */
    if (mprotect(dep_v1.data, dep_v1.data_size, PROT_NONE) != 0) { perror("mprotect dep_v1 none"); return 2; }
    if (!expect_fork_sigsegv_read(dep_v1.data)) {
        fprintf(stderr, "Retired Dep v1 PROT_NONE negative control did not trap SIGSEGV\n");
        return 3;
    }
    printf("NEG_CONTROL RETIRED_V1_PROT_NONE SIGSEGV_OK\n");

    /* Phase C: 3,000 live Zen 5 calls through EXACT SAME untouched Caller RX -> RO BaseTable[0] -> Dep v2 (body_offset=192) */
    run_three_kernel_suite("v2_hotswap", caller_rx, refs, 1000, &rng);

    uint64_t caller_hash_after = fnv1a_64(caller_rx, caller_len);
    if (caller_hash_before != caller_hash_after) {
        fprintf(stderr, "Caller RX hash drifted across hot-swap!\n");
        return 4;
    }
    printf("CALLER_RX_IMMUTABLE 0_BYTES_CHANGED %016llx %016llx\n",
           (unsigned long long)caller_hash_before, (unsigned long long)caller_hash_after);
    return 0;
}
"#;

    let clang_bin = std::env::var("NOBLE_CLANG")
        .or_else(|_| std::env::var("CC"))
        .unwrap_or_else(|_| "clang".to_string());

    let work_dir = std::env::temp_dir().join(format!(
        "noble-zen5-store-linked-nsto-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&work_dir);
    std::fs::create_dir_all(&work_dir).expect("create temp work dir");

    let caller_bin = work_dir.join("caller.rx.bin");
    let dep_v1_bin = work_dir.join("dep_v1.rx.bin");
    let dep_v2_bin = work_dir.join("dep_v2.rx.bin");
    let r8_stub_bin = work_dir.join("r8_stub.rx.bin");
    let ref0_bin = work_dir.join("ref0.rx.bin");
    let ref1_bin = work_dir.join("ref1.rx.bin");
    let ref2_bin = work_dir.join("ref2.rx.bin");

    std::fs::write(&caller_bin, &caller_nsto.rx_code_bytes).expect("write caller rx");
    std::fs::write(&dep_v1_bin, &dep_v1.rx_code_bytes).expect("write dep_v1 rx");
    std::fs::write(&dep_v2_bin, &dep_v2.rx_code_bytes).expect("write dep_v2 rx");
    std::fs::write(&r8_stub_bin, &r8_stub.stub_bytes).expect("write r8 stub rx");
    std::fs::write(&ref0_bin, &ref_bodies[0]).expect("write ref0");
    std::fs::write(&ref1_bin, &ref_bodies[1]).expect("write ref1");
    std::fs::write(&ref2_bin, &ref_bodies[2]).expect("write ref2");

    let asm_path = work_dir.join("trampoline.S");
    let c_path = work_dir.join("harness.c");
    let exe_path = work_dir.join("harness");
    std::fs::write(&asm_path, ABI_TRAMPOLINE_ASM).expect("write trampoline.S");
    std::fs::write(&c_path, HARNESS_C).expect("write harness.c");

    let build = Command::new(&clang_bin)
        .args(["-O2", "-Wall", "-Wextra", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .arg(&asm_path)
        .output()
        .unwrap_or_else(|e| panic!("failed spawning {clang_bin}: {e}"));
    assert!(
        build.status.success(),
        "clang failed compiling Zen 5 NSTO harness:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(&caller_bin)
        .arg(&dep_v1_bin)
        .arg(&dep_v2_bin)
        .arg(&r8_stub_bin)
        .arg(&ref0_bin)
        .arg(&ref1_bin)
        .arg(&ref2_bin)
        .output()
        .expect("run Zen 5 NSTO harness");
    let _ = std::fs::remove_dir_all(&work_dir);

    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "Zen 5 NSTO harness failed ({}):\nstdout={stdout}\nstderr={stderr}",
        run.status
    );
    assert!(stdout.contains("NEG_CONTROL RO_BASE_TABLE_WRITE SIGSEGV_OK"));
    assert!(stdout.contains("NEG_CONTROL PROT_NONE_GUARD_READ SIGSEGV_OK"));
    assert!(stdout.contains("NEG_CONTROL RETIRED_V1_PROT_NONE SIGSEGV_OK"));
    assert!(stdout.contains("CALLER_RX_IMMUTABLE 0_BYTES_CHANGED"));

    let mut v1_calls = 0u64;
    let mut v2_calls = 0u64;
    let mut total_mismatches = 0u64;
    let mut total_clobbers = 0u64;
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("PHASE ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            assert_eq!(parts.len(), 5, "malformed PHASE line: {line}");
            let phase = parts[0];
            let calls: u64 = parts[2].parse().expect("calls");
            let mis: u64 = parts[3].parse().expect("mismatches");
            let clob: u64 = parts[4].parse().expect("clobbers");
            assert_eq!(mis, 0, "phase {phase} kernel {} had {mis} mismatches", parts[1]);
            assert_eq!(clob, 0, "phase {phase} kernel {} had {clob} clobbers", parts[1]);
            total_mismatches += mis;
            total_clobbers += clob;
            if phase.starts_with("v1_") {
                v1_calls += calls;
            } else if phase == "v2_hotswap" {
                v2_calls += calls;
            }
        }
    }
    assert!(
        v1_calls >= 5_000,
        "expected >= 5,000 live Zen 5 v1 calls, got {v1_calls}"
    );
    assert!(
        v2_calls >= 2_500,
        "expected >= 2,500 live Zen 5 v2 hot-swap calls, got {v2_calls}"
    );
    assert_eq!(total_mismatches, 0);
    assert_eq!(total_clobbers, 0);
    println!(
        "[ZEN5-NSTO-HOTSWAP] v1_calls={v1_calls} (body_offset=64) + v2_hotswap_calls={v2_calls} (body_offset=192) = {} total live PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack calls | 0 mismatches | 0 clobbers | 0 SIGSEGV | caller_bytes_changed=0 | 3/3 SIGSEGV negative controls trapped (RO ArtifactBaseTable, PROT_NONE guard, retired v1 RX)",
        v1_calls + v2_calls
    );
}

#[test]
fn scaling_benchmark_o_artifacts_vs_o_symbols() {
    const ARTIFACT_COUNT_K: usize = 4;
    const SYMBOL_COUNTS: [usize; 4] = [16, 256, 1024, 4096];
    let abi_id = NstoDigest::derive_abi_id(NstoIsa::X86_64Baseline, "sysv-scaling/v1");

    println!();
    println!("=== Wave 54 NSTO O(artifacts) vs Traditional ELF GOT O(symbols) Scaling Benchmark (K={ARTIFACT_COUNT_K}) ===");
    println!(
        "{:<8} {:<12} {:<12} {:<10} {:<18} {:<20} {:<15} {:<15} {:<15}",
        "S_syms",
        "NSTO_relocs",
        "GOT_relocs",
        "Reduction",
        "NSTO_RO_table_B",
        "ELF_RW_GOT_B(pgs)",
        "NSTO_verify_us",
        "NSTO_link_ns",
        "GOT_patch_ns"
    );

    for &total_syms in &SYMBOL_COUNTS {
        let per_art = total_syms / ARTIFACT_COUNT_K;
        assert_eq!(per_art * ARTIFACT_COUNT_K, total_syms);

        let artifacts: Vec<_> = (0..ARTIFACT_COUNT_K)
            .map(|k| {
                emit_x86_scaling_nsto_artifact(&format!("art_s{total_syms}_k{k}"), per_art, 0x0003)
                    .expect("emit scaling NSTO artifact")
            })
            .collect();

        // 1. Measure full NSTO structural + BLAKE3 verify time over K=4 artifacts.
        let t_verify = Instant::now();
        for art in &artifacts {
            let checked = parse_and_check_nsto_v1(&art.nsto_bytes).expect("verify NSTO");
            assert_eq!(checked.unverified_rx_bytes, 0);
            assert_eq!(checked.entry_count as usize, per_art);
        }
        let nsto_verify_us = t_verify.elapsed().as_micros();

        // 2. Measure O(artifacts) base-table link time (K=4 pointer writes into 1 RO page).
        let t_link = Instant::now();
        let mut table = ArtifactBaseTable::new();
        for (k, art) in artifacts.iter().enumerate() {
            let base_addr = 0x4000_0000u64 + (k as u64) * 0x0010_0000u64;
            let slot = table
                .register_artifact(art, abi_id, base_addr)
                .expect("register scaling artifact");
            assert_eq!(slot as usize, k);
        }
        let raw_table = std::hint::black_box(table.to_raw_u64_table());
        let _table_digest = std::hint::black_box(table.table_blake3());
        let nsto_link_ns = t_link.elapsed().as_nanos();

        // 3. Measure O(symbols) traditional ELF GOT patching (S per-symbol relocation writes).
        let t_got = Instant::now();
        let mut got_table: Vec<u64> = vec![0u64; total_syms];
        for (k, art) in artifacts.iter().enumerate() {
            let base_addr = raw_table[k];
            for (local_i, entry) in art.entries.iter().enumerate() {
                let global_sym = k * per_art + local_i;
                let sym_addr = base_addr.wrapping_add(u64::from(entry.body_offset));
                got_table[global_sym] = std::hint::black_box(sym_addr);
            }
        }
        let got_table = std::hint::black_box(got_table);
        let got_patch_ns = t_got.elapsed().as_nanos();

        let nsto_relocs = ARTIFACT_COUNT_K;
        let got_relocs = total_syms;
        let reduction = got_relocs / nsto_relocs;
        let nsto_table_bytes = ARTIFACT_COUNT_K * 8;
        let got_bytes = total_syms * 8;
        let got_pages = got_bytes.div_ceil(NSTO_PAGE_SIZE as usize);

        assert_eq!(nsto_relocs, 4);
        assert_eq!(nsto_table_bytes, 32);
        assert_eq!(got_table.len(), total_syms);
        assert_ne!(got_table[total_syms - 1], 0);
        if total_syms == 4096 {
            assert_eq!(reduction, 1024);
            assert_eq!(got_bytes, 32_768);
            assert_eq!(got_pages, 8);
        }

        println!(
            "{:<8} {:<12} {:<12} {:<10} {:<18} {:<20} {:<15} {:<15} {:<15}",
            total_syms,
            nsto_relocs,
            got_relocs,
            format!("{reduction}x"),
            format!("{nsto_table_bytes} B (1 RO pg)"),
            format!("{got_bytes} B ({got_pages} RW pgs)"),
            nsto_verify_us,
            nsto_link_ns,
            got_patch_ns
        );
    }
}
