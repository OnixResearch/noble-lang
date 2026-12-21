#![forbid(unsafe_code)]
//! End-to-end integration tests for Noble's `drvcs`-inspired Standing Recipe Runner &
//! Reproducible Zero-Blob Word-Table / Fat `.npkg` v2 Derivation Generator.

use noble_lower::aarch64_lower::{eval_a64_insts, A64EvalState};
use noble_lower::recipe_runner::{
    execute_recipe, generate_canonical_lean_word_table, lower_verified_aarch64_kernel_by_name,
    lower_verified_x86_kernel_by_name, pack_deterministic_fat_npkg_v2,
    pack_deterministic_fat_npkg_v2_with_provenance, replay_standing_branch, CallerContractPin,
    FatNpkgProvenanceParams, ParentKernelSnapshot, StandingRecipeSpec, WordTableIsa,
    E_RECIPE_RUNNER_PARENT_MISMATCH, E_RECIPE_RUNNER_UNSUPPORTED_TRANSFORM,
};
use noble_lower::x86_typed::{AluOp, Gpr, RegAllocInst, ShiftOp};
use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat, NpkgCoreAuth,
    NpkgCoreIsaProfile,
};
use noble_verify_core::npkg_recipe::{
    evaluate_npkg_upgrade_gate, NpkgCompactWitnessKind, NpkgCompactWitnessTrustRole,
    NpkgCompactWitnessV1, NpkgRecipeProvenanceV1, NpkgUpgradeDecision,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, NobleRecipeV1,
    NobleRecipeV1Params, RecipeTransformKind, SemanticCutoffDecision, E_RECIPE_DIGEST_MISMATCH,
    E_RECIPE_OUTPUT_MISMATCH, E_RECIPE_STALE_CALLER_CONTRACT, E_RECIPE_TOOLCHAIN_MISMATCH,
};

fn h(label: &[u8]) -> String {
    blake3::hash(label).to_hex().to_string()
}

fn eval_x86_chacha_subset(insts: &[RegAllocInst], init_args: [u64; 4]) -> [u64; 5] {
    let mut regs = [0u64; 16];
    regs[Gpr::Rdi as usize] = init_args[0];
    regs[Gpr::Rsi as usize] = init_args[1];
    regs[Gpr::Rdx as usize] = init_args[2];
    regs[Gpr::Rcx as usize] = init_args[3];

    for inst in insts {
        match *inst {
            RegAllocInst::MovImm32Z { dst, imm } => {
                regs[dst as usize] = u64::from(imm);
            }
            RegAllocInst::MovRR { dst, src } => {
                regs[dst as usize] = regs[src as usize];
            }
            RegAllocInst::AluRR { op, dst, src } => {
                let a = regs[dst as usize];
                let b = regs[src as usize];
                regs[dst as usize] = match op {
                    AluOp::Add => a.wrapping_add(b),
                    AluOp::Sub => a.wrapping_sub(b),
                    AluOp::Band => a & b,
                    AluOp::Bor => a | b,
                    AluOp::Bxor => a ^ b,
                };
            }
            RegAllocInst::ShiftImm8 { op, dst, shamt } => {
                let a = regs[dst as usize];
                regs[dst as usize] = match op {
                    ShiftOp::Shl => a.wrapping_shl(u32::from(shamt)),
                    ShiftOp::Shr => a.wrapping_shr(u32::from(shamt)),
                };
            }
            RegAllocInst::Ret => break,
            other => panic!("unexpected instruction in x86 chacha20 QR kernel: {other:?}"),
        }
    }

    [
        regs[Gpr::Rdi as usize],
        regs[Gpr::Rsi as usize],
        regs[Gpr::Rdx as usize],
        regs[Gpr::Rcx as usize],
        regs[Gpr::Rax as usize],
    ]
}

const SAMPLE_KERNEL_V1: &str = "\
// ChaCha20 quarter-round mixing kernel
fn chacha20_qr_step(%a: u64, %b: u64, %c: u64, %d: u64) -> u64 {
  %tmp = i64.add %a, %b
  %mix = i64.xor %d, %tmp
  %out = i64.add %mix, %c
  ret %out
}
";

#[test]
fn alpha_rename_derivation_reproduces_bit_exact_and_triggers_skip_all() {
    let toolchain = h(b"noble-toolchain-lean4.35.0-standing");
    let contract_id = h(b"contract/chacha20_qr_step/v1");
    let abi_id = h(b"abi/x86_64-sysv/v1");

    let renamed = alpha_rename_nssa_ident(SAMPLE_KERNEL_V1, "%tmp", "%ab_sum")
        .expect("alpha-rename %tmp -> %ab_sum");
    assert_ne!(
        SAMPLE_KERNEL_V1.as_bytes(),
        renamed.as_bytes(),
        "raw bytes must change"
    );

    let parent_canon = compute_alpha_canonical_ssa_blake3(SAMPLE_KERNEL_V1);
    let renamed_canon = compute_alpha_canonical_ssa_blake3(&renamed);
    assert_eq!(parent_canon, renamed_canon);

    let recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: blake3::hash(SAMPLE_KERNEL_V1.as_bytes())
            .to_hex()
            .to_string(),
        parent_canonical_ssa_blake3: parent_canon.clone(),
        parent_contract_id: contract_id.clone(),
        parent_abi_id: abi_id.clone(),
        pinned_toolchain_blake3: toolchain.clone(),
        transform: RecipeTransformKind::AstAlphaRefactor,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"from":"%tmp","to":"%ab_sum"}"#.to_string(),
        expected_output_blake3: blake3::hash(renamed.as_bytes()).to_hex().to_string(),
        expected_canonical_ssa_blake3: renamed_canon.clone(),
        expected_contract_id: contract_id.clone(),
        expected_abi_id: abi_id.clone(),
    })
    .expect("build alpha-refactor recipe");

    let executed = execute_recipe(&recipe, SAMPLE_KERNEL_V1.as_bytes(), &toolchain)
        .expect("execute alpha-refactor recipe");
    assert_eq!(executed.compiler_trust_role, "untrusted");
    assert!(!executed.execution_admitted);
    assert_eq!(executed.output_bytes, renamed.as_bytes());
    assert_eq!(
        executed.cutoff,
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3: parent_canon,
        }
    );

    // Standing branch replay over the alpha-rename reports 0 Lean/caller proof replays.
    let old_parent = ParentKernelSnapshot {
        kernel_name: "chacha20_qr_step".to_string(),
        nssa_source: SAMPLE_KERNEL_V1.to_string(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        caller_pins: vec![CallerContractPin {
            caller_name: "chacha20_block".to_string(),
            expected_contract_id: contract_id.clone(),
        }],
    };
    let new_parent = ParentKernelSnapshot {
        kernel_name: "chacha20_qr_step".to_string(),
        nssa_source: renamed,
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        caller_pins: vec![CallerContractPin {
            caller_name: "chacha20_poly1305_aead".to_string(),
            expected_contract_id: contract_id,
        }],
    };
    let standing = vec![StandingRecipeSpec {
        name: "x86_64-chacha20-qr".to_string(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        pinned_toolchain_blake3: toolchain,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"x86_64_chacha20_quarter_round"}"#.to_string(),
        target_abi_id: abi_id.clone(),
        previous_abi_id: Some(abi_id),
    }];

    let report =
        replay_standing_branch(&old_parent, &new_parent, &standing).expect("standing replay");
    assert!(!report.execution_admitted);
    assert_eq!(report.compiler_trust_role, "untrusted");
    assert_ne!(report.old_parent_raw_blake3, report.new_parent_raw_blake3);
    assert_eq!(
        report.old_parent_canonical_ssa_blake3,
        report.new_parent_canonical_ssa_blake3
    );
    assert_eq!(
        report.parent_cutoff,
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3: report.new_parent_canonical_ssa_blake3.clone(),
        }
    );
    assert_eq!(report.skipped_lean_source_proof_count, 1);
    assert_eq!(report.skipped_caller_reverify_count, 1);
    assert!(report.entries[0].skip_lean_source_proof);
    assert!(report.entries[0].skip_caller_reverify);
}

#[test]
fn callee_optimization_triggers_contract_preserved_reuse_callers() {
    let toolchain = h(b"noble-toolchain-lean4.35.0-standing");
    let contract_id = h(b"contract/chacha20_qr_step/v1");
    let abi_x86 = h(b"abi/x86_64-sysv/v1");

    // Semantically different SSA body (different AST structure) keeping the same contract & ABI.
    let optimized_src = "\
fn chacha20_qr_step(%a: u64, %b: u64, %c: u64, %d: u64) -> u64 {
  %ab = i64.add %a, %b
  %z = i64.xor %ab, %d
  %r = i64.add %c, %z
  %r2 = i64.or %r, 0
  ret %r2
}
";

    let old_parent = ParentKernelSnapshot {
        kernel_name: "chacha20_qr_step".to_string(),
        nssa_source: SAMPLE_KERNEL_V1.to_string(),
        contract_id: contract_id.clone(),
        abi_id: abi_x86.clone(),
        caller_pins: vec![CallerContractPin {
            caller_name: "caller_aead_encrypt".to_string(),
            expected_contract_id: contract_id.clone(),
        }],
    };
    let new_parent = ParentKernelSnapshot {
        kernel_name: "chacha20_qr_step".to_string(),
        nssa_source: optimized_src.to_string(),
        contract_id: contract_id.clone(),
        abi_id: abi_x86.clone(),
        caller_pins: vec![CallerContractPin {
            caller_name: "caller_aead_decrypt".to_string(),
            expected_contract_id: contract_id.clone(),
        }],
    };

    let standing = vec![StandingRecipeSpec {
        name: "x86_64-chacha20-qr".to_string(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        pinned_toolchain_blake3: toolchain,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"x86_64_chacha20_quarter_round"}"#.to_string(),
        target_abi_id: abi_x86.clone(),
        previous_abi_id: Some(abi_x86.clone()),
    }];

    let report = replay_standing_branch(&old_parent, &new_parent, &standing)
        .expect("contract-preserving optimization replay");
    assert_eq!(report.verified_caller_count, 2);
    assert_eq!(
        report.parent_cutoff,
        SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id: contract_id.clone(),
            abi_id: abi_x86.clone(),
        }
    );
    assert_eq!(report.skipped_lean_source_proof_count, 0);
    assert_eq!(report.skipped_caller_reverify_count, 1);
    assert_eq!(
        report.entries[0].cutoff,
        SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id,
            abi_id: abi_x86,
        }
    );
    assert!(!report.entries[0].skip_lean_source_proof);
    assert!(report.entries[0].skip_caller_reverify);
}

#[test]
fn concurrent_stale_caller_merge_fails_closed_on_contract_id_mismatch() {
    let toolchain = h(b"noble-toolchain-lean4.35.0-standing");
    let old_contract = h(b"contract/fetch/v1-no-timeout");
    let new_contract = h(b"contract/fetch/v2-timeout-required");
    let abi_x86 = h(b"abi/x86_64-sysv/v1");

    let fetch_v1 = "\
fn fetch(%url: u64) -> u64 {
  ret %url
}
";
    let fetch_v2 = "\
fn fetch(%url: u64, %timeout: u64) -> u64 {
  %res = i64.add %url, %timeout
  ret %res
}
";

    let old_parent = ParentKernelSnapshot {
        kernel_name: "fetch".to_string(),
        nssa_source: fetch_v1.to_string(),
        contract_id: old_contract.clone(),
        abi_id: abi_x86.clone(),
        caller_pins: vec![CallerContractPin {
            caller_name: "concurrent_branch_caller_without_timeout".to_string(),
            expected_contract_id: old_contract,
        }],
    };
    let new_parent = ParentKernelSnapshot {
        kernel_name: "fetch".to_string(),
        nssa_source: fetch_v2.to_string(),
        contract_id: new_contract,
        abi_id: abi_x86.clone(),
        caller_pins: Vec::new(),
    };
    let standing = vec![StandingRecipeSpec {
        name: "x86_64-cap-attenuate".to_string(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        pinned_toolchain_blake3: toolchain,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"x86_64_cap_attenuate"}"#.to_string(),
        target_abi_id: abi_x86.clone(),
        previous_abi_id: Some(abi_x86),
    }];

    let err = replay_standing_branch(&old_parent, &new_parent, &standing)
        .expect_err("stale caller merge MUST fail closed");
    assert_eq!(err.code, E_RECIPE_STALE_CALLER_CONTRACT);
    assert!(
        err.message
            .contains("concurrent_branch_caller_without_timeout"),
        "error should identify rejected stale caller: {}",
        err.message
    );
}

#[test]
fn standing_multi_target_recipes_reproduce_bit_exact_across_two_clean_runs() {
    let toolchain = h(b"noble-toolchain-lean4.35.0-standing");
    let spec_id = h(b"spec/rfc8439/chacha20-qr/v1");
    let contract_id = h(b"contract/rfc8439/chacha20-qr/v1");
    let abi_x86 = h(b"abi/x86_64-baseline/v1");
    let abi_a64 = h(b"abi/aarch64-neon/v1");
    let abi_fat = h(b"abi/fat-multi-isa-v2/v1");

    // 1. Cross-ISA semantic sanity: RFC 8439 §2.1.1 vector matches on BOTH x86-64 and AArch64!
    let x86_qr = lower_verified_x86_kernel_by_name("x86_64_chacha20_quarter_round")
        .expect("lower x86_64 chacha20 QR");
    let a64_qr = lower_verified_aarch64_kernel_by_name("a64_chacha20_quarter_round")
        .expect("lower aarch64 chacha20 QR");
    assert!(x86_qr.lap_roundtrip_verified && x86_qr.callee_saved_clean);
    assert!(a64_qr.lap_roundtrip_verified && a64_qr.aapcs64_callee_saved_audit_passed);

    let rfc_in = [0x1111_1111u64, 0x0102_0304, 0x9b8d_6f43, 0x0123_4567];
    let x86_out = eval_x86_chacha_subset(&x86_qr.insts, rfc_in);
    assert_eq!(x86_out[0], 0xea2a_92f4);
    assert_eq!(x86_out[1], 0xcb1c_f8ce);
    assert_eq!(x86_out[2], 0x4581_472e);
    assert_eq!(x86_out[3], 0x5881_c4bb);
    assert_eq!(x86_out[4], 0xea2a_92f4);

    let a64_init = A64EvalState::aapcs64_entry(&rfc_in, 0x1_0000, 0xdead_beef);
    let a64_final = eval_a64_insts(&a64_qr.insts, a64_init, 64).expect("eval a64 QR");
    assert_eq!(a64_final.regs[0], x86_out[0]);
    assert_eq!(a64_final.regs[1], x86_out[1]);
    assert_eq!(a64_final.regs[2], x86_out[2]);
    assert_eq!(a64_final.regs[3], x86_out[3]);

    // 2. Build full multi-target standing recipe set:
    //    x86_64 QR + aarch64 QR + Lean AArch64 word table + Lean x86-64 byte table + fat .npkg v2
    let fat_params = format!(
        r#"{{"symbol":"noble_chacha20_qr","x86_kernel":"x86_64_chacha20_quarter_round","aarch64_kernel":"a64_chacha20_quarter_round","spec_id":"{spec_id}","contract_id":"{contract_id}","abi_id":"{abi_fat}"}}"#
    );
    let standing = vec![
        StandingRecipeSpec {
            name: "lower-x86-chacha20-qr".to_string(),
            transform: RecipeTransformKind::LowerX86Regalloc,
            pinned_toolchain_blake3: toolchain.clone(),
            rule_hashes: Vec::new(),
            params_canonical_json: r#"{"kernel":"x86_64_chacha20_quarter_round"}"#.to_string(),
            target_abi_id: abi_x86.clone(),
            previous_abi_id: Some(abi_x86.clone()),
        },
        StandingRecipeSpec {
            name: "lower-aarch64-chacha20-qr".to_string(),
            transform: RecipeTransformKind::LowerAarch64Lap,
            pinned_toolchain_blake3: toolchain.clone(),
            rule_hashes: Vec::new(),
            params_canonical_json: r#"{"kernel":"a64_chacha20_quarter_round"}"#.to_string(),
            target_abi_id: abi_a64.clone(),
            previous_abi_id: Some(abi_a64.clone()),
        },
        StandingRecipeSpec {
            name: "gen-lean-aarch64-word-table".to_string(),
            transform: RecipeTransformKind::GenerateWordTable,
            pinned_toolchain_blake3: toolchain.clone(),
            rule_hashes: Vec::new(),
            params_canonical_json: r#"{"isa":"aarch64","kernel":"a64_chacha20_quarter_round","lean_def_prefix":"a64_chacha20_quarter_round"}"#.to_string(),
            target_abi_id: abi_a64.clone(),
            previous_abi_id: Some(abi_a64.clone()),
        },
        StandingRecipeSpec {
            name: "gen-lean-x86-byte-table".to_string(),
            transform: RecipeTransformKind::GenerateWordTable,
            pinned_toolchain_blake3: toolchain.clone(),
            rule_hashes: Vec::new(),
            params_canonical_json: r#"{"isa":"x86_64","kernel":"x86_64_chacha20_quarter_round","lean_def_prefix":"x86_chacha20_quarter_round"}"#.to_string(),
            target_abi_id: abi_x86.clone(),
            previous_abi_id: Some(abi_x86.clone()),
        },
        StandingRecipeSpec {
            name: "pack-fat-npkg-v2".to_string(),
            transform: RecipeTransformKind::PackFatNpkgV2,
            pinned_toolchain_blake3: toolchain.clone(),
            rule_hashes: Vec::new(),
            params_canonical_json: fat_params,
            target_abi_id: abi_fat.clone(),
            previous_abi_id: Some(abi_fat.clone()),
        },
    ];

    let parent = ParentKernelSnapshot {
        kernel_name: "chacha20_qr_step".to_string(),
        nssa_source: SAMPLE_KERNEL_V1.to_string(),
        contract_id: contract_id.clone(),
        abi_id: abi_x86.clone(),
        caller_pins: vec![CallerContractPin {
            caller_name: "chacha20_block".to_string(),
            expected_contract_id: contract_id.clone(),
        }],
    };

    // Run twice from scratch and assert 100% bit-exact equality on EVERY artifact & recipe!
    let run_1 = replay_standing_branch(&parent, &parent, &standing).expect("standing run 1");
    let run_2 = replay_standing_branch(&parent, &parent, &standing).expect("standing run 2");
    assert_eq!(run_1, run_2);
    assert_eq!(run_1.entries.len(), 5);
    assert_eq!(run_1.skipped_lean_source_proof_count, 5);
    assert_eq!(run_1.skipped_caller_reverify_count, 5);

    // Check Lean word table content
    let a64_table =
        String::from_utf8(run_1.entries[2].output_bytes.clone()).expect("UTF-8 lean word table");
    assert!(a64_table.contains("def a64_chacha20_quarter_round_words : List UInt32 :="));
    assert!(a64_table.contains("wordsToLeBytes a64_chacha20_quarter_round_words"));
    assert_eq!(
        a64_table,
        generate_canonical_lean_word_table(
            WordTableIsa::Aarch64,
            "a64_chacha20_quarter_round",
            "a64_chacha20_quarter_round"
        )
        .expect("direct word table")
    );

    // Check fat .npkg v2 directly through #![no_std] noble-verify-core::npkg_core + npkg_recipe
    let fat_bytes = &run_1.entries[4].output_bytes;
    let parent_canon_ssa = compute_alpha_canonical_ssa_blake3(SAMPLE_KERNEL_V1);
    let direct_fat = pack_deterministic_fat_npkg_v2_with_provenance(&FatNpkgProvenanceParams {
        symbol: "noble_chacha20_qr",
        x86_kernel_name: "x86_64_chacha20_quarter_round",
        aarch64_kernel_name: "a64_chacha20_quarter_round",
        spec_id_hex: &spec_id,
        contract_id_hex: &contract_id,
        abi_id_hex: &abi_fat,
        canonical_ssa_blake3: &parent_canon_ssa,
        pinned_toolchain_blake3: &toolchain,
    })
    .expect("direct pack provenanced fat npkg");
    assert_eq!(fat_bytes, &direct_fat);

    // Also confirm convenience `pack_deterministic_fat_npkg_v2` embeds valid provenance & witness.
    let default_fat = pack_deterministic_fat_npkg_v2(
        "noble_chacha20_qr",
        "x86_64_chacha20_quarter_round",
        "a64_chacha20_quarter_round",
        &spec_id,
        &contract_id,
        &abi_fat,
    )
    .expect("default pack fat npkg");
    let default_structural =
        verify_npkg_structural_bytes(&default_fat).expect("verify default fat npkg structure");
    let default_prov =
        NpkgRecipeProvenanceV1::extract_from_npkg_metadata(default_structural.metadata_slice())
            .expect("extract default provenance")
            .expect("default fat npkg carries embedded recipe_provenance");
    assert_eq!(default_prov.slice_recipes.len(), 2);

    let view = verify_npkg_structural_bytes(fat_bytes).expect("verify fat npkg v2 structure");
    assert_eq!(view.format(), NpkgContainerFormat::FatMultiIsaV2);
    assert_eq!(view.fat_slices().len(), 2);
    assert_eq!(
        view.fat_slices()[0].isa_profile(),
        NpkgCoreIsaProfile::X86_64Baseline
    );
    assert_eq!(
        view.fat_slices()[1].isa_profile(),
        NpkgCoreIsaProfile::Aarch64Neon
    );
    assert_eq!(view.symbols().len(), 2);
    assert_eq!(view.symbols()[0].name(), "noble_chacha20_qr");
    assert_eq!(view.symbols()[1].name(), "noble_chacha20_qr");

    // Verify embedded NpkgRecipeProvenanceV1 binds both NFAT slices cryptographically.
    let container_view = verify_npkg_container_bytes(
        fat_bytes,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: *view.spec_id(),
            expected_exec_text_blake3: *view.exec_text_blake3(),
            expected_artifact_blake3: Some(*view.artifact_blake3()),
        },
    )
    .expect("container view");
    let prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(container_view.metadata_slice())
        .expect("parse embedded recipe_provenance")
        .expect("embedded recipe_provenance present");
    prov.verify_against_npkg_view(&container_view, fat_bytes)
        .expect("provenance matches NFAT slices");
    assert_eq!(prov.slice_recipes.len(), 2);
    assert_eq!(prov.slice_recipes[0].isa_profile, "x86_64-baseline");
    assert_eq!(
        prov.slice_recipes[0].recipe.expected_output_blake3,
        encode_hex(container_view.fat_slices()[0].artifact_blake3())
    );
    assert_eq!(prov.slice_recipes[1].isa_profile, "aarch64-neon");
    assert_eq!(
        prov.slice_recipes[1].recipe.expected_output_blake3,
        encode_hex(container_view.fat_slices()[1].artifact_blake3())
    );

    // Verify embedded compact ProvedRewriteTraceWitness (transport/trace only, never standalone admission).
    let compact_witness = NpkgCompactWitnessV1::from_json_bytes(container_view.witness_slice())
        .expect("parse compact rewrite trace witness");
    assert_eq!(
        compact_witness.trust_role(),
        NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly
    );
    match &compact_witness.witness_kind {
        NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: _,
            optimized_slice_blake3,
            base_receipt_blake3: _,
            rule_hashes,
            rule_offsets,
            ct_checked_final_program,
            step_bound_non_increasing,
            byte_len_before,
            byte_len_after,
        } => {
            assert_eq!(
                optimized_slice_blake3,
                &encode_hex(container_view.fat_slices()[0].artifact_blake3())
            );
            assert_eq!(rule_hashes.len(), 1);
            assert_eq!(rule_offsets, &[0u32]);
            assert!(*ct_checked_final_program);
            assert!(*step_bound_non_increasing);
            assert!(byte_len_after <= byte_len_before);
        }
        NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: _,
            manifest_castore_root: _,
            chunk_count: _,
            total_logical_bytes: _,
            shared_base_chunks: _,
        } => panic!("expected ProvedRewriteTraceWitness in packed fat npkg"),
    }
    compact_witness
        .verify_against_slice_digest(&encode_hex(container_view.fat_slices()[0].artifact_blake3()))
        .expect("compact witness binds x86_64-baseline slice");

    // Alpha-renamed `.nssa` MUST produce byte-identical `.npkg` + `provenance_blake3`
    // and evaluate to `ReuseCachedNoReprove` under `evaluate_npkg_upgrade_gate`.
    let renamed_src = alpha_rename_nssa_ident(SAMPLE_KERNEL_V1, "%tmp", "%ab_mix")
        .expect("alpha-rename sample kernel");
    assert_ne!(renamed_src.as_bytes(), SAMPLE_KERNEL_V1.as_bytes());
    let renamed_parent = ParentKernelSnapshot {
        kernel_name: "chacha20_qr_step".to_string(),
        nssa_source: renamed_src,
        contract_id: contract_id.clone(),
        abi_id: abi_x86,
        caller_pins: vec![CallerContractPin {
            caller_name: "chacha20_block".to_string(),
            expected_contract_id: contract_id.clone(),
        }],
    };
    let renamed_run =
        replay_standing_branch(&parent, &renamed_parent, &standing).expect("alpha-renamed replay");
    let renamed_fat_bytes = &renamed_run.entries[4].output_bytes;
    assert_eq!(
        fat_bytes, renamed_fat_bytes,
        "alpha-renamed .nssa must produce byte-identical fat .npkg"
    );
    let renamed_structural =
        verify_npkg_structural_bytes(renamed_fat_bytes).expect("verify renamed fat npkg");
    let renamed_prov =
        NpkgRecipeProvenanceV1::extract_from_npkg_metadata(renamed_structural.metadata_slice())
            .expect("extract renamed provenance")
            .expect("renamed provenance present");
    assert_eq!(prov.provenance_blake3, renamed_prov.provenance_blake3);
    let upgrade_decision =
        evaluate_npkg_upgrade_gate(&contract_id, &prov, &renamed_prov).expect("upgrade gate");
    assert_eq!(
        upgrade_decision,
        NpkgUpgradeDecision::ReuseCachedNoReprove {
            canonical_ssa_blake3: parent_canon_ssa,
        }
    );
}

#[test]
fn tampered_recipe_output_parent_or_toolchain_fails_closed() {
    let toolchain = h(b"noble-toolchain-lean4.35.0-standing");
    let wrong_toolchain = h(b"noble-toolchain-untrusted-evil");
    let contract_id = h(b"contract/cap/v1");
    let abi_a64 = h(b"abi/aarch64/v1");

    let a64 = lower_verified_aarch64_kernel_by_name("a64_cap_attenuate").expect("a64 cap");
    let parent_canon = compute_alpha_canonical_ssa_blake3(SAMPLE_KERNEL_V1);

    let recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: blake3::hash(SAMPLE_KERNEL_V1.as_bytes())
            .to_hex()
            .to_string(),
        parent_canonical_ssa_blake3: parent_canon.clone(),
        parent_contract_id: contract_id.clone(),
        parent_abi_id: abi_a64.clone(),
        pinned_toolchain_blake3: toolchain.clone(),
        transform: RecipeTransformKind::LowerAarch64Lap,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"a64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: a64.blake3_hex.as_str().to_string(),
        expected_canonical_ssa_blake3: parent_canon.clone(),
        expected_contract_id: contract_id.clone(),
        expected_abi_id: abi_a64.clone(),
    })
    .expect("build a64 recipe");

    // Baseline passes.
    execute_recipe(&recipe, SAMPLE_KERNEL_V1.as_bytes(), &toolchain).expect("valid replay");

    // 1. 1-bit tampered recipe_blake3 fails closed.
    let mut bad_digest_recipe = recipe.clone();
    let mut chars: Vec<char> = bad_digest_recipe.recipe_blake3.chars().collect();
    chars[0] = if chars[0] == '0' { '1' } else { '0' };
    bad_digest_recipe.recipe_blake3 = chars.into_iter().collect();
    let err = execute_recipe(&bad_digest_recipe, SAMPLE_KERNEL_V1.as_bytes(), &toolchain)
        .expect_err("tampered recipe digest must fail closed");
    assert_eq!(err.code, E_RECIPE_DIGEST_MISMATCH);

    // 2. 1-bit tampered expected_output_blake3 (re-sealed recipe) fails replay output verification!
    let mut flipped_out_hex: Vec<char> = a64.blake3_hex.as_str().chars().collect();
    flipped_out_hex[63] = if flipped_out_hex[63] == 'a' { 'b' } else { 'a' };
    let bad_output_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: recipe.parent_blake3.clone(),
        parent_canonical_ssa_blake3: parent_canon.clone(),
        parent_contract_id: contract_id.clone(),
        parent_abi_id: abi_a64.clone(),
        pinned_toolchain_blake3: toolchain.clone(),
        transform: RecipeTransformKind::LowerAarch64Lap,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"a64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: flipped_out_hex.into_iter().collect(),
        expected_canonical_ssa_blake3: parent_canon.clone(),
        expected_contract_id: contract_id.clone(),
        expected_abi_id: abi_a64.clone(),
    })
    .expect("build recipe with mismatched expected output");
    let err = execute_recipe(&bad_output_recipe, SAMPLE_KERNEL_V1.as_bytes(), &toolchain)
        .expect_err("mismatched output blake3 must fail closed");
    assert_eq!(err.code, E_RECIPE_OUTPUT_MISMATCH);

    // 3. Wrong toolchain BLAKE3 fails closed.
    let err = execute_recipe(&recipe, SAMPLE_KERNEL_V1.as_bytes(), &wrong_toolchain)
        .expect_err("wrong toolchain must fail closed");
    assert_eq!(err.code, E_RECIPE_TOOLCHAIN_MISMATCH);

    // 4. 1-bit tampered parent input fails closed.
    let mut tampered_parent = SAMPLE_KERNEL_V1.as_bytes().to_vec();
    tampered_parent[0] ^= 0x01;
    let err = execute_recipe(&recipe, &tampered_parent, &toolchain)
        .expect_err("tampered parent must fail closed");
    assert_eq!(err.code, E_RECIPE_RUNNER_PARENT_MISMATCH);

    // 5. Unsupported direct-replay transform fails closed cleanly.
    let unsupported_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: recipe.parent_blake3.clone(),
        parent_canonical_ssa_blake3: parent_canon.clone(),
        parent_contract_id: contract_id.clone(),
        parent_abi_id: abi_a64.clone(),
        pinned_toolchain_blake3: toolchain.clone(),
        transform: RecipeTransformKind::SpecializePolicy,
        rule_hashes: Vec::new(),
        params_canonical_json: "{}".to_string(),
        expected_output_blake3: a64.blake3_hex.into(),
        expected_canonical_ssa_blake3: parent_canon,
        expected_contract_id: contract_id,
        expected_abi_id: abi_a64,
    })
    .expect("build specialize policy recipe");
    let err = execute_recipe(&unsupported_recipe, SAMPLE_KERNEL_V1.as_bytes(), &toolchain)
        .expect_err("unsupported direct replay transform must fail closed");
    assert_eq!(err.code, E_RECIPE_RUNNER_UNSUPPORTED_TRANSFORM);
}
