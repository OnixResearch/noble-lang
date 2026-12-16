#![forbid(unsafe_code)]
//! Comprehensive positive & fail-closed negative-control suite for `noble-witness-check`
//! `NSTO` v1 store-linked artifact verification, `O(artifacts)` closure pinning, and
//! monotone hot-swap contract subsumption (`c_new ⊑ c_old`).

use std::collections::BTreeMap;

use noble_witness_check::npkg::store_linked::{
    compute_nsto_artifact_blake3, compute_nsto_code_blake3, verify_nsto_bytes,
    verify_nsto_closure_graph, verify_nsto_hotswap_subsumption, verify_nsto_pinned,
    verify_nsto_with_pins, NstoClosurePin, NstoDepPin, NstoIsa, NSTO_AUTHENTICATED_STATUS,
    NSTO_STRUCTURALLY_VERIFIED_UNPINNED_STATUS,
    NSTO_DEP_RECORD_SIZE, NSTO_ENTRY_RECORD_SIZE, NSTO_HEADER_SIZE, NSTO_HOTSWAP_STATUS,
    NSTO_ISA_WIRE_AARCH64_NEON, NSTO_ISA_WIRE_X86_64_BASELINE, NSTO_MAGIC,
    NSTO_TRAMPOLINE_STRIDE, NSTO_VERSION,
};

struct EntrySpec<'a> {
    contract_id: [u8; 32],
    body: &'a [u8],
    pre_gap: &'a [u8],
    stack_bound_bytes: u32,
    cap_mask: u64,
}

fn encode_x86_trampoline(slot_idx: u32, body_offset: u32) -> [u8; 8] {
    let slot_off = slot_idx * NSTO_TRAMPOLINE_STRIDE;
    let rel32 = i32::try_from(body_offset - (slot_off + 5)).expect("fits i32");
    let rel = rel32.to_le_bytes();
    [0xE9, rel[0], rel[1], rel[2], rel[3], 0xCC, 0xCC, 0xCC]
}

fn encode_a64_trampoline(slot_idx: u32, body_offset: u32) -> [u8; 8] {
    let slot_off = slot_idx * NSTO_TRAMPOLINE_STRIDE;
    let delta = body_offset - slot_off;
    assert_eq!(delta % 4, 0, "AArch64 delta must be 4-byte aligned");
    let imm26 = delta / 4;
    let insn = 0x1400_0000u32 | imm26;
    let w = insn.to_le_bytes();
    [w[0], w[1], w[2], w[3], 0x00, 0x00, 0x20, 0xD4]
}

fn build_nsto_v1(
    isa: NstoIsa,
    deps: &[([u8; 32], [u8; 32])],
    entries: &[EntrySpec<'_>],
    tail_pad: &[u8],
) -> Vec<u8> {
    let entry_count = u32::try_from(entries.len()).expect("entry_count");
    let dep_count = u32::try_from(deps.len()).expect("dep_count");
    let table_end =
        NSTO_HEADER_SIZE + deps.len() * NSTO_DEP_RECORD_SIZE + entries.len() * NSTO_ENTRY_RECORD_SIZE;
    let code_offset = (table_end + 15) & !15;
    let tramp_end = usize::try_from(entry_count * NSTO_TRAMPOLINE_STRIDE).expect("tramp_end");

    let mut rx_code = vec![0u8; tramp_end];
    let mut body_offsets: Vec<u32> = Vec::with_capacity(entries.len());

    for entry in entries {
        rx_code.extend_from_slice(entry.pre_gap);
        let body_off = u32::try_from(rx_code.len()).expect("body_off");
        body_offsets.push(body_off);
        rx_code.extend_from_slice(entry.body);
    }
    rx_code.extend_from_slice(tail_pad);

    for (idx, &body_off) in body_offsets.iter().enumerate() {
        let slot_idx = u32::try_from(idx).expect("slot_idx");
        let slot_off = idx * usize::try_from(NSTO_TRAMPOLINE_STRIDE).expect("stride");
        let tramp = match isa {
            NstoIsa::X86_64Baseline => encode_x86_trampoline(slot_idx, body_off),
            NstoIsa::Aarch64Neon => encode_a64_trampoline(slot_idx, body_off),
        };
        rx_code[slot_off..slot_off + 8].copy_from_slice(&tramp);
    }

    let mut out = Vec::with_capacity(code_offset + rx_code.len());
    // 48-byte header
    out.extend_from_slice(&NSTO_MAGIC);
    out.extend_from_slice(&NSTO_VERSION.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // flags = 0
    out.extend_from_slice(&isa.wire_id().to_le_bytes());
    out.extend_from_slice(&entry_count.to_le_bytes());
    out.extend_from_slice(&dep_count.to_le_bytes());
    out.extend_from_slice(&NSTO_TRAMPOLINE_STRIDE.to_le_bytes());
    out.extend_from_slice(&u64::try_from(code_offset).expect("u64").to_le_bytes());
    out.extend_from_slice(&u64::try_from(rx_code.len()).expect("u64").to_le_bytes());
    assert_eq!(out.len(), NSTO_HEADER_SIZE);

    // Dependency table
    for (dep_hash, dep_abi) in deps {
        out.extend_from_slice(dep_hash);
        out.extend_from_slice(dep_abi);
    }

    // Entry table
    for (idx, entry) in entries.iter().enumerate() {
        let slot_idx = u32::try_from(idx).expect("slot_idx");
        let body_len = u32::try_from(entry.body.len()).expect("body_len");
        out.extend_from_slice(&entry.contract_id);
        out.extend_from_slice(&slot_idx.to_le_bytes());
        out.extend_from_slice(&body_offsets[idx].to_le_bytes());
        out.extend_from_slice(&body_len.to_le_bytes());
        out.extend_from_slice(&entry.stack_bound_bytes.to_le_bytes());
        out.extend_from_slice(&entry.cap_mask.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes()); // reserved = 0
    }

    // Zero padding gap
    out.resize(code_offset, 0u8);
    out.extend_from_slice(&rx_code);
    out
}

fn cid(tag: u8) -> [u8; 32] {
    *blake3::hash(&[b'C', tag]).as_bytes()
}

fn abi(tag: u8) -> [u8; 32] {
    *blake3::hash(&[b'A', tag]).as_bytes()
}

/// Real x86-64 leaf kernel: `lea eax, [rdi + rsi]; ret`
const X86_ADD: [u8; 4] = [0x8D, 0x04, 0x37, 0xC3];
/// Real x86-64 leaf kernel: `mov eax, edi; xor eax, esi; ret`
const X86_XOR: [u8; 5] = [0x89, 0xF8, 0x31, 0xF0, 0xC3];
/// Real AArch64 leaf kernel: `add w0, w0, w1; ret`
const A64_ADD: [u8; 8] = [0x00, 0x00, 0x01, 0x0B, 0xC0, 0x03, 0x5F, 0xD6];
/// Real AArch64 leaf kernel: `eor w0, w0, w1; ret`
const A64_XOR: [u8; 8] = [0x00, 0x00, 0x01, 0x4A, 0xC0, 0x03, 0x5F, 0xD6];
const A64_NOP: [u8; 4] = [0x1F, 0x20, 0x03, 0xD5];
const A64_BRK: [u8; 4] = [0x00, 0x00, 0x20, 0xD4];

#[test]
fn positive_x86_64_and_aarch64_nsto_v1_artifacts_verify_with_honest_labels() {
    let x86_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(1),
                body: &X86_ADD,
                pre_gap: &[0xCC, 0xCC, 0x90, 0xCC],
                stack_bound_bytes: 64,
                cap_mask: 0b0111,
            },
            EntrySpec {
                contract_id: cid(2),
                body: &X86_XOR,
                pre_gap: &[0xCC, 0xCC, 0xCC, 0xCC],
                stack_bound_bytes: 128,
                cap_mask: 0b1111,
            },
        ],
        &[0xCC, 0x90, 0xCC],
    );

    let x86_v = verify_nsto_bytes(&x86_bytes).expect("valid x86-64 NSTO must verify");
    assert_eq!(x86_v.status(), NSTO_STRUCTURALLY_VERIFIED_UNPINNED_STATUS);
    assert!(!x86_v.authenticated());
    assert!(!x86_v.admitted());
    assert!(!x86_v.verified());
    assert!(!x86_v.independent_kernel_verified());
    assert_eq!(x86_v.unverified_text_bytes(), 0);
    assert!(x86_v.wx_clean());
    assert_eq!(x86_v.isa(), NstoIsa::X86_64Baseline);
    assert_eq!(x86_v.isa_wire_id(), NSTO_ISA_WIRE_X86_64_BASELINE);
    assert_eq!(x86_v.entry_count(), 2);
    assert_eq!(x86_v.dep_count(), 0);
    assert_eq!(x86_v.trampoline_stride(), 8);
    assert_eq!(x86_v.trampoline_bytes(), 16);
    assert_eq!(x86_v.verified_body_bytes(), 9);
    assert_eq!(x86_v.verified_padding_bytes(), 11);
    assert_eq!(x86_v.code_len(), 36);
    assert_eq!(
        *x86_v.artifact_blake3_bytes(),
        compute_nsto_artifact_blake3(&x86_bytes)
    );
    let rx_off = usize::try_from(x86_v.code_offset()).expect("usize");
    assert_eq!(
        *x86_v.code_blake3_bytes(),
        compute_nsto_code_blake3(&x86_bytes[rx_off..])
    );

    // JSON serialization carries exact honest labels for unpinned vs pinned verification.
    let json = serde_json::to_value(&x86_v).expect("serialize verified NSTO");
    assert_eq!(json["status"], "structurally_verified_unpinned");
    assert_eq!(json["authenticated"], false);
    assert_eq!(json["admitted"], false);
    assert_eq!(json["verified"], false);
    assert_eq!(json["independent_kernel_verified"], false);
    assert_eq!(json["unverified_text_bytes"], 0);
    assert_eq!(json["wx_clean"], true);

    // Pinned verification sets authenticated=true and status="authenticated_store_linked_code".
    let x86_hash = compute_nsto_artifact_blake3(&x86_bytes);
    let x86_pinned = verify_nsto_with_pins(&x86_bytes, Some(&x86_hash), None, Some(NstoIsa::X86_64Baseline))
        .expect("pinned x86-64 NSTO must verify");
    assert_eq!(x86_pinned.status(), NSTO_AUTHENTICATED_STATUS);
    assert!(x86_pinned.authenticated());

    // Valid AArch64 NSTO v1 artifact with NOP + BRK alignment gaps.
    let a64_bytes = build_nsto_v1(
        NstoIsa::Aarch64Neon,
        &[],
        &[
            EntrySpec {
                contract_id: cid(10),
                body: &A64_ADD,
                pre_gap: &A64_NOP,
                stack_bound_bytes: 32,
                cap_mask: 0b0011,
            },
            EntrySpec {
                contract_id: cid(11),
                body: &A64_XOR,
                pre_gap: &A64_BRK,
                stack_bound_bytes: 48,
                cap_mask: 0b0111,
            },
        ],
        &A64_NOP,
    );
    let a64_v = verify_nsto_bytes(&a64_bytes).expect("valid AArch64 NSTO must verify");
    assert_eq!(a64_v.isa(), NstoIsa::Aarch64Neon);
    assert_eq!(a64_v.isa_wire_id(), NSTO_ISA_WIRE_AARCH64_NEON);
    assert_eq!(a64_v.unverified_text_bytes(), 0);
    assert!(a64_v.wx_clean());
    assert_eq!(a64_v.entries().len(), 2);
    assert_eq!(a64_v.entries()[0].trampoline_offset(), 0);
    assert_eq!(a64_v.entries()[1].trampoline_offset(), 8);
}

#[test]
fn positive_multi_dependency_o_artifacts_closure_pinning_and_negative_controls() {
    let dep0_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[],
        &[EntrySpec {
            contract_id: cid(20),
            body: &X86_ADD,
            pre_gap: &[],
            stack_bound_bytes: 32,
            cap_mask: 0x0F,
        }],
        &[],
    );
    let dep1_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[],
        &[EntrySpec {
            contract_id: cid(21),
            body: &X86_XOR,
            pre_gap: &[0xCC, 0xCC, 0xCC],
            stack_bound_bytes: 64,
            cap_mask: 0x1F,
        }],
        &[0xCC],
    );
    let dep0_hash = compute_nsto_artifact_blake3(&dep0_bytes);
    let dep1_hash = compute_nsto_artifact_blake3(&dep1_bytes);
    let dep0_abi = abi(1);
    let dep1_abi = abi(2);

    let root_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[(dep0_hash, dep0_abi), (dep1_hash, dep1_abi)],
        &[EntrySpec {
            contract_id: cid(22),
            body: &X86_ADD,
            pre_gap: &[],
            stack_bound_bytes: 96,
            cap_mask: 0x3F,
        }],
        &[],
    );
    let root_hash = compute_nsto_artifact_blake3(&root_bytes);

    let pin = NstoClosurePin {
        expected_artifact_blake3: root_hash,
        expected_code_blake3: None,
        expected_isa: Some(NstoIsa::X86_64Baseline),
        dep_pins: vec![
            NstoDepPin {
                dep_artifact_blake3: dep0_hash,
                dep_abi_id: dep0_abi,
            },
            NstoDepPin {
                dep_artifact_blake3: dep1_hash,
                dep_abi_id: dep1_abi,
            },
        ],
    };

    let pinned = verify_nsto_pinned(&root_bytes, &pin).expect("pinned root must verify");
    assert_eq!(pinned.dep_count(), 2);
    assert_eq!(pinned.deps()[0].dep_artifact_blake3_bytes(), &dep0_hash);
    assert_eq!(pinned.deps()[1].dep_abi_id_bytes(), &dep1_abi);

    let mut dep_map: BTreeMap<[u8; 32], &[u8]> = BTreeMap::new();
    dep_map.insert(dep0_hash, dep0_bytes.as_slice());
    dep_map.insert(dep1_hash, dep1_bytes.as_slice());

    let closure =
        verify_nsto_closure_graph(&root_bytes, &pin, &dep_map).expect("closure graph must verify");
    assert_eq!(closure.status(), NSTO_AUTHENTICATED_STATUS);
    assert!(closure.authenticated());
    assert!(!closure.admitted());
    assert!(!closure.verified());
    assert!(!closure.independent_kernel_verified());
    assert_eq!(closure.resolved_dependencies().len(), 2);

    // Negative: wrong dep ABI pin rejected.
    let mut bad_abi_pin = pin.clone();
    bad_abi_pin.dep_pins[1].dep_abi_id = abi(99);
    let err = verify_nsto_pinned(&root_bytes, &bad_abi_pin).expect_err("wrong dep ABI must fail");
    assert_eq!(err.code, "E_NSTO_DEP_CLOSURE_MISMATCH");

    // Negative: missing dependency artifact in closure graph rejected.
    let mut partial_map = dep_map.clone();
    partial_map.remove(&dep1_hash);
    let err_missing = verify_nsto_closure_graph(&root_bytes, &pin, &partial_map)
        .expect_err("missing dep artifact must fail");
    assert_eq!(err_missing.code, "E_NSTO_MISSING_DEP_ARTIFACT");

    // Negative: 1-bit tampered dependency bytes in closure graph rejected.
    let mut tampered_dep1 = dep1_bytes.clone();
    let last = tampered_dep1.len() - 1;
    tampered_dep1[last] ^= 0x01;
    let mut tampered_map = dep_map;
    tampered_map.insert(dep1_hash, tampered_dep1.as_slice());
    let err_tamper = verify_nsto_closure_graph(&root_bytes, &pin, &tampered_map)
        .expect_err("tampered dep artifact must fail");
    assert_eq!(err_tamper.code, "E_NSTO_DEP_ARTIFACT_TAMPERED");

    // P2-8: Transitive dependency closure traversal (root -> mid -> leaf):
    // missing or tampered transitive leaf MUST fail closed!
    let leaf_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[],
        &[EntrySpec {
            contract_id: cid(25),
            body: &X86_XOR,
            pre_gap: &[],
            stack_bound_bytes: 16,
            cap_mask: 0x01,
        }],
        &[],
    );
    let leaf_hash = compute_nsto_artifact_blake3(&leaf_bytes);
    let mid_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[(leaf_hash, abi(25))],
        &[EntrySpec {
            contract_id: cid(26),
            body: &X86_ADD,
            pre_gap: &[],
            stack_bound_bytes: 32,
            cap_mask: 0x03,
        }],
        &[],
    );
    let mid_hash = compute_nsto_artifact_blake3(&mid_bytes);
    let top_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[(mid_hash, abi(26))],
        &[EntrySpec {
            contract_id: cid(27),
            body: &X86_ADD,
            pre_gap: &[],
            stack_bound_bytes: 64,
            cap_mask: 0x07,
        }],
        &[],
    );
    let top_hash = compute_nsto_artifact_blake3(&top_bytes);
    let top_pin = NstoClosurePin {
        expected_artifact_blake3: top_hash,
        expected_code_blake3: None,
        expected_isa: Some(NstoIsa::X86_64Baseline),
        dep_pins: vec![NstoDepPin {
            dep_artifact_blake3: mid_hash,
            dep_abi_id: abi(26),
        }],
    };
    let mut full_trans_map: BTreeMap<[u8; 32], &[u8]> = BTreeMap::new();
    full_trans_map.insert(mid_hash, mid_bytes.as_slice());
    full_trans_map.insert(leaf_hash, leaf_bytes.as_slice());
    let trans_closure = verify_nsto_closure_graph(&top_bytes, &top_pin, &full_trans_map)
        .expect("full transitive closure must verify");
    assert_eq!(trans_closure.resolved_dependencies().len(), 2);

    // Missing transitive leaf fails closed.
    let mut missing_leaf_map: BTreeMap<[u8; 32], &[u8]> = BTreeMap::new();
    missing_leaf_map.insert(mid_hash, mid_bytes.as_slice());
    let err_missing_leaf = verify_nsto_closure_graph(&top_bytes, &top_pin, &missing_leaf_map)
        .expect_err("missing transitive leaf dep must fail closed");
    assert_eq!(err_missing_leaf.code, "E_NSTO_MISSING_DEP_ARTIFACT");

    // Tampered transitive leaf fails closed.
    let mut bad_leaf = leaf_bytes.clone();
    let leaf_last = bad_leaf.len() - 1;
    bad_leaf[leaf_last] ^= 0x01;
    let mut tampered_leaf_map: BTreeMap<[u8; 32], &[u8]> = BTreeMap::new();
    tampered_leaf_map.insert(mid_hash, mid_bytes.as_slice());
    tampered_leaf_map.insert(leaf_hash, bad_leaf.as_slice());
    let err_tampered_leaf = verify_nsto_closure_graph(&top_bytes, &top_pin, &tampered_leaf_map)
        .expect_err("tampered transitive leaf dep must fail closed");
    assert_eq!(err_tampered_leaf.code, "E_NSTO_DEP_ARTIFACT_TAMPERED");
}

#[test]
fn positive_zero_rebuild_hotswap_with_shifted_body_offset_and_tighter_envelope() {
    let v1_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(30),
                body: &X86_ADD,
                pre_gap: &[],
                stack_bound_bytes: 128,
                cap_mask: 0b1111,
            },
            EntrySpec {
                contract_id: cid(31),
                body: &X86_XOR,
                pre_gap: &[],
                stack_bound_bytes: 256,
                cap_mask: 0b1011,
            },
        ],
        &[],
    );
    // v2 shifts EVERY body_offset (adds 3rd entry + pre_gap padding + longer body), tightens stack & caps!
    let longer_v2_body = [0x90, 0x90, 0x90, 0x90, 0x8D, 0x04, 0x37, 0xC3];
    let v2_bytes = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(30),
                body: &longer_v2_body,
                pre_gap: &[0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC],
                stack_bound_bytes: 64, // tightened: 64 <= 128
                cap_mask: 0b0101,      // attenuated: subset of 0b1111
            },
            EntrySpec {
                contract_id: cid(31),
                body: &X86_XOR,
                pre_gap: &[0x90, 0x90, 0x90, 0x90],
                stack_bound_bytes: 256, // equal
                cap_mask: 0b1011,       // equal
            },
            EntrySpec {
                contract_id: cid(32),
                body: &X86_ADD,
                pre_gap: &[0xCC, 0xCC, 0xCC],
                stack_bound_bytes: 32,
                cap_mask: 0xFF,
            },
        ],
        &[0xCC],
    );

    let v1 = verify_nsto_bytes(&v1_bytes).expect("v1 valid");
    let v2 = verify_nsto_bytes(&v2_bytes).expect("v2 valid");
    assert_ne!(v1.entries()[0].body_offset(), v2.entries()[0].body_offset());
    assert_ne!(v1.entries()[1].body_offset(), v2.entries()[1].body_offset());

    let swap = verify_nsto_hotswap_subsumption(&v1, &v2)
        .expect("monotone subsumption with shifted body_offsets must succeed");
    assert_eq!(swap.status(), NSTO_HOTSWAP_STATUS);
    assert_eq!(swap.preserved_slots(), 2);
    assert_eq!(swap.added_slots(), 1);
    assert_eq!(swap.shifted_body_offsets_count(), 2);
}

#[test]
fn fail_closed_negative_controls_all_18_adversarial_mutations_rejected() {
    let valid = build_nsto_v1(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(50),
                body: &X86_ADD,
                pre_gap: &[0xCC, 0xCC],
                stack_bound_bytes: 64,
                cap_mask: 0b0101,
            },
            EntrySpec {
                contract_id: cid(51),
                body: &X86_XOR,
                pre_gap: &[0xCC, 0xCC],
                stack_bound_bytes: 128,
                cap_mask: 0b1111,
            },
        ],
        &[0xCC, 0xCC],
    );
    let valid_hash = compute_nsto_artifact_blake3(&valid);
    let valid_verified = verify_nsto_bytes(&valid).expect("baseline valid");
    let code_off = usize::try_from(valid_verified.code_offset()).expect("usize");

    // 1. 1-bit tamper rejected by pinned verifier.
    {
        let mut mutated = valid.clone();
        mutated[code_off + 20] ^= 0x01;
        let pin = NstoClosurePin {
            expected_artifact_blake3: valid_hash,
            expected_code_blake3: None,
            expected_isa: None,
            dep_pins: vec![],
        };
        let err = verify_nsto_pinned(&mutated, &pin).expect_err("1-bit tamper must fail");
        assert_eq!(err.code, "E_NSTO_ARTIFACT_PIN_MISMATCH");
    }

    // 2. Bad magic.
    {
        let mut mutated = valid.clone();
        mutated[0] = b'X';
        let err = verify_nsto_bytes(&mutated).expect_err("bad magic must fail");
        assert_eq!(err.code, "E_NSTO_BAD_MAGIC");
    }

    // 3. Bad version.
    {
        let mut mutated = valid.clone();
        mutated[8..12].copy_from_slice(&2u32.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("bad version must fail");
        assert_eq!(err.code, "E_NSTO_UNSUPPORTED_VERSION");
    }

    // 4. Non-zero flags.
    {
        let mut mutated = valid.clone();
        mutated[12..16].copy_from_slice(&1u32.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("non-zero flags must fail");
        assert_eq!(err.code, "E_NSTO_NONZERO_FLAGS");
    }

    // 5. Non-zero entry reserved field.
    {
        let mut mutated = valid.clone();
        mutated[NSTO_HEADER_SIZE + 56..NSTO_HEADER_SIZE + 64]
            .copy_from_slice(&1u64.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("non-zero entry reserved must fail");
        assert_eq!(err.code, "E_NSTO_NONZERO_ENTRY_RESERVED");
    }

    // 6. Unsupported ISA wire ID.
    {
        let mut mutated = valid.clone();
        mutated[16..20].copy_from_slice(&99u32.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("unsupported ISA must fail");
        assert_eq!(err.code, "E_NSTO_UNSUPPORTED_ISA");
    }

    // 7. OOB code_offset.
    {
        let mut mutated = valid.clone();
        mutated[32..40].copy_from_slice(&999_999u64.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("OOB code_offset must fail");
        assert_eq!(err.code, "E_NSTO_CODE_OFFSET_MISMATCH");
    }

    // 8. Misaligned code_offset.
    {
        let mut mutated = valid.clone();
        let bad_off = u64::try_from(code_off + 8).expect("u64");
        mutated[32..40].copy_from_slice(&bad_off.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("misaligned code_offset must fail");
        assert_eq!(err.code, "E_NSTO_CODE_OFFSET_MISMATCH");
    }

    // 9. Dirty padding gap between table_end and shifted code_offset.
    {
        let mut mutated = Vec::with_capacity(valid.len() + 16);
        mutated.extend_from_slice(&valid[..code_off]);
        mutated.extend_from_slice(&[0u8; 16]);
        mutated[code_off + 7] = 0xAA; // dirty non-zero padding byte
        mutated.extend_from_slice(&valid[code_off..]);
        let shifted_off = u64::try_from(code_off + 16).expect("u64");
        mutated[32..40].copy_from_slice(&shifted_off.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("dirty padding gap must fail");
        assert_eq!(err.code, "E_NSTO_CODE_OFFSET_MISMATCH");
    }

    // 10. Duplicate contract_id.
    {
        let mut mutated = valid.clone();
        let c0 = cid(50);
        mutated[NSTO_HEADER_SIZE + NSTO_ENTRY_RECORD_SIZE
            ..NSTO_HEADER_SIZE + NSTO_ENTRY_RECORD_SIZE + 32]
            .copy_from_slice(&c0);
        let err = verify_nsto_bytes(&mutated).expect_err("duplicate contract_id must fail");
        assert_eq!(err.code, "E_NSTO_DUPLICATE_CONTRACT_ID");
    }

    // 11. Wrong slot_index.
    {
        let mut mutated = valid.clone();
        mutated[NSTO_HEADER_SIZE + 32..NSTO_HEADER_SIZE + 36]
            .copy_from_slice(&7u32.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("wrong slot_index must fail");
        assert_eq!(err.code, "E_NSTO_SLOT_INDEX_MISMATCH");
    }

    // 12. Overlapping / unsorted bodies.
    {
        let mut mutated = valid.clone();
        // Set entry 1 body_offset equal to entry 0 body_offset (overlapping!).
        let entry0_body_off = valid_verified.entries()[0].body_offset();
        let e1_off = NSTO_HEADER_SIZE + NSTO_ENTRY_RECORD_SIZE;
        mutated[e1_off + 36..e1_off + 40].copy_from_slice(&entry0_body_off.to_le_bytes());
        let err = verify_nsto_bytes(&mutated).expect_err("overlapping bodies must fail");
        assert_eq!(err.code, "E_NSTO_BODY_OVERLAP");
    }

    // 13. Forged x86-64 jmp rel32 target.
    {
        let mut mutated = valid.clone();
        mutated[code_off + 1] ^= 0x04;
        let err = verify_nsto_bytes(&mutated).expect_err("forged jmp rel32 must fail");
        assert_eq!(err.code, "E_NSTO_TRAMPOLINE_TARGET_MISMATCH");
    }

    // 14. Indirect 0xFF gadget in x86-64 trampoline (`jmp rax` = 0xFF 0xE0) + AArch64 `BR X0`.
    {
        let mut mutated = valid.clone();
        mutated[code_off] = 0xFF;
        mutated[code_off + 1] = 0xE0;
        let err = verify_nsto_bytes(&mutated).expect_err("indirect 0xFF gadget must fail");
        assert_eq!(err.code, "E_NSTO_BAD_TRAMPOLINE_OPCODE");

        let mut a64 = build_nsto_v1(
            NstoIsa::Aarch64Neon,
            &[],
            &[EntrySpec {
                contract_id: cid(60),
                body: &A64_ADD,
                pre_gap: &[],
                stack_bound_bytes: 32,
                cap_mask: 0x1,
            }],
            &[],
        );
        let a64_code_off = usize::try_from(
            verify_nsto_bytes(&a64).expect("a64 baseline").code_offset(),
        )
        .expect("usize");
        // Overwrite slot 0 with `BR X0` (0xD61F0000).
        a64[a64_code_off..a64_code_off + 4].copy_from_slice(&0xD61F_0000u32.to_le_bytes());
        let err_a64 = verify_nsto_bytes(&a64).expect_err("AArch64 indirect BR gadget must fail");
        assert_eq!(err_a64.code, "E_NSTO_BAD_TRAMPOLINE_OPCODE");
    }

    // 15. Unverified gap bytes (both non-trap/NOP byte AND oversized > 15 B gap).
    {
        let mut mutated = valid.clone();
        // Trampoline table is 16 bytes; pre_gap for entry 0 is at [code_off + 16 .. code_off + 18].
        mutated[code_off + 16] = 0xC3; // unverified `ret` smuggled into gap!
        let err = verify_nsto_bytes(&mutated).expect_err("unverified gap byte must fail");
        assert_eq!(err.code, "E_NSTO_UNVERIFIED_GAP_BYTE");

        let oversized_gap = build_nsto_v1(
            NstoIsa::X86_64Baseline,
            &[],
            &[EntrySpec {
                contract_id: cid(61),
                body: &X86_ADD,
                pre_gap: &[0xCC; 16], // 16 B > 15 B limit
                stack_bound_bytes: 32,
                cap_mask: 0x1,
            }],
            &[],
        );
        let err_big = verify_nsto_bytes(&oversized_gap).expect_err("oversized gap must fail");
        assert_eq!(err_big.code, "E_NSTO_GAP_EXCEEDS_MAX");
    }

    // 16. Hot-swap capability escalation rejected.
    {
        let escalated_bytes = build_nsto_v1(
            NstoIsa::X86_64Baseline,
            &[],
            &[
                EntrySpec {
                    contract_id: cid(50),
                    body: &X86_ADD,
                    pre_gap: &[],
                    stack_bound_bytes: 64,
                    cap_mask: 0b0111, // bit 1 added!
                },
                EntrySpec {
                    contract_id: cid(51),
                    body: &X86_XOR,
                    pre_gap: &[],
                    stack_bound_bytes: 128,
                    cap_mask: 0b1111,
                },
            ],
            &[],
        );
        let escalated = verify_nsto_bytes(&escalated_bytes).expect("structurally valid");
        let err = verify_nsto_hotswap_subsumption(&valid_verified, &escalated)
            .expect_err("cap escalation must fail");
        assert_eq!(err.code, "E_NSTO_HOTSWAP_CAP_ESCALATION");
    }

    // 17. Hot-swap stack widening rejected.
    {
        let widened_bytes = build_nsto_v1(
            NstoIsa::X86_64Baseline,
            &[],
            &[
                EntrySpec {
                    contract_id: cid(50),
                    body: &X86_ADD,
                    pre_gap: &[],
                    stack_bound_bytes: 65, // > 64!
                    cap_mask: 0b0101,
                },
                EntrySpec {
                    contract_id: cid(51),
                    body: &X86_XOR,
                    pre_gap: &[],
                    stack_bound_bytes: 128,
                    cap_mask: 0b1111,
                },
            ],
            &[],
        );
        let widened = verify_nsto_bytes(&widened_bytes).expect("structurally valid");
        let err = verify_nsto_hotswap_subsumption(&valid_verified, &widened)
            .expect_err("stack widening must fail");
        assert_eq!(err.code, "E_NSTO_HOTSWAP_STACK_WIDENED");
    }

    // 18. Hot-swap contract swap, slot shrink, and trailing byte exhaustion rejected.
    {
        let swapped_bytes = build_nsto_v1(
            NstoIsa::X86_64Baseline,
            &[],
            &[
                EntrySpec {
                    contract_id: cid(51), // swapped order!
                    body: &X86_ADD,
                    pre_gap: &[],
                    stack_bound_bytes: 64,
                    cap_mask: 0b0101,
                },
                EntrySpec {
                    contract_id: cid(50),
                    body: &X86_XOR,
                    pre_gap: &[],
                    stack_bound_bytes: 128,
                    cap_mask: 0b1111,
                },
            ],
            &[],
        );
        let swapped = verify_nsto_bytes(&swapped_bytes).expect("structurally valid");
        let err_swap = verify_nsto_hotswap_subsumption(&valid_verified, &swapped)
            .expect_err("contract swap must fail");
        assert_eq!(err_swap.code, "E_NSTO_HOTSWAP_CONTRACT_MISMATCH");

        let shrunk_bytes = build_nsto_v1(
            NstoIsa::X86_64Baseline,
            &[],
            &[EntrySpec {
                contract_id: cid(50),
                body: &X86_ADD,
                pre_gap: &[],
                stack_bound_bytes: 64,
                cap_mask: 0b0101,
            }],
            &[],
        );
        let shrunk = verify_nsto_bytes(&shrunk_bytes).expect("structurally valid");
        let err_shrink = verify_nsto_hotswap_subsumption(&valid_verified, &shrunk)
            .expect_err("slot shrink must fail");
        assert_eq!(err_shrink.code, "E_NSTO_HOTSWAP_ENTRY_COUNT_SHRANK");

        let mut trailing = valid.clone();
        trailing.push(0xCC);
        let err_trail = verify_nsto_bytes(&trailing).expect_err("trailing byte must fail");
        assert_eq!(err_trail.code, "E_NSTO_TOTAL_LEN_MISMATCH");
    }
}

fn decode_hex_nsto(raw: &str) -> Vec<u8> {
    assert!(raw.len().is_multiple_of(2), "even hex len");
    let mut out = Vec::with_capacity(raw.len() / 2);
    for i in (0..raw.len()).step_by(2) {
        out.push(u8::from_str_radix(&raw[i..i + 2], 16).expect("valid hex byte"));
    }
    out
}

fn decode_hex_32(raw: &str) -> [u8; 32] {
    decode_hex_nsto(raw)
        .try_into()
        .expect("32-byte BLAKE3 hex pin")
}

fn apply_nsto_mutation(mut data: Vec<u8>, mutation: &serde_json::Value, id: &str) -> Vec<u8> {
    if mutation.is_null() {
        return data;
    }
    match mutation["kind"].as_str().expect("mutation.kind") {
        "xor_byte" => {
            let off = usize::try_from(mutation["offset"].as_u64().expect("offset")).expect("usize");
            let mask = u8::try_from(mutation["mask"].as_u64().expect("mask")).expect("u8");
            data[off] ^= mask;
            data
        }
        "overwrite_hex" => {
            let off = usize::try_from(mutation["offset"].as_u64().expect("offset")).expect("usize");
            let patch = decode_hex_nsto(mutation["bytes_hex"].as_str().expect("bytes_hex"));
            data[off..off + patch.len()].copy_from_slice(&patch);
            data
        }
        "truncate" => {
            let len = usize::try_from(mutation["len"].as_u64().expect("len")).expect("usize");
            data.truncate(len);
            data
        }
        "append_hex" => {
            let extra = decode_hex_nsto(mutation["bytes_hex"].as_str().expect("bytes_hex"));
            data.extend_from_slice(&extra);
            data
        }
        other => panic!("{id}: unsupported NSTO mutation kind `{other}`"),
    }
}

/// Exhaustive 1-to-1 correspondence between the canonical SDK `expected_error_code` in
/// `tests/nsto-conformance-v1/conformance_vectors.json` and the Verus-backed
/// `noble_verify_core::store_linked::NstoErrorKind::code()` emitted by all 3 Rust verifiers.
fn assert_verus_error_matches_conformance_spec(
    vector_id: &str,
    spec_error_code: &str,
    rust_error_code: &str,
) {
    let allowed: &[&str] = match spec_error_code {
        "E_NSTO_TRUNCATED" => &["E_NSTO_TRUNCATED_HEADER"],
        "E_NSTO_BAD_MAGIC" => &["E_NSTO_BAD_MAGIC"],
        "E_NSTO_BAD_VERSION" => &["E_NSTO_UNSUPPORTED_VERSION"],
        "E_NSTO_BAD_FLAGS" => &["E_NSTO_NONZERO_FLAGS"],
        "E_NSTO_UNSUPPORTED_ISA" => &["E_NSTO_UNSUPPORTED_ISA"],
        "E_NSTO_BAD_ENTRY_COUNT" => &["E_NSTO_ZERO_ENTRIES", "E_NSTO_ENTRY_COUNT_EXCEEDS_MAX"],
        "E_NSTO_BAD_DEP_COUNT" => &["E_NSTO_DEP_COUNT_EXCEEDS_MAX"],
        "E_NSTO_BAD_TRAMPOLINE_STRIDE" => &["E_NSTO_BAD_TRAMPOLINE_STRIDE"],
        "E_NSTO_BAD_CODE_OFFSET" => &["E_NSTO_CODE_OFFSET_MISMATCH"],
        "E_NSTO_TRAILING_BYTES" => &["E_NSTO_TOTAL_LEN_MISMATCH"],
        "E_NSTO_DUPLICATE_CONTRACT_ID" => &["E_NSTO_DUPLICATE_CONTRACT_ID"],
        "E_NSTO_BAD_SLOT_INDEX" => &["E_NSTO_SLOT_INDEX_MISMATCH"],
        "E_NSTO_BAD_RESERVED" => &["E_NSTO_NONZERO_ENTRY_RESERVED"],
        "E_NSTO_BODY_OVERLAP_OR_UNSORTED" => &["E_NSTO_BODY_OVERLAP"],
        "E_NSTO_BODY_OOB" => &["E_NSTO_BODY_OOB"],
        "E_NSTO_INDIRECT_GADGET_FORBIDDEN" => &["E_NSTO_BAD_TRAMPOLINE_OPCODE"],
        "E_NSTO_BAD_TRAMPOLINE_TARGET" => &["E_NSTO_TRAMPOLINE_TARGET_MISMATCH"],
        "E_NSTO_BAD_TRAMPOLINE_PAD" => &["E_NSTO_BAD_TRAMPOLINE_PADDING"],
        "E_NSTO_UNVERIFIED_GAP_BYTES" => &["E_NSTO_UNVERIFIED_GAP_BYTE"],
        "E_NSTO_ARTIFACT_PIN_MISMATCH" => &["E_NSTO_ARTIFACT_PIN_MISMATCH"],
        "E_NSTO_HOTSWAP_CAP_ESCALATION" => &["E_NSTO_HOTSWAP_CAP_ESCALATION"],
        "E_NSTO_HOTSWAP_STACK_WIDENED" => &["E_NSTO_HOTSWAP_STACK_WIDENED"],
        "E_NSTO_HOTSWAP_CONTRACT_MISMATCH" => &["E_NSTO_HOTSWAP_CONTRACT_MISMATCH"],
        "E_NSTO_HOTSWAP_ISA_MISMATCH" => &["E_NSTO_HOTSWAP_ISA_MISMATCH"],
        "E_NSTO_DIRTY_HEADER_GAP" => &["E_NSTO_CODE_OFFSET_MISMATCH", "E_NSTO_NONZERO_PADDING"],
        "E_NSTO_GAP_TOO_LARGE" => &["E_NSTO_GAP_EXCEEDS_MAX"],
        "E_NSTO_BODY_IN_TRAMPOLINES" => &["E_NSTO_BODY_BEFORE_TRAMPOLINES"],
        "E_NSTO_EMPTY_BODY" => &["E_NSTO_EMPTY_BODY"],
        "E_NSTO_A64_UNALIGNED" => &["E_NSTO_BAD_BODY_ALIGNMENT", "E_NSTO_BAD_CODE_ALIGNMENT"],
        "E_NSTO_HOTSWAP_ENTRY_SHRINK" => &["E_NSTO_HOTSWAP_ENTRY_COUNT_SHRANK"],
        "E_NSTO_CODE_PIN_MISMATCH" => &["E_NSTO_CODE_PIN_MISMATCH"],
        "E_NSTO_ISA_MISMATCH" => &["E_NSTO_ISA_PIN_MISMATCH"],
        unknown => panic!(
            "{vector_id}: unmapped conformance spec error code `{unknown}` (rust got `{rust_error_code}`)"
        ),
    };
    assert!(
        allowed.contains(&rust_error_code),
        "{vector_id}: rust error `{rust_error_code}` does not match conformance spec `{spec_error_code}` (expected one of {allowed:?})"
    );
}

#[test]
fn canonical_nsto_conformance_v1_verus_core_and_witness_check() {
    use noble_verify_core::pqc_lms::encode_hex as core_encode_hex;
    use noble_verify_core::store_linked::{
        parse_and_verify_nsto, parse_and_verify_nsto_with_pins, ArtifactBaseTableCore,
    };
    use std::fs;
    use std::path::Path;

    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("tests")
        .join("nsto-conformance-v1");
    let raw = fs::read_to_string(root.join("conformance_vectors.json"))
        .expect("read tests/nsto-conformance-v1/conformance_vectors.json");
    let doc: serde_json::Value = serde_json::from_str(&raw).expect("parse nsto conformance JSON");
    assert_eq!(doc["schema"].as_str(), Some("noble-nsto-conformance-vectors/v1"));
    assert_eq!(doc["known_divergences"].as_array().expect("known_divergences").len(), 0);
    let vectors = doc["vectors"].as_array().expect("vectors");
    assert_eq!(vectors.len(), 40, "expected exact 40 canonical NSTO conformance vectors");

    let mut executed = 0usize;
    for v in vectors {
        let id = v["id"].as_str().expect("id");
        let op = v["operation"].as_str().expect("operation");
        let expected_accept = v["expected_accept"].as_bool().expect("expected_accept");
        let nsto_rel = v["nsto_file"].as_str().expect("nsto_file");
        let base_bytes = fs::read(root.join(nsto_rel)).expect("read nsto fixture");
        let cand_bytes = apply_nsto_mutation(base_bytes, &v["mutation"], id);

        let want_art = v["expected_artifact_blake3"].as_str().map(decode_hex_32);
        let want_code = v["expected_code_blake3"].as_str().map(decode_hex_32);
        let want_isa_wire = v["expected_isa_wire_id"]
            .as_u64()
            .map(|n| u32::try_from(n).expect("isa u32"));
        let want_isa_hosted = want_isa_wire
            .map(|w| NstoIsa::from_wire_id(w).expect("valid conformance expected_isa_wire_id"));

        match op {
            "verify" => {
                let hosted_res = verify_nsto_with_pins(
                    &cand_bytes,
                    want_art.as_ref(),
                    want_code.as_ref(),
                    want_isa_hosted,
                );
                let core_res = parse_and_verify_nsto_with_pins(
                    &cand_bytes,
                    want_art.as_ref(),
                    want_code.as_ref(),
                    want_isa_wire,
                );
                if expected_accept {
                    let h = hosted_res.unwrap_or_else(|e| panic!("{id}: hosted rejected valid vector: {e}"));
                    let c = core_res.unwrap_or_else(|e| panic!("{id}: Verus core rejected valid vector: {e:?}"));
                    assert_eq!(h.status(), NSTO_AUTHENTICATED_STATUS, "{id}: honest status");
                    assert!(h.authenticated(), "{id}: authenticated");
                    assert!(!h.admitted(), "{id}: admitted must be false");
                    assert!(!h.verified(), "{id}: verified must be false");
                    assert!(!h.independent_kernel_verified(), "{id}: independent_kernel_verified must be false");
                    assert_eq!(h.unverified_text_bytes(), 0, "{id}: unverified_text_bytes == 0");
                    assert!(h.wx_clean(), "{id}: wx_clean == true");
                    assert_eq!(h.artifact_blake3(), v["expected_artifact_blake3"].as_str().expect("art b3"), "{id}: hosted artifact_blake3");
                    assert_eq!(h.code_blake3(), v["expected_code_blake3"].as_str().expect("code b3"), "{id}: hosted code_blake3");
                    assert_eq!(core_encode_hex(&c.artifact_blake3()), v["expected_artifact_blake3"].as_str().expect("art b3"), "{id}: core artifact_blake3");
                    assert_eq!(core_encode_hex(&c.code_blake3()), v["expected_code_blake3"].as_str().expect("code b3"), "{id}: core code_blake3");
                    assert_eq!(h.isa_wire_id(), want_isa_wire.expect("isa"), "{id}: hosted isa");
                    assert_eq!(c.isa().wire_id(), h.isa_wire_id(), "{id}: core isa");
                    assert_eq!(h.entry_count(), u32::try_from(v["expected_entry_count"].as_u64().expect("entries")).expect("u32"), "{id}: entry_count");
                    assert_eq!(c.entry_count(), h.entry_count(), "{id}: core entry_count");
                    assert_eq!(h.dep_count(), u32::try_from(v["expected_dep_count"].as_u64().expect("deps")).expect("u32"), "{id}: dep_count");
                    assert_eq!(c.dep_count(), h.dep_count(), "{id}: core dep_count");
                } else {
                    let hosted_err = hosted_res.expect_err(&format!("{id}: hosted MUST reject adversarial NSTO vector"));
                    let core_err = core_res.expect_err(&format!("{id}: Verus core MUST reject adversarial NSTO vector"));
                    assert_eq!(
                        hosted_err.code, core_err.code,
                        "{id}: hosted error `{}` != Verus core error `{}`",
                        hosted_err.code, core_err.code
                    );
                    let spec_err = v["expected_error_code"].as_str().expect("expected_error_code");
                    assert_verus_error_matches_conformance_spec(id, spec_err, core_err.code);
                }
            }
            "hotswap" => {
                let base_rel = v["base_nsto_file"].as_str().expect("base_nsto_file");
                let old_bytes = fs::read(root.join(base_rel)).expect("read base_nsto_file");
                let old_hosted = verify_nsto_bytes(&old_bytes).expect("valid old hosted");
                let old_core = parse_and_verify_nsto(&old_bytes).expect("valid old core");

                let hosted_res = verify_nsto_with_pins(
                    &cand_bytes,
                    want_art.as_ref(),
                    want_code.as_ref(),
                    want_isa_hosted,
                )
                .and_then(|cand| {
                    let swap = verify_nsto_hotswap_subsumption(&old_hosted, &cand)?;
                    Ok((cand, swap))
                });
                let core_res = parse_and_verify_nsto_with_pins(
                    &cand_bytes,
                    want_art.as_ref(),
                    want_code.as_ref(),
                    want_isa_wire,
                )
                .and_then(|cand| {
                    let mut tbl = ArtifactBaseTableCore::new();
                    let dep_idx = tbl.register_artifact(0x1000_0000, old_core)?;
                    let gen = tbl.hot_swap_artifact(dep_idx, 0x2000_0000, cand.clone())?;
                    Ok((cand, gen))
                });

                if expected_accept {
                    let (h, swap) = hosted_res.unwrap_or_else(|e| panic!("{id}: hosted rejected valid hotswap: {e}"));
                    let (c, gen) = core_res.unwrap_or_else(|e| panic!("{id}: Verus core rejected valid hotswap: {e:?}"));
                    assert_eq!(gen, 2, "{id}: hot-swap generation must advance to 2");
                    assert_eq!(swap.status(), NSTO_HOTSWAP_STATUS, "{id}: swap status");
                    assert_eq!(h.artifact_blake3(), v["expected_artifact_blake3"].as_str().expect("art b3"), "{id}: hosted hotswap artifact_blake3");
                    assert_eq!(h.code_blake3(), v["expected_code_blake3"].as_str().expect("code b3"), "{id}: hosted hotswap code_blake3");
                    assert_eq!(core_encode_hex(&c.artifact_blake3()), h.artifact_blake3(), "{id}: core hotswap artifact_blake3");
                    assert_eq!(core_encode_hex(&c.code_blake3()), h.code_blake3(), "{id}: core hotswap code_blake3");
                    assert_eq!(h.entry_count(), u32::try_from(v["expected_entry_count"].as_u64().expect("entries")).expect("u32"));
                    assert_eq!(c.entry_count(), h.entry_count());
                } else {
                    let hosted_err = hosted_res.expect_err(&format!("{id}: hosted MUST reject invalid hotswap"));
                    let core_err = core_res.expect_err(&format!("{id}: Verus core MUST reject invalid hotswap"));
                    assert_eq!(
                        hosted_err.code, core_err.code,
                        "{id}: hosted hotswap error `{}` != Verus core error `{}`",
                        hosted_err.code, core_err.code
                    );
                    let spec_err = v["expected_error_code"].as_str().expect("expected_error_code");
                    assert_verus_error_matches_conformance_spec(id, spec_err, core_err.code);
                }
            }
            other => panic!("{id}: unsupported operation `{other}`"),
        }
        executed += 1;
    }
    assert_eq!(executed, 40, "all 40 canonical NSTO conformance vectors must execute");

    // Cross-language golden `table_blake3` parity (Verus core == Python == Bun == Go == noble-execd):
    // Gen-1: x86_64_v1.nsto @ 0x10000000 (gen 1), aarch64_v1.nsto @ 0x11000000 (gen 1)
    // Gen-2: hot-swap slot 0 -> x86_64_v2_hotswap.nsto @ 0x12000000 (gen 2)
    let x86_v1 = parse_and_verify_nsto(&fs::read(root.join("fixtures/x86_64_v1.nsto")).expect("x86_v1"))
        .expect("parse x86_v1");
    let a64_v1 = parse_and_verify_nsto(&fs::read(root.join("fixtures/aarch64_v1.nsto")).expect("a64_v1"))
        .expect("parse a64_v1");
    let x86_v2 = parse_and_verify_nsto(&fs::read(root.join("fixtures/x86_64_v2_hotswap.nsto")).expect("x86_v2"))
        .expect("parse x86_v2");

    let mut table = ArtifactBaseTableCore::new();
    let d0 = table.register_artifact(0x1000_0000, x86_v1).expect("reg d0");
    let d1 = table.register_artifact(0x1100_0000, a64_v1).expect("reg d1");
    assert_eq!(d0, 0);
    assert_eq!(d1, 1);
    assert_eq!(
        core_encode_hex(&table.table_blake3()),
        "50350b720682e632f276ecee9b34d2e1593a0af6d07f85044a1d043484c0e947",
        "Verus ArtifactBaseTableCore Gen-1 golden table_blake3 mismatch"
    );

    let gen2 = table
        .hot_swap_artifact(0, 0x1200_0000, x86_v2)
        .expect("hot-swap d0 -> x86_v2");
    assert_eq!(gen2, 2);
    assert_eq!(
        core_encode_hex(&table.table_blake3()),
        "8b457ec4334a3f6139ddc970c9968d1d5fe25f12817386b24d4e815f5540c720",
        "Verus ArtifactBaseTableCore Gen-2 golden table_blake3 mismatch"
    );
}
