#![forbid(unsafe_code)]
//! Pure deterministic tests for `tools/noble-execd` `#![no_std]` `O(artifacts)`
//! `ArtifactBaseTable` Port & framed JSON RPC (`store_linked_port`).

use noble_execd::ports::{FixedMonotonicClock, MonotonicNanos};
use noble_execd::rpc::protocol::{
    decode_frame, encode_frame, MAX_REQUEST_FRAME_BYTES, MAX_RESPONSE_FRAME_BYTES,
};
use noble_execd::store_linked_port::{
    compute_nsto_artifact_blake3, encode_hex_32, DepAdmissionPolicy, DeterministicArenaRxMapper,
    NstoIsa, StoreLinkedAdmitRequest, StoreLinkedBaseTableEngine, StoreLinkedBaseTablePort,
    StoreLinkedHotSwapRequest, StoreLinkedRpcRequest, StoreLinkedRpcResponse, MAX_BASE_SLOTS,
    NSTO_DEP_RECORD_SIZE, NSTO_ENTRY_RECORD_SIZE, NSTO_HEADER_SIZE, NSTO_MAGIC,
    NSTO_TRAMPOLINE_STRIDE, NSTO_VERSION, STORE_LINKED_AUTHENTICATED_STATUS,
    STORE_LINKED_RPC_SCHEMA,
};

struct EntrySpec<'a> {
    contract_id: [u8; 32],
    body: &'a [u8],
    pre_gap: &'a [u8],
    stack_bound_bytes: u32,
    cap_mask: u64,
}

fn build_nsto(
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
        body_offsets.push(u32::try_from(rx_code.len()).expect("body_off"));
        rx_code.extend_from_slice(entry.body);
    }
    rx_code.extend_from_slice(tail_pad);

    for (idx, &body_off) in body_offsets.iter().enumerate() {
        let slot_idx = u32::try_from(idx).expect("slot_idx");
        let slot_off = idx * 8;
        let tramp = match isa {
            NstoIsa::X86_64Baseline => {
                let rel32 = i32::try_from(body_off - (slot_idx * 8 + 5)).expect("rel32");
                let r = rel32.to_le_bytes();
                [0xE9, r[0], r[1], r[2], r[3], 0xCC, 0xCC, 0xCC]
            }
            NstoIsa::Aarch64Neon => {
                let delta = body_off - slot_idx * 8;
                let insn = 0x1400_0000u32 | (delta / 4);
                let w = insn.to_le_bytes();
                [w[0], w[1], w[2], w[3], 0x00, 0x00, 0x20, 0xD4]
            }
        };
        rx_code[slot_off..slot_off + 8].copy_from_slice(&tramp);
    }

    let mut out = Vec::with_capacity(code_offset + rx_code.len());
    out.extend_from_slice(&NSTO_MAGIC);
    out.extend_from_slice(&NSTO_VERSION.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&isa.wire_id().to_le_bytes());
    out.extend_from_slice(&entry_count.to_le_bytes());
    out.extend_from_slice(&dep_count.to_le_bytes());
    out.extend_from_slice(&NSTO_TRAMPOLINE_STRIDE.to_le_bytes());
    out.extend_from_slice(&u64::try_from(code_offset).expect("u64").to_le_bytes());
    out.extend_from_slice(&u64::try_from(rx_code.len()).expect("u64").to_le_bytes());
    for (dh, da) in deps {
        out.extend_from_slice(dh);
        out.extend_from_slice(da);
    }
    for (idx, entry) in entries.iter().enumerate() {
        let slot_idx = u32::try_from(idx).expect("slot_idx");
        let body_len = u32::try_from(entry.body.len()).expect("body_len");
        out.extend_from_slice(&entry.contract_id);
        out.extend_from_slice(&slot_idx.to_le_bytes());
        out.extend_from_slice(&body_offsets[idx].to_le_bytes());
        out.extend_from_slice(&body_len.to_le_bytes());
        out.extend_from_slice(&entry.stack_bound_bytes.to_le_bytes());
        out.extend_from_slice(&entry.cap_mask.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
    }
    out.resize(code_offset, 0u8);
    out.extend_from_slice(&rx_code);
    out
}

fn cid(tag: u16) -> [u8; 32] {
    *blake3::hash(&tag.to_le_bytes()).as_bytes()
}

fn new_engine(
    dep_policy: DepAdmissionPolicy,
) -> StoreLinkedBaseTableEngine<DeterministicArenaRxMapper, FixedMonotonicClock> {
    let mapper = DeterministicArenaRxMapper::new(0x4000_0000, 16 * 1024 * 1024)
        .expect("arena mapper");
    let clock = FixedMonotonicClock::new(MonotonicNanos::new(1_000_000));
    StoreLinkedBaseTableEngine::new(mapper, clock, dep_policy)
}

const X86_ADD: [u8; 4] = [0x8D, 0x04, 0x37, 0xC3];
const X86_XOR: [u8; 5] = [0x89, 0xF8, 0x31, 0xF0, 0xC3];
const A64_ADD: [u8; 8] = [0x00, 0x00, 0x01, 0x0B, 0xC0, 0x03, 0x5F, 0xD6];

#[test]
fn o_artifacts_cold_admit_warm_cache_hit_and_framed_rpc() {
    let mut engine = new_engine(DepAdmissionPolicy::RequireDepsAdmitted);

    let dep_bytes = build_nsto(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(1),
                body: &X86_ADD,
                pre_gap: &[],
                stack_bound_bytes: 64,
                cap_mask: 0x0F,
            },
            EntrySpec {
                contract_id: cid(2),
                body: &X86_XOR,
                pre_gap: &[0xCC, 0xCC],
                stack_bound_bytes: 128,
                cap_mask: 0x1F,
            },
        ],
        &[0xCC],
    );
    let dep_hash = compute_nsto_artifact_blake3(&dep_bytes);
    let dep_hex = encode_hex_32(&dep_hash);

    // Cold admission via framed RPC.
    let req_frame = encode_frame(
        &StoreLinkedRpcRequest::AdmitArtifact(StoreLinkedAdmitRequest {
            expected_artifact_blake3: dep_hex.clone(),
            nsto_bytes: dep_bytes.clone(),
        }),
        MAX_REQUEST_FRAME_BYTES,
    )
    .expect("encode admit req");
    let resp_frame = engine.handle_rpc_frame(&req_frame).expect("handle frame");
    let resp: StoreLinkedRpcResponse =
        decode_frame(&resp_frame, MAX_RESPONSE_FRAME_BYTES).expect("decode resp");

    let cold = match resp {
        StoreLinkedRpcResponse::Admitted(a) => a,
        other => panic!("expected Admitted, got {other:?}"),
    };
    assert_eq!(cold.schema, STORE_LINKED_RPC_SCHEMA);
    assert_eq!(cold.status, STORE_LINKED_AUTHENTICATED_STATUS);
    assert!(cold.authenticated);
    assert!(!cold.admitted);
    assert!(!cold.verified);
    assert!(!cold.independent_kernel_verified);
    assert!(cold.wx_clean);
    assert_eq!(cold.unverified_text_bytes, 0);
    assert!(!cold.cache_hit);
    assert!(!cold.hot_swapped);
    assert_eq!(cold.dep_slot_index, 0);
    assert_eq!(cold.base_addr, 0x4000_0000);
    assert_eq!(cold.entry_count, 2);
    assert_eq!(cold.slot_count, 1);
    assert_eq!(engine.mapper().map_invocations(), 1);

    // Warm cache hit: same artifact admitted again allocates ZERO extra RX mappings.
    engine.clock_mut().advance_by(50_000);
    let warm = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: dep_hex.clone(),
            nsto_bytes: dep_bytes.clone(),
        })
        .expect("warm cache hit must succeed");
    assert!(warm.cache_hit);
    assert!(!warm.hot_swapped);
    assert_eq!(warm.dep_slot_index, cold.dep_slot_index);
    assert_eq!(warm.base_addr, cold.base_addr);
    assert_eq!(warm.table_blake3, cold.table_blake3);
    assert_eq!(engine.mapper().map_invocations(), 1);
    assert_eq!(engine.stats().cold_admissions, 1);
    assert_eq!(engine.stats().warm_hits, 1);

    // Resolve fixed-stride 8-byte trampoline addresses.
    assert_eq!(
        engine.resolve_trampoline_addr(0, 0).expect("slot 0"),
        0x4000_0000
    );
    assert_eq!(
        engine.resolve_trampoline_addr(0, 1).expect("slot 1"),
        0x4000_0008
    );
    let oob_err = engine
        .resolve_trampoline_addr(0, 2)
        .expect_err("entry slot OOB must fail");
    assert_eq!(oob_err.code(), "E_NSTO_ENTRY_SLOT_OOB");

    // Dependent artifact fails if dependency is missing, succeeds once dependency is admitted.
    let missing_dep_hash = *blake3::hash(b"missing-dep").as_bytes();
    let bad_caller = build_nsto(
        NstoIsa::X86_64Baseline,
        &[(missing_dep_hash, cid(900))],
        &[EntrySpec {
            contract_id: cid(3),
            body: &X86_ADD,
            pre_gap: &[],
            stack_bound_bytes: 32,
            cap_mask: 0x1,
        }],
        &[],
    );
    let err_dep = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: encode_hex_32(&compute_nsto_artifact_blake3(&bad_caller)),
            nsto_bytes: bad_caller,
        })
        .expect_err("unadmitted dependency must fail closed");
    assert_eq!(err_dep.code(), "E_NSTO_DEP_NOT_ADMITTED");

    let good_caller = build_nsto(
        NstoIsa::X86_64Baseline,
        &[(dep_hash, cid(901))],
        &[EntrySpec {
            contract_id: cid(4),
            body: &X86_ADD,
            pre_gap: &[],
            stack_bound_bytes: 32,
            cap_mask: 0x1,
        }],
        &[],
    );
    let caller_resp = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: encode_hex_32(&compute_nsto_artifact_blake3(&good_caller)),
            nsto_bytes: good_caller,
        })
        .expect("caller with admitted dep must succeed");
    assert_eq!(caller_resp.dep_slot_index, 1);
    assert_eq!(caller_resp.dep_count, 1);
    assert_ne!(caller_resp.base_addr, cold.base_addr);

    // Also verify AArch64 artifact admission.
    let a64_bytes = build_nsto(
        NstoIsa::Aarch64Neon,
        &[],
        &[EntrySpec {
            contract_id: cid(5),
            body: &A64_ADD,
            pre_gap: &[0x1F, 0x20, 0x03, 0xD5],
            stack_bound_bytes: 32,
            cap_mask: 0x3,
        }],
        &[],
    );
    let a64_resp = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: encode_hex_32(&compute_nsto_artifact_blake3(&a64_bytes)),
            nsto_bytes: a64_bytes,
        })
        .expect("AArch64 NSTO admit must succeed");
    assert_eq!(a64_resp.dep_slot_index, 2);
    assert_eq!(a64_resp.isa_wire_id, 4);
}

#[test]
fn zero_rebuild_atomic_hotswap_and_subsumption_negative_controls() {
    let mut engine = new_engine(DepAdmissionPolicy::AllowUnresolvedDeps);

    let v1 = build_nsto(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(10),
                body: &X86_ADD,
                pre_gap: &[],
                stack_bound_bytes: 128,
                cap_mask: 0b1111,
            },
            EntrySpec {
                contract_id: cid(11),
                body: &X86_XOR,
                pre_gap: &[],
                stack_bound_bytes: 256,
                cap_mask: 0b0111,
            },
        ],
        &[],
    );
    let v1_hex = encode_hex_32(&compute_nsto_artifact_blake3(&v1));
    let admitted_v1 = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: v1_hex.clone(),
            nsto_bytes: v1,
        })
        .expect("admit v1");

    // v2 shifts body_offsets, adds a 3rd slot, tightens stack & attenuates capabilities!
    let v2_body = [0x90, 0x90, 0x8D, 0x04, 0x37, 0xC3];
    let v2 = build_nsto(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(10),
                body: &v2_body,
                pre_gap: &[0xCC; 8],
                stack_bound_bytes: 64,
                cap_mask: 0b0101,
            },
            EntrySpec {
                contract_id: cid(11),
                body: &X86_XOR,
                pre_gap: &[0x90; 4],
                stack_bound_bytes: 256,
                cap_mask: 0b0111,
            },
            EntrySpec {
                contract_id: cid(12),
                body: &X86_ADD,
                pre_gap: &[0xCC; 2],
                stack_bound_bytes: 32,
                cap_mask: 0xFF,
            },
        ],
        &[0xCC],
    );
    let v2_hex = encode_hex_32(&compute_nsto_artifact_blake3(&v2));

    // Negative control: capability escalation rejected BEFORE swapping slot.
    let bad_cap = build_nsto(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(10),
                body: &X86_ADD,
                pre_gap: &[],
                stack_bound_bytes: 128,
                cap_mask: 0b1_1111, // escalated bit 4!
            },
            EntrySpec {
                contract_id: cid(11),
                body: &X86_XOR,
                pre_gap: &[],
                stack_bound_bytes: 256,
                cap_mask: 0b0111,
            },
        ],
        &[],
    );
    let err_cap = engine
        .hot_swap_artifact(&StoreLinkedHotSwapRequest {
            dep_slot_index: 0,
            expected_old_artifact_blake3: v1_hex.clone(),
            expected_new_artifact_blake3: encode_hex_32(&compute_nsto_artifact_blake3(&bad_cap)),
            new_nsto_bytes: bad_cap,
        })
        .expect_err("cap escalation must fail");
    assert_eq!(err_cap.code(), "E_NSTO_HOTSWAP_CAP_ESCALATION");
    assert_eq!(
        engine.lookup_slot(0).expect("slot 0").artifact_blake3(),
        v1_hex
    );

    // Negative control: stack bound widening rejected.
    let bad_stack = build_nsto(
        NstoIsa::X86_64Baseline,
        &[],
        &[
            EntrySpec {
                contract_id: cid(10),
                body: &X86_ADD,
                pre_gap: &[],
                stack_bound_bytes: 129, // > 128!
                cap_mask: 0b1111,
            },
            EntrySpec {
                contract_id: cid(11),
                body: &X86_XOR,
                pre_gap: &[],
                stack_bound_bytes: 256,
                cap_mask: 0b0111,
            },
        ],
        &[],
    );
    let err_stack = engine
        .hot_swap_artifact(&StoreLinkedHotSwapRequest {
            dep_slot_index: 0,
            expected_old_artifact_blake3: v1_hex.clone(),
            expected_new_artifact_blake3: encode_hex_32(&compute_nsto_artifact_blake3(&bad_stack)),
            new_nsto_bytes: bad_stack,
        })
        .expect_err("stack widening must fail");
    assert_eq!(err_stack.code(), "E_NSTO_HOTSWAP_STACK_WIDENED");

    // Negative control: CAS old-pin mismatch rejected.
    let err_cas = engine
        .hot_swap_artifact(&StoreLinkedHotSwapRequest {
            dep_slot_index: 0,
            expected_old_artifact_blake3: encode_hex_32(&[0xAA; 32]),
            expected_new_artifact_blake3: v2_hex.clone(),
            new_nsto_bytes: v2.clone(),
        })
        .expect_err("wrong old CAS pin must fail");
    assert_eq!(err_cas.code(), "E_NSTO_HOTSWAP_OLD_PIN_MISMATCH");

    // Valid atomic hot-swap via framed RPC!
    let swap_frame = encode_frame(
        &StoreLinkedRpcRequest::HotSwapArtifact(StoreLinkedHotSwapRequest {
            dep_slot_index: 0,
            expected_old_artifact_blake3: v1_hex,
            expected_new_artifact_blake3: v2_hex.clone(),
            new_nsto_bytes: v2,
        }),
        MAX_REQUEST_FRAME_BYTES,
    )
    .expect("encode hotswap");
    let resp_frame = engine.handle_rpc_frame(&swap_frame).expect("dispatch hotswap");
    let resp: StoreLinkedRpcResponse =
        decode_frame(&resp_frame, MAX_RESPONSE_FRAME_BYTES).expect("decode hotswap");
    let swapped = match resp {
        StoreLinkedRpcResponse::Admitted(a) => a,
        other => panic!("expected Admitted on hot-swap, got {other:?}"),
    };
    assert!(swapped.hot_swapped);
    assert!(!swapped.cache_hit);
    assert_eq!(swapped.dep_slot_index, 0);
    assert_eq!(swapped.entry_count, 3);
    assert_eq!(swapped.artifact_blake3, v2_hex);
    assert_ne!(swapped.base_addr, admitted_v1.base_addr);
    assert_ne!(swapped.table_blake3, admitted_v1.table_blake3);
    assert_eq!(
        engine.resolve_trampoline_addr(0, 2).expect("new slot 2"),
        swapped.base_addr + 16
    );
    assert_eq!(engine.stats().hot_swaps, 1);
}

#[test]
fn table_full_fail_closed_at_max_base_slots_and_1bit_tamper_rejected() {
    let mut engine = new_engine(DepAdmissionPolicy::AllowUnresolvedDeps);
    let mut first_artifact: Option<(String, Vec<u8>)> = None;

    for i in 0..MAX_BASE_SLOTS {
        let tag = u16::try_from(1000 + i).expect("tag");
        let nsto = build_nsto(
            NstoIsa::X86_64Baseline,
            &[],
            &[EntrySpec {
                contract_id: cid(tag),
                body: &X86_ADD,
                pre_gap: &[],
                stack_bound_bytes: 32,
                cap_mask: 0x1,
            }],
            &[],
        );
        let hex = encode_hex_32(&compute_nsto_artifact_blake3(&nsto));
        if i == 0 {
            first_artifact = Some((hex.clone(), nsto.clone()));
        }
        let resp = engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: hex,
                nsto_bytes: nsto,
            })
            .expect("admit within 64-slot capacity");
        assert_eq!(usize::try_from(resp.dep_slot_index).expect("usize"), i);
    }
    assert_eq!(engine.slot_count(), MAX_BASE_SLOTS);

    // 65th distinct artifact MUST fail closed with E_NSTO_BASE_TABLE_FULL.
    let overflow_nsto = build_nsto(
        NstoIsa::X86_64Baseline,
        &[],
        &[EntrySpec {
            contract_id: cid(9999),
            body: &X86_ADD,
            pre_gap: &[],
            stack_bound_bytes: 32,
            cap_mask: 0x1,
        }],
        &[],
    );
    let maps_before = engine.mapper().map_invocations();
    let err_full = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: encode_hex_32(&compute_nsto_artifact_blake3(&overflow_nsto)),
            nsto_bytes: overflow_nsto.clone(),
        })
        .expect_err("65th artifact must fail closed when table is full");
    assert_eq!(err_full.code(), "E_NSTO_BASE_TABLE_FULL");
    assert_eq!(engine.mapper().map_invocations(), maps_before);

    // Warm cache hit on already-admitted slot 0 still succeeds even when full,
    // while 1-bit tamper on slot 0 bytes MUST be rejected fail-closed!
    let (slot0_hex, mut slot0_bytes) = first_artifact.expect("slot 0 saved");
    let warm_hit = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: slot0_hex.clone(),
            nsto_bytes: slot0_bytes.clone(),
        })
        .expect("warm hit on full table must succeed");
    assert!(warm_hit.cache_hit);
    assert_eq!(warm_hit.dep_slot_index, 0);

    let last = slot0_bytes.len() - 1;
    slot0_bytes[last] ^= 0x01;
    let err_tamper = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: slot0_hex,
            nsto_bytes: slot0_bytes,
        })
        .expect_err("1-bit tamper on warm-cached artifact must fail closed");
    assert_eq!(err_tamper.code(), "E_NSTO_ARTIFACT_PIN_MISMATCH");

    // 1-bit tamper on cold artifact + indirect 0xFF gadget with matching digest rejected before mapping!
    let mut fresh_engine = new_engine(DepAdmissionPolicy::AllowUnresolvedDeps);
    let mut gadget_nsto = overflow_nsto;
    let code_off = usize::try_from(u64::from_le_bytes(
        gadget_nsto[32..40].try_into().expect("code_off"),
    ))
    .expect("usize");
    gadget_nsto[code_off] = 0xFF;
    gadget_nsto[code_off + 1] = 0xE0;
    let err_gadget = fresh_engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: encode_hex_32(&compute_nsto_artifact_blake3(&gadget_nsto)),
            nsto_bytes: gadget_nsto,
        })
        .expect_err("indirect 0xFF gadget must fail closed before RX mapping");
    assert_eq!(err_gadget.code(), "E_NSTO_TRAMPOLINE_INDIRECT_GADGET");
    assert_eq!(fresh_engine.mapper().map_invocations(), 0);
}
