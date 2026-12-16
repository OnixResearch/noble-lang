#![forbid(unsafe_code)]
//! Pure deterministic tests for `tools/noble-execd` `#![no_std]` `O(artifacts)`
//! `ArtifactBaseTable` Port & framed JSON RPC (`store_linked_port`).

use noble_execd::error::Failure;
use noble_execd::ports::{FixedMonotonicClock, MonotonicNanos};
use noble_execd::rpc::protocol::{
    decode_frame, encode_frame, MAX_REQUEST_FRAME_BYTES, MAX_RESPONSE_FRAME_BYTES,
};
use noble_execd::store_linked_port::{
    compute_nsto_artifact_blake3, encode_hex_32, verify_nsto_hotswap_subsumption,
    verify_nsto_v1_bytes, verify_nsto_v1_with_pins, BaseAddr, DepAdmissionPolicy,
    DeterministicArenaRxMapper, NstoIsa, StoreLinkedAdmitRequest, StoreLinkedBaseTableEngine,
    StoreLinkedBaseTablePort, StoreLinkedHotSwapRequest, StoreLinkedRpcRequest,
    StoreLinkedRpcResponse, StoreLinkedRxMapperPort, MAX_BASE_SLOTS, NSTO_DEP_RECORD_SIZE,
    NSTO_ENTRY_RECORD_SIZE, NSTO_HEADER_SIZE, NSTO_MAGIC, NSTO_TRAMPOLINE_STRIDE, NSTO_VERSION,
    STORE_LINKED_AUTHENTICATED_STATUS, STORE_LINKED_RPC_SCHEMA,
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
    assert!(!cold.execution_admitted);
    assert!(!cold.admitted);
    assert!(!cold.verified);
    assert!(!cold.independent_kernel_verified);
    assert!(cold.wx_clean);
    assert_eq!(cold.unverified_text_bytes, 0);
    assert!(!cold.cache_hit);
    assert!(!cold.hot_swapped);
    assert_eq!(cold.dep_slot_index, 0);
    assert_eq!(cold.base_addr, 0x4000_0000);
    assert_eq!(cold.generation, 1);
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
    assert_eq!(oob_err.code(), "E_NSTO_INVALID_ENTRY_SLOT");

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
    assert!(!swapped.execution_admitted);
    assert!(!swapped.admitted);
    assert!(!swapped.verified);
    assert!(!swapped.independent_kernel_verified);
    assert_eq!(swapped.dep_slot_index, 0);
    assert_eq!(swapped.generation, 2);
    assert_eq!(swapped.entry_count, 3);
    assert_eq!(swapped.artifact_blake3, v2_hex);
    assert_ne!(swapped.base_addr, admitted_v1.base_addr);
    assert_ne!(swapped.table_blake3, admitted_v1.table_blake3);
    assert_eq!(
        engine.resolve_trampoline_addr(0, 2).expect("new slot 2"),
        swapped.base_addr + 16
    );
    assert_eq!(engine.stats().hot_swaps, 1);
    assert_eq!(engine.mapper().map_invocations(), 2);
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
    assert_eq!(err_gadget.code(), "E_NSTO_BAD_TRAMPOLINE_OPCODE");
    assert_eq!(fresh_engine.mapper().map_invocations(), 0);
}

struct FixedBaseListMapper {
    bases: Vec<u64>,
    cursor: usize,
}

impl FixedBaseListMapper {
    fn new(bases: Vec<u64>) -> Self {
        Self { bases, cursor: 0 }
    }
}

impl StoreLinkedRxMapperPort for FixedBaseListMapper {
    fn map_immutable_rx(
        &mut self,
        _artifact_blake3: &[u8; 32],
        rx_code: &[u8],
    ) -> Result<BaseAddr, Failure> {
        if rx_code.is_empty() {
            return Err(Failure::new("E_NSTO_NULL_OR_EMPTY_BASE", "empty rx_code"));
        }
        let addr = *self.bases.get(self.cursor).ok_or_else(|| {
            Failure::new("E_NSTO_ARENA_EXHAUSTED", "fixed base list exhausted")
        })?;
        self.cursor += 1;
        BaseAddr::new(addr)
    }
}

fn decode_hex_bytes(raw: &str) -> Vec<u8> {
    assert!(raw.len().is_multiple_of(2), "even hex len");
    let mut out = Vec::with_capacity(raw.len() / 2);
    for i in (0..raw.len()).step_by(2) {
        out.push(u8::from_str_radix(&raw[i..i + 2], 16).expect("valid hex byte"));
    }
    out
}

fn decode_hex_32_arr(raw: &str) -> [u8; 32] {
    decode_hex_bytes(raw)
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
            let patch = decode_hex_bytes(mutation["bytes_hex"].as_str().expect("bytes_hex"));
            data[off..off + patch.len()].copy_from_slice(&patch);
            data
        }
        "truncate" => {
            let len = usize::try_from(mutation["len"].as_u64().expect("len")).expect("usize");
            data.truncate(len);
            data
        }
        "append_hex" => {
            let extra = decode_hex_bytes(mutation["bytes_hex"].as_str().expect("bytes_hex"));
            data.extend_from_slice(&extra);
            data
        }
        other => panic!("{id}: unsupported NSTO mutation kind `{other}`"),
    }
}

fn assert_execd_error_matches_conformance_spec(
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
            "{vector_id}: unmapped conformance spec error code `{unknown}` (execd got `{rust_error_code}`)"
        ),
    };
    assert!(
        allowed.contains(&rust_error_code),
        "{vector_id}: execd error `{rust_error_code}` does not match conformance spec `{spec_error_code}` (expected one of {allowed:?})"
    );
}

#[test]
fn canonical_table_blake3_golden_digests_match_verus_and_sdks() {
    use std::fs;
    use std::path::Path;

    const GOLDEN_GEN1: &str = "50350b720682e632f276ecee9b34d2e1593a0af6d07f85044a1d043484c0e947";
    const GOLDEN_GEN2: &str = "8b457ec4334a3f6139ddc970c9968d1d5fe25f12817386b24d4e815f5540c720";

    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("tests")
        .join("nsto-conformance-v1");
    let x86_v1 = fs::read(root.join("fixtures/x86_64_v1.nsto")).expect("read x86_64_v1.nsto");
    let a64_v1 = fs::read(root.join("fixtures/aarch64_v1.nsto")).expect("read aarch64_v1.nsto");
    let x86_v2 = fs::read(root.join("fixtures/x86_64_v2_hotswap.nsto"))
        .expect("read x86_64_v2_hotswap.nsto");

    let x86_v1_hex = encode_hex_32(&compute_nsto_artifact_blake3(&x86_v1));
    let a64_v1_hex = encode_hex_32(&compute_nsto_artifact_blake3(&a64_v1));
    let x86_v2_hex = encode_hex_32(&compute_nsto_artifact_blake3(&x86_v2));

    let mapper = FixedBaseListMapper::new(vec![
        0x1000_0000, // slot 0: x86_64_v1.nsto (gen 1)
        0x1100_0000, // slot 1: aarch64_v1.nsto (gen 1)
        0x1000_0000, // adversarial retiring-slot alias attempt (MUST fail!)
        0x1200_0000, // slot 0 hot-swap: x86_64_v2_hotswap.nsto (gen 2)
    ]);
    let clock = FixedMonotonicClock::new(MonotonicNanos::new(1_000_000));
    let mut engine =
        StoreLinkedBaseTableEngine::new(mapper, clock, DepAdmissionPolicy::AllowUnresolvedDeps);

    let r0 = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: x86_v1_hex.clone(),
            nsto_bytes: x86_v1,
        })
        .expect("admit x86_v1");
    assert_eq!(r0.dep_slot_index, 0);
    assert_eq!(r0.base_addr, 0x1000_0000);
    assert_eq!(r0.generation, 1);

    let r1 = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: a64_v1_hex,
            nsto_bytes: a64_v1,
        })
        .expect("admit a64_v1");
    assert_eq!(r1.dep_slot_index, 1);
    assert_eq!(r1.base_addr, 0x1100_0000);
    assert_eq!(r1.generation, 1);
    assert_eq!(r1.table_blake3, GOLDEN_GEN1, "noble-execd Gen-1 golden table_blake3 mismatch");
    assert_eq!(
        encode_hex_32(&engine.table_blake3()),
        GOLDEN_GEN1,
        "engine.table_blake3() Gen-1 golden mismatch"
    );

    // Retiring-slot VA aliasing hot-swap MUST fail closed and leave table_blake3 unchanged!
    let err_alias = engine
        .hot_swap_artifact(&StoreLinkedHotSwapRequest {
            dep_slot_index: 0,
            expected_old_artifact_blake3: x86_v1_hex.clone(),
            expected_new_artifact_blake3: x86_v2_hex.clone(),
            new_nsto_bytes: x86_v2.clone(),
        })
        .expect_err("retiring-slot VA alias must fail closed");
    assert_eq!(err_alias.code(), "E_NSTO_BASE_OVERLAP");
    assert_eq!(encode_hex_32(&engine.table_blake3()), GOLDEN_GEN1);
    assert_eq!(engine.lookup_slot(0).expect("slot 0").generation(), 1);

    // Disjoint hot-swap slot 0 -> x86_64_v2_hotswap.nsto @ 0x12000000 (gen 2) matches GOLDEN_GEN2!
    let r_swap = engine
        .hot_swap_artifact(&StoreLinkedHotSwapRequest {
            dep_slot_index: 0,
            expected_old_artifact_blake3: x86_v1_hex,
            expected_new_artifact_blake3: x86_v2_hex,
            new_nsto_bytes: x86_v2,
        })
        .expect("hot-swap slot 0 -> x86_v2");
    assert_eq!(r_swap.dep_slot_index, 0);
    assert_eq!(r_swap.base_addr, 0x1200_0000);
    assert_eq!(r_swap.generation, 2);
    assert_eq!(engine.lookup_slot(1).expect("slot 1").generation(), 1);
    assert_eq!(r_swap.table_blake3, GOLDEN_GEN2, "noble-execd Gen-2 golden table_blake3 mismatch");
    assert_eq!(
        encode_hex_32(&engine.table_blake3()),
        GOLDEN_GEN2,
        "engine.table_blake3() Gen-2 golden mismatch"
    );
}

#[test]
fn canonical_nsto_conformance_v1_execd_and_verus_core_40_of_40() {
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
    assert_eq!(
        doc["known_divergences"]
            .as_array()
            .expect("known_divergences")
            .len(),
        0
    );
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

        let want_art = v["expected_artifact_blake3"]
            .as_str()
            .map(decode_hex_32_arr);
        let want_code = v["expected_code_blake3"].as_str().map(decode_hex_32_arr);
        let want_isa = v["expected_isa_wire_id"]
            .as_u64()
            .map(|n| u32::try_from(n).expect("isa u32"));

        match op {
            "verify" => {
                let execd_res = verify_nsto_v1_with_pins(
                    &cand_bytes,
                    want_art.as_ref(),
                    want_code.as_ref(),
                    want_isa,
                );
                let core_res = parse_and_verify_nsto_with_pins(
                    &cand_bytes,
                    want_art.as_ref(),
                    want_code.as_ref(),
                    want_isa,
                );
                if expected_accept {
                    let img = execd_res
                        .unwrap_or_else(|e| panic!("{id}: execd rejected valid vector: {e}"));
                    let core = core_res
                        .unwrap_or_else(|e| panic!("{id}: Verus core rejected valid vector: {e:?}"));
                    assert_eq!(
                        encode_hex_32(img.artifact_blake3()),
                        v["expected_artifact_blake3"].as_str().expect("art b3"),
                        "{id}: execd artifact_blake3"
                    );
                    assert_eq!(
                        encode_hex_32(img.code_blake3()),
                        v["expected_code_blake3"].as_str().expect("code b3"),
                        "{id}: execd code_blake3"
                    );
                    assert_eq!(img.artifact_blake3(), &core.artifact_blake3(), "{id}: art hash parity");
                    assert_eq!(img.code_blake3(), &core.code_blake3(), "{id}: code hash parity");
                    assert_eq!(img.isa().wire_id(), want_isa.expect("isa"), "{id}: isa parity");
                    assert_eq!(img.unverified_text_bytes(), 0, "{id}: zero unverified text bytes");
                    assert_eq!(
                        img.entry_count(),
                        u32::try_from(v["expected_entry_count"].as_u64().expect("entries"))
                            .expect("u32"),
                        "{id}: entry_count"
                    );
                    assert_eq!(
                        img.dep_count(),
                        u32::try_from(v["expected_dep_count"].as_u64().expect("deps")).expect("u32"),
                        "{id}: dep_count"
                    );

                    // Also exercise full StoreLinkedBaseTableEngine admission on every positive vector!
                    let mut engine = new_engine(DepAdmissionPolicy::AllowUnresolvedDeps);
                    let resp = engine
                        .admit_artifact(&StoreLinkedAdmitRequest {
                            expected_artifact_blake3: encode_hex_32(img.artifact_blake3()),
                            nsto_bytes: cand_bytes,
                        })
                        .unwrap_or_else(|e| panic!("{id}: execd engine rejected valid vector: {e}"));
                    assert_eq!(resp.status, STORE_LINKED_AUTHENTICATED_STATUS);
                    assert!(resp.authenticated);
                    assert!(!resp.execution_admitted);
                    assert!(!resp.admitted);
                    assert!(!resp.verified);
                    assert!(!resp.independent_kernel_verified);
                    assert!(resp.wx_clean);
                    assert_eq!(resp.unverified_text_bytes, 0);
                } else {
                    let execd_err = execd_res
                        .expect_err(&format!("{id}: execd MUST reject adversarial NSTO vector"));
                    let core_err = core_res
                        .expect_err(&format!("{id}: Verus core MUST reject adversarial NSTO vector"));
                    assert_eq!(
                        execd_err.code(),
                        core_err.code,
                        "{id}: execd error `{}` != Verus core error `{}`",
                        execd_err.code(),
                        core_err.code
                    );
                    let spec_err = v["expected_error_code"].as_str().expect("expected_error_code");
                    assert_execd_error_matches_conformance_spec(id, spec_err, execd_err.code());
                }
            }
            "hotswap" => {
                let base_rel = v["base_nsto_file"].as_str().expect("base_nsto_file");
                let old_bytes = fs::read(root.join(base_rel)).expect("read base_nsto_file");
                let old_img = verify_nsto_v1_bytes(&old_bytes).expect("valid old execd");
                let old_core = parse_and_verify_nsto(&old_bytes).expect("valid old core");

                let execd_res = verify_nsto_v1_with_pins(
                    &cand_bytes,
                    want_art.as_ref(),
                    want_code.as_ref(),
                    want_isa,
                )
                .and_then(|cand| {
                    verify_nsto_hotswap_subsumption(&old_img, &cand)?;
                    Ok(cand)
                });
                let core_res = parse_and_verify_nsto_with_pins(
                    &cand_bytes,
                    want_art.as_ref(),
                    want_code.as_ref(),
                    want_isa,
                )
                .and_then(|cand| {
                    let mut tbl = ArtifactBaseTableCore::new();
                    let dep_idx = tbl.register_artifact(0x1000_0000, old_core)?;
                    let gen = tbl.hot_swap_artifact(dep_idx, 0x2000_0000, cand.clone())?;
                    Ok((cand, gen))
                });

                // Also verify StoreLinkedBaseTableEngine enforces identical accept/reject + zero RX map on reject!
                let mut engine = new_engine(DepAdmissionPolicy::AllowUnresolvedDeps);
                let old_hex = encode_hex_32(old_img.artifact_blake3());
                let _ = engine
                    .admit_artifact(&StoreLinkedAdmitRequest {
                        expected_artifact_blake3: old_hex.clone(),
                        nsto_bytes: old_bytes,
                    })
                    .expect("admit base into execd engine");
                let cand_pin_hex = v["expected_artifact_blake3"]
                    .as_str()
                    .map(String::from)
                    .unwrap_or_else(|| encode_hex_32(&compute_nsto_artifact_blake3(&cand_bytes)));
                let engine_res = engine.hot_swap_artifact(&StoreLinkedHotSwapRequest {
                    dep_slot_index: 0,
                    expected_old_artifact_blake3: old_hex,
                    expected_new_artifact_blake3: cand_pin_hex,
                    new_nsto_bytes: cand_bytes,
                });

                if expected_accept {
                    let cand_img = execd_res
                        .unwrap_or_else(|e| panic!("{id}: execd rejected valid hotswap: {e}"));
                    let (cand_core, gen) = core_res
                        .unwrap_or_else(|e| panic!("{id}: Verus core rejected valid hotswap: {e:?}"));
                    let swap_resp = engine_res
                        .unwrap_or_else(|e| panic!("{id}: execd engine rejected valid hotswap: {e}"));
                    assert_eq!(gen, 2);
                    assert_eq!(swap_resp.generation, 2);
                    assert!(swap_resp.hot_swapped);
                    assert!(!swap_resp.execution_admitted);
                    assert!(!swap_resp.admitted);
                    assert!(!swap_resp.verified);
                    assert!(!swap_resp.independent_kernel_verified);
                    assert_eq!(cand_img.artifact_blake3(), &cand_core.artifact_blake3());
                    assert_eq!(cand_img.code_blake3(), &cand_core.code_blake3());
                    assert_eq!(engine.mapper().map_invocations(), 2);
                } else {
                    let execd_err = execd_res
                        .expect_err(&format!("{id}: execd MUST reject invalid hotswap"));
                    let core_err = core_res
                        .expect_err(&format!("{id}: Verus core MUST reject invalid hotswap"));
                    let engine_err = engine_res
                        .expect_err(&format!("{id}: execd engine MUST reject invalid hotswap"));
                    assert_eq!(
                        execd_err.code(),
                        core_err.code,
                        "{id}: execd hotswap error `{}` != Verus core error `{}`",
                        execd_err.code(),
                        core_err.code
                    );
                    assert_eq!(
                        engine_err.code(),
                        core_err.code,
                        "{id}: execd engine hotswap error `{}` != Verus core error `{}`",
                        engine_err.code(),
                        core_err.code
                    );
                    assert_eq!(
                        engine.mapper().map_invocations(),
                        1,
                        "{id}: rejected hot-swap must allocate ZERO RX mappings"
                    );
                    let spec_err = v["expected_error_code"].as_str().expect("expected_error_code");
                    assert_execd_error_matches_conformance_spec(id, spec_err, execd_err.code());
                }
            }
            other => panic!("{id}: unsupported operation `{other}`"),
        }
        executed += 1;
    }
    assert_eq!(executed, 40, "all 40 canonical NSTO conformance vectors must execute");
}

#[test]
fn hotswap_rejects_dependency_on_evicted_old_artifact_under_require_deps_admitted() {
    let mut engine = new_engine(DepAdmissionPolicy::RequireDepsAdmitted);

    let v1 = build_nsto(
        NstoIsa::X86_64Baseline,
        &[],
        &[EntrySpec {
            contract_id: cid(201),
            body: &X86_ADD,
            pre_gap: &[],
            stack_bound_bytes: 128,
            cap_mask: 0x0F,
        }],
        &[],
    );
    let v1_hash = compute_nsto_artifact_blake3(&v1);
    let v1_hex = encode_hex_32(&v1_hash);

    let admitted = engine
        .admit_artifact(&StoreLinkedAdmitRequest {
            expected_artifact_blake3: v1_hex.clone(),
            nsto_bytes: v1,
        })
        .expect("admit v1");
    assert_eq!(admitted.dep_slot_index, 0);

    // Build replacement v2 that satisfies subsumption over v1, EXCEPT it declares a
    // dependency on v1 itself (which is being evicted from slot 0 in this exact hot-swap).
    let v2_depends_on_evicted = build_nsto(
        NstoIsa::X86_64Baseline,
        &[(v1_hash, cid(201))],
        &[EntrySpec {
            contract_id: cid(201),
            body: &X86_ADD,
            pre_gap: &[0xCC, 0xCC],
            stack_bound_bytes: 64,
            cap_mask: 0x07,
        }],
        &[],
    );
    let v2_hex = encode_hex_32(&compute_nsto_artifact_blake3(&v2_depends_on_evicted));

    let err = engine
        .hot_swap_artifact(&StoreLinkedHotSwapRequest {
            dep_slot_index: 0,
            expected_old_artifact_blake3: v1_hex.clone(),
            expected_new_artifact_blake3: v2_hex,
            new_nsto_bytes: v2_depends_on_evicted,
        })
        .expect_err("hot-swap depending on evicted old_key MUST fail closed");
    assert_eq!(err.code(), "E_NSTO_DEP_NOT_ADMITTED");
    assert_eq!(
        engine.lookup_slot(0).expect("slot 0 intact").artifact_blake3(),
        v1_hex,
        "failed hot-swap must leave slot 0 unchanged"
    );
    assert_eq!(
        engine.mapper().map_invocations(),
        1,
        "failed hot-swap must allocate zero additional RX pages"
    );
}
