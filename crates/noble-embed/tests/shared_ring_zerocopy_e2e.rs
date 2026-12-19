#![forbid(unsafe_code)]
//! Zero-VM-Exit Shared-Memory SPSC Ring & `virtio-vsock` E2E Throughput, Latency & Fail-Closed
//! Security Suite (`crates/noble-embed/tests/shared_ring_zerocopy_e2e.rs`).

use std::sync::Arc;
use std::thread;
use std::time::Instant;

use noble_embed::shared_ring_io::{
    audit_linear_ring_ownership, compute_descriptor_tag_prefix, create_shared_spsc_ring_pair,
    create_shared_spsc_ring_pair_with_cursor, decode_and_verify_vsock_frame, dispatch_echo_into,
    dispatch_validated_descriptor, encode_vsock_connect_line, encode_vsock_frame,
    encode_vsock_ok_line, parse_vsock_connect_line, parse_vsock_frame_header, parse_vsock_ok_line,
    validate_descriptor_for_arena, validate_raw_ring_header, BatchDoorbellPolicy, CompletionSlot,
    DescriptorSlot, RawRingCursorHeader, RingCapacity, RingKernelOp, RingSecurityPolicy,
    SharedRingErrorKind, SlotOwner, ADLER32_INIT, COMP_FLAG_MATCH_FOUND, COMP_FLAG_OK,
    COMP_STATUS_OK, DESC_FLAG_AUTHENTICATED_TAG, VSOCK_FLAG_REQUEST, VSOCK_FRAME_HEADER_BYTES,
    VSOCK_MAX_FRAME_PAYLOAD_BYTES,
};

/// Simple deterministic SplitMix64 generator for reproducible arena payloads.
fn fill_deterministic_bytes(buf: &mut [u8], seed: u64) {
    let mut x = seed;
    for chunk in buf.chunks_mut(8) {
        x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = x;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        let bytes = z.to_le_bytes();
        for (dst, &src) in chunk.iter_mut().zip(bytes.iter()) {
            *dst = src;
        }
    }
}

/// Independent textbook RFC 1950 Adler-32 oracle (single-byte loop, modulo every step).
fn reference_adler32(data: &[u8], init: u32) -> u32 {
    let mut s1 = (init & 0xFFFF) % 65_521;
    let mut s2 = ((init >> 16) & 0xFFFF) % 65_521;
    for &b in data {
        s1 = (s1 + u32::from(b)) % 65_521;
        s2 = (s2 + s1) % 65_521;
    }
    (s2 << 16) | s1
}

/// Independent textbook substring search oracle.
fn reference_literal_find(needle: &[u8], haystack: &[u8]) -> Option<usize> {
    if needle.is_empty() || needle.len() > haystack.len() {
        return None;
    }
    haystack
        .windows(needle.len())
        .position(|window| window == needle)
}

#[test]
fn multithreaded_spsc_120k_messages_and_bulk_gbps_bit_exact_parity() {
    // ------------------------------------------------------------------------
    // Part 1: 120,000-message multi-threaded lock-free SPSC control/mixed benchmark
    //         measuring ns/msg, msg/s, doorbell coalescing ratio, and 100% parity.
    // ------------------------------------------------------------------------
    const TOTAL_MSGS: usize = 120_000;
    const RING_CAP: usize = 512;
    const BATCH_DOORBELL: u32 = 64;

    let mut arena_vec = vec![0u8; 64 * 1024];
    fill_deterministic_bytes(&mut arena_vec, 0x5EED_C0DE_0001);

    // Plant 4 distinct well-formed slices inside the shared zero-copy arena:
    // Slice 0: Adler32 (64 B @ 0..64)
    let adler_off: u64 = 0;
    let adler_len: u32 = 64;
    let expected_adler = reference_adler32(
        &arena_vec[adler_off as usize..(adler_off as usize + adler_len as usize)],
        ADLER32_INIT as u32,
    );

    // Slice 1: Blake3Hash (64 B @ 128..192)
    let b3_off: u64 = 128;
    let b3_len: u32 = 64;
    let expected_b3_digest =
        noble_pcc_elf_core::blake3_core::blake3_hash_256(&arena_vec[128..192]);
    let expected_b3_u64 = u64::from_le_bytes([
        expected_b3_digest[0],
        expected_b3_digest[1],
        expected_b3_digest[2],
        expected_b3_digest[3],
        expected_b3_digest[4],
        expected_b3_digest[5],
        expected_b3_digest[6],
        expected_b3_digest[7],
    ]);

    // Slice 2: LiteralFind (needle = 8 B @ 256..264, haystack = 120 B @ 264..384)
    let lf_off: u64 = 256;
    let lf_needle_len: u64 = 8;
    let lf_len: u32 = 128;
    let needle = *b"NOBLE_VM";
    arena_vec[256..264].copy_from_slice(&needle);
    // Ensure clean non-matching haystack except planted offset 73 inside haystack.
    for b in &mut arena_vec[264..384] {
        *b = b'a';
    }
    arena_vec[264 + 73..264 + 73 + 8].copy_from_slice(&needle);
    let expected_lf_pos = reference_literal_find(&needle, &arena_vec[264..384])
        .expect("planted needle must match");
    assert_eq!(expected_lf_pos, 73);

    // Slice 3: Echo (64 B @ 512..576)
    let echo_off: u64 = 512;
    let echo_len: u32 = 64;
    let expected_echo_digest = *blake3::hash(&arena_vec[512..576]).as_bytes();

    let arena: Arc<[u8]> = Arc::from(arena_vec.into_boxed_slice());
    let cap = RingCapacity::new(RING_CAP).expect("valid cap");
    let doorbell = BatchDoorbellPolicy::new(cap, BATCH_DOORBELL).expect("valid batch");
    let (mut host, mut guest) = create_shared_spsc_ring_pair(
        cap,
        doorbell,
        RingSecurityPolicy::VerifyTagIfPresent,
        Arc::clone(&arena),
    )
    .expect("create SPSC ring pair");

    let desc_table = [
        DescriptorSlot::untagged(adler_off, adler_len, RingKernelOp::Adler32, ADLER32_INIT),
        DescriptorSlot::untagged(b3_off, b3_len, RingKernelOp::Blake3Hash, 0),
        DescriptorSlot::untagged(lf_off, lf_len, RingKernelOp::LiteralFind, lf_needle_len),
        DescriptorSlot::untagged(echo_off, echo_len, RingKernelOp::Echo, 0),
    ];

    let start = Instant::now();
    let consumer_handle = thread::spawn(move || {
        let mut handled: usize = 0;
        while handled < TOTAL_MSGS {
            match guest.try_poll_and_dispatch_one() {
                Ok(_comp) => {
                    handled += 1;
                }
                Err(err) if err.kind == SharedRingErrorKind::RingEmpty => {
                    guest.flush_cq_doorbell();
                    guest.flush_sq_release();
                    thread::yield_now();
                }
                Err(err) if err.kind == SharedRingErrorKind::RingFull => {
                    guest.flush_cq_doorbell();
                    thread::yield_now();
                }
                Err(err) => panic!("unexpected guest dispatch error at msg {handled}: {err}"),
            }
        }
        guest.flush_sq_release();
        guest.flush_cq_doorbell();
        guest.cq_doorbell_stats()
    });

    let mut sent: usize = 0;
    let mut recvd: usize = 0;
    while recvd < TOTAL_MSGS {
        // Submit a burst while SQ has space.
        let mut burst = 0usize;
        while sent < TOTAL_MSGS && burst < (BATCH_DOORBELL as usize) {
            let desc = desc_table[sent & 3];
            match host.try_submit(desc) {
                Ok(seq) => {
                    assert_eq!(seq, sent as u32);
                    sent += 1;
                    burst += 1;
                }
                Err(err) if err.kind == SharedRingErrorKind::RingFull => {
                    break;
                }
                Err(err) => panic!("unexpected host submit error at msg {sent}: {err}"),
            }
        }
        if sent == TOTAL_MSGS {
            host.flush_sq_doorbell();
        }
        // Drain completions and assert 100% bit-exact parity.
        let mut drained = false;
        while recvd < TOTAL_MSGS {
            match host.try_recv_completion() {
                Ok(comp) => {
                    drained = true;
                    let CompletionSlot {
                        seq,
                        status,
                        flags,
                        opcode,
                        bytes_processed,
                        result_u64,
                        digest,
                    } = comp;
                    assert_eq!(seq, recvd as u32);
                    assert_eq!(status, COMP_STATUS_OK);
                    match recvd & 3 {
                        0 => {
                            assert_eq!(opcode, RingKernelOp::Adler32.to_u16());
                            assert_eq!(flags, COMP_FLAG_OK);
                            assert_eq!(bytes_processed, adler_len);
                            assert_eq!(result_u64, u64::from(expected_adler));
                        }
                        1 => {
                            assert_eq!(opcode, RingKernelOp::Blake3Hash.to_u16());
                            assert_eq!(flags, COMP_FLAG_OK);
                            assert_eq!(bytes_processed, b3_len);
                            assert_eq!(result_u64, expected_b3_u64);
                            assert_eq!(digest, expected_b3_digest);
                        }
                        2 => {
                            assert_eq!(opcode, RingKernelOp::LiteralFind.to_u16());
                            assert_eq!(flags, COMP_FLAG_OK | COMP_FLAG_MATCH_FOUND);
                            assert_eq!(bytes_processed, lf_len);
                            assert_eq!(result_u64, expected_lf_pos as u64);
                        }
                        _ => {
                            assert_eq!(opcode, RingKernelOp::Echo.to_u16());
                            assert_eq!(flags, COMP_FLAG_OK);
                            assert_eq!(bytes_processed, echo_len);
                            assert_eq!(result_u64, u64::from(echo_len));
                            assert_eq!(digest, expected_echo_digest);
                        }
                    }
                    recvd += 1;
                }
                Err(err) if err.kind == SharedRingErrorKind::RingEmpty => {
                    break;
                }
                Err(err) => panic!("unexpected host recv error at msg {recvd}: {err}"),
            }
        }
        if !drained && burst == 0 {
            host.flush_sq_doorbell();
            host.flush_cq_release();
            thread::yield_now();
        }
    }
    host.flush_cq_release();

    let elapsed = start.elapsed();
    let cq_stats = consumer_handle.join().expect("guest thread panicked");
    let sq_stats = host.sq_doorbell_stats();

    let (sq_hdr, sq_owners) = host.snapshot_sq_for_audit().expect("audit snapshot");
    audit_linear_ring_ownership(&sq_hdr, &sq_owners).expect("SQ linear ownership conserved");
    assert_eq!(sq_hdr.prod_idx, TOTAL_MSGS as u32);
    assert_eq!(sq_hdr.cons_idx, TOTAL_MSGS as u32);

    assert_eq!(sq_stats.messages_submitted, TOTAL_MSGS as u64);
    assert_eq!(cq_stats.messages_submitted, TOTAL_MSGS as u64);
    let sq_saved = sq_stats.vm_exits_saved_ratio();
    let cq_saved = cq_stats.vm_exits_saved_ratio();
    assert!(
        sq_saved >= 0.95,
        "expected SQ doorbell coalescing >= 95%, got {:.4} (kicks={})",
        sq_saved,
        sq_stats.doorbell_kicks
    );
    assert!(
        cq_saved >= 0.90,
        "expected CQ doorbell coalescing >= 90%, got {:.4} (kicks={})",
        cq_saved,
        cq_stats.doorbell_kicks
    );

    let ns_per_msg = (elapsed.as_nanos() as f64) / (TOTAL_MSGS as f64);
    let msgs_per_sec = (TOTAL_MSGS as f64) / elapsed.as_secs_f64();

    // ------------------------------------------------------------------------
    // Part 2: Bulk zero-copy payload GB/s benchmark across Adler32, Blake3Hash,
    //         and LiteralFind over a 4 MiB shared arena (64 KiB / 32 KiB frames).
    // ------------------------------------------------------------------------
    const BULK_FRAMES_PER_OP: usize = 512;
    const BULK_ADLER_LEN: usize = 65_536;
    const BULK_BLAKE3_LEN: usize = 65_536;
    const BULK_LF_NEEDLE_LEN: usize = 16;
    const BULK_LF_HAYSTACK_LEN: usize = 65_536;
    const BULK_LF_TOTAL_LEN: usize = BULK_LF_NEEDLE_LEN + BULK_LF_HAYSTACK_LEN;

    let mut bulk_vec = vec![0u8; 4 * 1024 * 1024];
    fill_deterministic_bytes(&mut bulk_vec, 0xB01C_DA7A_2026);
    let lf_base = 2 * 1024 * 1024;
    let bulk_needle = *b"NOBLE_ZERO_COPY!";
    bulk_vec[lf_base..lf_base + BULK_LF_NEEDLE_LEN].copy_from_slice(&bulk_needle);
    for b in &mut bulk_vec[lf_base + BULK_LF_NEEDLE_LEN..lf_base + BULK_LF_TOTAL_LEN] {
        *b = 0x55;
    }
    let bulk_match_offset = 60_000usize;
    bulk_vec[lf_base + BULK_LF_NEEDLE_LEN + bulk_match_offset
        ..lf_base + BULK_LF_NEEDLE_LEN + bulk_match_offset + BULK_LF_NEEDLE_LEN]
        .copy_from_slice(&bulk_needle);

    let bulk_expected_adler =
        reference_adler32(&bulk_vec[0..BULK_ADLER_LEN], ADLER32_INIT as u32);
    let bulk_expected_b3 = *blake3::hash(&bulk_vec[65_536..65_536 + BULK_BLAKE3_LEN]).as_bytes();
    let bulk_expected_lf = reference_literal_find(
        &bulk_needle,
        &bulk_vec[lf_base + BULK_LF_NEEDLE_LEN..lf_base + BULK_LF_TOTAL_LEN],
    )
    .expect("bulk needle planted");
    assert_eq!(bulk_expected_lf, bulk_match_offset);

    let bulk_arena: Arc<[u8]> = Arc::from(bulk_vec.into_boxed_slice());
    let bulk_cap = RingCapacity::new(256).expect("cap 256");
    let bulk_doorbell = BatchDoorbellPolicy::new(bulk_cap, 32).expect("batch 32");
    let (mut b_host, mut b_guest) = create_shared_spsc_ring_pair(
        bulk_cap,
        bulk_doorbell,
        RingSecurityPolicy::VerifyTagIfPresent,
        Arc::clone(&bulk_arena),
    )
    .expect("create bulk ring");

    let bulk_total_frames = BULK_FRAMES_PER_OP * 3;
    let bulk_descs = [
        DescriptorSlot::untagged(0, BULK_ADLER_LEN as u32, RingKernelOp::Adler32, ADLER32_INIT),
        DescriptorSlot::untagged(65_536, BULK_BLAKE3_LEN as u32, RingKernelOp::Blake3Hash, 0),
        DescriptorSlot::untagged(
            lf_base as u64,
            BULK_LF_TOTAL_LEN as u32,
            RingKernelOp::LiteralFind,
            BULK_LF_NEEDLE_LEN as u64,
        ),
    ];

    let bulk_start = Instant::now();
    let bulk_consumer = thread::spawn(move || {
        let mut done = 0usize;
        while done < bulk_total_frames {
            match b_guest.try_poll_and_dispatch_one() {
                Ok(_) => done += 1,
                Err(e) if e.kind == SharedRingErrorKind::RingEmpty => {
                    b_guest.flush_cq_doorbell();
                    b_guest.flush_sq_release();
                    thread::yield_now();
                }
                Err(e) if e.kind == SharedRingErrorKind::RingFull => {
                    b_guest.flush_cq_doorbell();
                    thread::yield_now();
                }
                Err(e) => panic!("bulk consumer error at {done}: {e}"),
            }
        }
        b_guest.flush_sq_release();
        b_guest.flush_cq_doorbell();
    });

    let mut b_sent = 0usize;
    let mut b_recvd = 0usize;
    let mut total_bytes_processed: u64 = 0;
    while b_recvd < bulk_total_frames {
        while b_sent < bulk_total_frames {
            let desc = bulk_descs[b_sent % 3];
            match b_host.try_submit(desc) {
                Ok(_) => b_sent += 1,
                Err(e) if e.kind == SharedRingErrorKind::RingFull => break,
                Err(e) => panic!("bulk host submit error: {e}"),
            }
        }
        if b_sent == bulk_total_frames {
            b_host.flush_sq_doorbell();
        }
        while b_recvd < bulk_total_frames {
            match b_host.try_recv_completion() {
                Ok(comp) => {
                    assert_eq!(comp.status, COMP_STATUS_OK);
                    total_bytes_processed += u64::from(comp.bytes_processed);
                    match b_recvd % 3 {
                        0 => assert_eq!(comp.result_u64, u64::from(bulk_expected_adler)),
                        1 => assert_eq!(comp.digest, bulk_expected_b3),
                        _ => {
                            assert_eq!(comp.result_u64, bulk_match_offset as u64);
                            assert_eq!(comp.flags, COMP_FLAG_OK | COMP_FLAG_MATCH_FOUND);
                        }
                    }
                    b_recvd += 1;
                }
                Err(e) if e.kind == SharedRingErrorKind::RingEmpty => {
                    b_host.flush_sq_doorbell();
                    b_host.flush_cq_release();
                    thread::yield_now();
                    break;
                }
                Err(e) => panic!("bulk host recv error: {e}"),
            }
        }
    }
    b_host.flush_cq_release();
    bulk_consumer.join().expect("bulk consumer panicked");
    let bulk_elapsed = bulk_start.elapsed();
    let bulk_gbps = (total_bytes_processed as f64) / (bulk_elapsed.as_secs_f64() * 1e9);

    println!(
        "SHARED_RING_BENCH: msgs={TOTAL_MSGS} ns_per_msg={ns_per_msg:.2} msgs_per_sec={msgs_per_sec:.0} \
         sq_doorbell_kicks={} cq_doorbell_kicks={} sq_vm_exits_saved_ratio={:.4} cq_vm_exits_saved_ratio={:.4} \
         bulk_bytes={total_bytes_processed} bulk_gbps={bulk_gbps:.3}",
        sq_stats.doorbell_kicks,
        cq_stats.doorbell_kicks,
        sq_saved,
        cq_saved,
    );
}

#[test]
fn multithreaded_spsc_authenticated_tag_enforced_20k_messages() {
    const AUTH_MSGS: usize = 20_000;
    let mut arena_vec = vec![0u8; 4096];
    fill_deterministic_bytes(&mut arena_vec, 0xA078_7A61);
    let arena: Arc<[u8]> = Arc::from(arena_vec.into_boxed_slice());

    let cap = RingCapacity::new(256).expect("cap 256");
    let policy = BatchDoorbellPolicy::new(cap, 32).expect("batch 32");
    let (mut host, mut guest) = create_shared_spsc_ring_pair(
        cap,
        policy,
        RingSecurityPolicy::RequireAuthenticatedTag,
        Arc::clone(&arena),
    )
    .expect("create authenticated ring pair");

    let expected_adler = reference_adler32(&arena[0..256], ADLER32_INIT as u32);
    let desc = DescriptorSlot::authenticated(
        0,
        256,
        RingKernelOp::Adler32,
        ADLER32_INIT,
        &arena[0..256],
    )
    .expect("authenticated descriptor");

    let consumer = thread::spawn(move || {
        let mut count = 0usize;
        while count < AUTH_MSGS {
            match guest.try_poll_and_dispatch_one() {
                Ok(_) => count += 1,
                Err(e) if e.kind == SharedRingErrorKind::RingEmpty => {
                    guest.flush_cq_doorbell();
                    guest.flush_sq_release();
                    thread::yield_now();
                }
                Err(e) if e.kind == SharedRingErrorKind::RingFull => {
                    guest.flush_cq_doorbell();
                    thread::yield_now();
                }
                Err(e) => panic!("authenticated dispatch error: {e}"),
            }
        }
        guest.flush_sq_release();
        guest.flush_cq_doorbell();
    });

    let mut sent = 0usize;
    let mut recvd = 0usize;
    while recvd < AUTH_MSGS {
        while sent < AUTH_MSGS {
            match host.try_submit(desc) {
                Ok(_) => sent += 1,
                Err(e) if e.kind == SharedRingErrorKind::RingFull => break,
                Err(e) => panic!("auth submit error: {e}"),
            }
        }
        if sent == AUTH_MSGS {
            host.flush_sq_doorbell();
        }
        while recvd < AUTH_MSGS {
            match host.try_recv_completion() {
                Ok(c) => {
                    assert_eq!(c.seq, recvd as u32);
                    assert_eq!(c.result_u64, u64::from(expected_adler));
                    recvd += 1;
                }
                Err(e) if e.kind == SharedRingErrorKind::RingEmpty => {
                    host.flush_sq_doorbell();
                    host.flush_cq_release();
                    thread::yield_now();
                    break;
                }
                Err(e) => panic!("auth recv error: {e}"),
            }
        }
    }
    host.flush_cq_release();
    consumer.join().expect("auth consumer panicked");
    assert!(host.sq_doorbell_stats().vm_exits_saved_ratio() >= 0.95);
}

#[test]
fn u32_max_wraparound_and_ring_full_backpressure_never_overwrites_unread_slots() {
    let mut arena_vec = vec![0u8; 4096];
    fill_deterministic_bytes(&mut arena_vec, 0xFFFF_0001);
    let arena: Arc<[u8]> = Arc::from(arena_vec.into_boxed_slice());

    let cap = RingCapacity::new(16).expect("cap 16");
    let doorbell = BatchDoorbellPolicy::new(cap, 4).expect("batch 4");
    let initial_cursor = u32::MAX - 5;
    let (mut host, mut guest) = create_shared_spsc_ring_pair_with_cursor(
        cap,
        doorbell,
        RingSecurityPolicy::RequireAuthenticatedTag,
        Arc::clone(&arena),
        initial_cursor,
    )
    .expect("create wrapped ring");

    // Fill all 16 slots across the exact u32::MAX -> 0 boundary.
    let mut expected_seqs = Vec::with_capacity(16);
    let mut expected_checksums = Vec::with_capacity(16);
    for i in 0..16usize {
        let off = (i * 64) as u64;
        let slice = &arena[off as usize..off as usize + 64];
        let desc =
            DescriptorSlot::authenticated(off, 64, RingKernelOp::Adler32, ADLER32_INIT, slice)
                .expect("auth desc");
        let seq = host.try_submit(desc).expect("slot fits");
        assert_eq!(seq, initial_cursor.wrapping_add(i as u32));
        expected_seqs.push(seq);
        expected_checksums.push(reference_adler32(slice, ADLER32_INIT as u32));
    }
    host.flush_sq_doorbell();

    // Verify 17th submission triggers RingFull backpressure and NEVER overwrites slot 0.
    let overflow_desc =
        DescriptorSlot::authenticated(0, 16, RingKernelOp::Echo, 0, &arena[0..16])
            .expect("overflow desc");
    let full_err = host
        .try_submit(overflow_desc)
        .expect_err("ring must refuse overwrite on full");
    assert_eq!(full_err.kind, SharedRingErrorKind::RingFull);

    // Audit exact linear ownership conservation across u32::MAX -> 0 wrap (16 Consumer, 0 Producer).
    let (hdr_full, owners_full) = host.snapshot_sq_for_audit().expect("snapshot full");
    assert!(hdr_full.prod_idx < hdr_full.cons_idx);
    audit_linear_ring_ownership(&hdr_full, &owners_full).expect("full wrap audit ok");

    // Drain all 16 slots and verify EVERY unread descriptor survived intact in exact FIFO order.
    for i in 0..16usize {
        let comp = guest.try_poll_and_dispatch_one().expect("dispatch unread");
        assert_eq!(comp.seq, expected_seqs[i]);
        assert_eq!(comp.result_u64, u64::from(expected_checksums[i]));
    }
    guest.flush_sq_release();
    guest.flush_cq_doorbell();
    assert_eq!(
        guest.try_poll_and_dispatch_one().unwrap_err().kind,
        SharedRingErrorKind::RingEmpty
    );

    let (hdr_empty, owners_empty) = host.snapshot_sq_for_audit().expect("snapshot empty");
    assert_eq!(hdr_empty.prod_idx, initial_cursor.wrapping_add(16));
    assert_eq!(hdr_empty.cons_idx, initial_cursor.wrapping_add(16));
    audit_linear_ring_ownership(&hdr_empty, &owners_empty).expect("empty wrap audit ok");

    for i in 0..16usize {
        let comp = host.try_recv_completion().expect("recv completion");
        assert_eq!(comp.seq, expected_seqs[i]);
        assert_eq!(comp.result_u64, u64::from(expected_checksums[i]));
    }
    host.flush_cq_release();
}

#[test]
fn fail_closed_negative_controls_bounds_tamper_corrupted_indices_and_unknown_opcode() {
    let mut arena = vec![0u8; 512];
    fill_deterministic_bytes(&mut arena, 0xBAD0_CA5E);

    // 1. Pre-wrap arithmetic overflow: offset + len overflows u64
    let overflow_slot = DescriptorSlot {
        offset: u64::MAX - 15,
        len: 32,
        flags: 0,
        opcode: RingKernelOp::Adler32.to_u16(),
        aux_param: ADLER32_INIT,
        tag_blake3_prefix: [0u8; 8],
        seq: 1,
    };
    assert_eq!(
        validate_descriptor_for_arena(
            overflow_slot,
            &arena,
            RingSecurityPolicy::VerifyTagIfPresent
        )
        .unwrap_err()
        .kind,
        SharedRingErrorKind::DescriptorOffsetOverflow
    );

    // 2. Descriptor past arena end
    let oob_slot = DescriptorSlot {
        offset: 500,
        len: 13,
        flags: 0,
        opcode: RingKernelOp::Blake3Hash.to_u16(),
        aux_param: 0,
        tag_blake3_prefix: [0u8; 8],
        seq: 2,
    };
    assert_eq!(
        validate_descriptor_for_arena(oob_slot, &arena, RingSecurityPolicy::VerifyTagIfPresent)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::DescriptorOutOfBounds
    );

    // 3. Unknown opcode rejected fail-closed
    for bad_op in [0u16, 5u16, 0xFFFFu16] {
        let bad_op_slot = DescriptorSlot {
            offset: 0,
            len: 32,
            flags: 0,
            opcode: bad_op,
            aux_param: 0,
            tag_blake3_prefix: [0u8; 8],
            seq: 3,
        };
        assert_eq!(
            validate_descriptor_for_arena(
                bad_op_slot,
                &arena,
                RingSecurityPolicy::VerifyTagIfPresent
            )
            .unwrap_err()
            .kind,
            SharedRingErrorKind::UnknownOpcode
        );
    }

    // 4. Unknown flags bit rejected fail-closed
    let bad_flags_slot = DescriptorSlot {
        offset: 0,
        len: 32,
        flags: 0x0080,
        opcode: RingKernelOp::Echo.to_u16(),
        aux_param: 0,
        tag_blake3_prefix: [0u8; 8],
        seq: 4,
    };
    assert_eq!(
        validate_descriptor_for_arena(
            bad_flags_slot,
            &arena,
            RingSecurityPolicy::VerifyTagIfPresent
        )
        .unwrap_err()
        .kind,
        SharedRingErrorKind::UnknownFlags
    );

    // 5. Missing tag under RequireAuthenticatedTag rejected fail-closed
    let untagged = DescriptorSlot::untagged(0, 32, RingKernelOp::Echo, 0);
    assert_eq!(
        validate_descriptor_for_arena(
            untagged,
            &arena,
            RingSecurityPolicy::RequireAuthenticatedTag
        )
        .unwrap_err()
        .kind,
        SharedRingErrorKind::MissingAuthenticationTag
    );

    // 6. 1-bit tag tamper AND 1-bit payload tamper rejected fail-closed
    let valid_auth =
        DescriptorSlot::authenticated(64, 128, RingKernelOp::Blake3Hash, 0, &arena[64..192])
            .expect("valid auth");
    let validated_ok = validate_descriptor_for_arena(
        valid_auth,
        &arena,
        RingSecurityPolicy::RequireAuthenticatedTag,
    )
    .expect("untampered passes");
    let comp_ok = dispatch_validated_descriptor(&validated_ok, &arena).expect("dispatch ok");
    assert_eq!(comp_ok.digest, *blake3::hash(&arena[64..192]).as_bytes());

    let mut tag_tampered = valid_auth;
    tag_tampered.tag_blake3_prefix[7] ^= 0x01;
    assert_eq!(
        validate_descriptor_for_arena(
            tag_tampered,
            &arena,
            RingSecurityPolicy::RequireAuthenticatedTag
        )
        .unwrap_err()
        .kind,
        SharedRingErrorKind::PayloadTagMismatch
    );

    // 1-bit payload flip inside arena
    let mut tampered_arena = arena.clone();
    tampered_arena[64 + 63] ^= 0x01;
    assert_eq!(
        validate_descriptor_for_arena(
            valid_auth,
            &tampered_arena,
            RingSecurityPolicy::RequireAuthenticatedTag
        )
        .unwrap_err()
        .kind,
        SharedRingErrorKind::PayloadTagMismatch
    );

    // 1-bit header metadata flip (aux_param)
    let mut aux_tampered = valid_auth;
    aux_tampered.aux_param ^= 1;
    assert_eq!(
        validate_descriptor_for_arena(
            aux_tampered,
            &arena,
            RingSecurityPolicy::RequireAuthenticatedTag
        )
        .unwrap_err()
        .kind,
        SharedRingErrorKind::PayloadTagMismatch
    );

    // 7. Echo copy-out helper + small output buffer fail-closed
    let echo_auth = DescriptorSlot::authenticated(0, 32, RingKernelOp::Echo, 0, &arena[0..32])
        .expect("echo auth");
    let val_echo = validate_descriptor_for_arena(
        echo_auth,
        &arena,
        RingSecurityPolicy::RequireAuthenticatedTag,
    )
    .expect("validate echo");
    let mut too_small = [0u8; 16];
    assert_eq!(
        dispatch_echo_into(&val_echo, &arena, &mut too_small)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::OutputBufferTooSmall
    );
    let mut exact_out = [0u8; 32];
    let echo_comp = dispatch_echo_into(&val_echo, &arena, &mut exact_out).expect("echo copy ok");
    assert_eq!(&exact_out[..], &arena[0..32]);
    assert_eq!(echo_comp.bytes_processed, 32);

    // 8. Corrupted head/tail ring wrap indices and corrupted ownership map
    let corrupted_distance = RawRingCursorHeader {
        cap: 32,
        mask: 31,
        prod_idx: 100,
        cons_idx: 67, // distance 33 > cap 32
    };
    assert_eq!(
        validate_raw_ring_header(&corrupted_distance)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::CorruptedRingIndices
    );

    let corrupted_wrap = RawRingCursorHeader {
        cap: 32,
        mask: 31,
        prod_idx: 0,
        cons_idx: 1, // wrapping distance = u32::MAX > cap 32
    };
    assert_eq!(
        validate_raw_ring_header(&corrupted_wrap).unwrap_err().kind,
        SharedRingErrorKind::CorruptedRingIndices
    );

    let corrupted_mask = RawRingCursorHeader {
        cap: 32,
        mask: 15,
        prod_idx: 4,
        cons_idx: 2,
    };
    assert_eq!(
        validate_raw_ring_header(&corrupted_mask).unwrap_err().kind,
        SharedRingErrorKind::CorruptedRingIndices
    );

    let valid_hdr = RawRingCursorHeader {
        cap: 16,
        mask: 15,
        prod_idx: 4,
        cons_idx: 1,
    };
    let mut bad_owners = [SlotOwner::Producer; 16];
    bad_owners[1] = SlotOwner::Consumer;
    bad_owners[2] = SlotOwner::Consumer;
    // Missing slot 3 Consumer -> OwnershipCorrupted
    assert_eq!(
        audit_linear_ring_ownership(&valid_hdr, &bad_owners)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::OwnershipCorrupted
    );

    // 9. Tag tamper through live ring pair leaves SQ linear ownership conserved!
    let ring_arena: Arc<[u8]> = Arc::from(arena.into_boxed_slice());
    let cap = RingCapacity::new(16).expect("cap 16");
    let policy = BatchDoorbellPolicy::new(cap, 1).expect("batch 1");
    let (mut host, mut guest) = create_shared_spsc_ring_pair(
        cap,
        policy,
        RingSecurityPolicy::RequireAuthenticatedTag,
        Arc::clone(&ring_arena),
    )
    .expect("ring pair");
    let mut bad_desc = DescriptorSlot {
        offset: 0,
        len: 32,
        flags: DESC_FLAG_AUTHENTICATED_TAG,
        opcode: RingKernelOp::Adler32.to_u16(),
        aux_param: ADLER32_INIT,
        tag_blake3_prefix: compute_descriptor_tag_prefix(
            0,
            32,
            DESC_FLAG_AUTHENTICATED_TAG,
            RingKernelOp::Adler32.to_u16(),
            ADLER32_INIT,
            &ring_arena[0..32],
        ),
        seq: 0,
    };
    bad_desc.tag_blake3_prefix[0] ^= 0x80;
    host.try_submit(bad_desc).expect("submit tampered desc");
    assert_eq!(
        guest.try_poll_and_dispatch_one().unwrap_err().kind,
        SharedRingErrorKind::PayloadTagMismatch
    );
    let (hdr_after, owners_after) = host.snapshot_sq_for_audit().expect("audit after reject");
    audit_linear_ring_ownership(&hdr_after, &owners_after)
        .expect("linear ownership preserved even after fail-closed rejection");
}

#[test]
fn vsock_codec_fail_closed_oversized_tampered_and_malformed_controls() {
    // Handshake strict parsing
    assert_eq!(
        encode_vsock_connect_line(0).unwrap_err().kind,
        SharedRingErrorKind::VsockHandshakeMalformed
    );
    assert_eq!(
        encode_vsock_ok_line(0).unwrap_err().kind,
        SharedRingErrorKind::VsockHandshakeMalformed
    );
    assert_eq!(
        parse_vsock_connect_line(b"CONNECT 5000").unwrap_err().kind,
        SharedRingErrorKind::VsockHandshakeMalformed
    );
    assert_eq!(
        parse_vsock_ok_line(b"ERR 1\n").unwrap_err().kind,
        SharedRingErrorKind::VsockHandshakeMalformed
    );
    let overlong = vec![b'A'; 65];
    assert_eq!(
        parse_vsock_connect_line(&overlong).unwrap_err().kind,
        SharedRingErrorKind::VsockHandshakeTooLong
    );

    // Oversized payload rejected on encode
    let big = vec![0xABu8; 4097];
    assert_eq!(
        encode_vsock_frame(RingKernelOp::Echo, VSOCK_FLAG_REQUEST, 1, 0, &big, 4096)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::VsockFrameOversized
    );

    // Oversized header rejected BEFORE payload read/allocation
    let mut forged_header = [0u8; VSOCK_FRAME_HEADER_BYTES];
    let valid_wire = encode_vsock_frame(
        RingKernelOp::Echo,
        VSOCK_FLAG_REQUEST,
        9,
        0,
        b"hi",
        4096,
    )
    .expect("valid wire");
    forged_header.copy_from_slice(&valid_wire[..VSOCK_FRAME_HEADER_BYTES]);
    forged_header[24..28].copy_from_slice(&(VSOCK_MAX_FRAME_PAYLOAD_BYTES + 1).to_le_bytes());
    assert_eq!(
        parse_vsock_frame_header(&forged_header, VSOCK_MAX_FRAME_PAYLOAD_BYTES)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::VsockFrameOversized
    );

    // Unknown opcode in header
    let mut bad_op_hdr = [0u8; VSOCK_FRAME_HEADER_BYTES];
    bad_op_hdr.copy_from_slice(&valid_wire[..VSOCK_FRAME_HEADER_BYTES]);
    bad_op_hdr[6..8].copy_from_slice(&99u16.to_le_bytes());
    assert_eq!(
        parse_vsock_frame_header(&bad_op_hdr, 4096)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::UnknownOpcode
    );

    // Non-zero reserved field in header
    let mut bad_res_hdr = [0u8; VSOCK_FRAME_HEADER_BYTES];
    bad_res_hdr.copy_from_slice(&valid_wire[..VSOCK_FRAME_HEADER_BYTES]);
    bad_res_hdr[10..12].copy_from_slice(&1u16.to_le_bytes());
    assert_eq!(
        parse_vsock_frame_header(&bad_res_hdr, 4096)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::VsockFrameNonZeroReserved
    );

    // Bad magic & bad version
    let mut bad_magic = valid_wire.clone();
    bad_magic[0] ^= 0xFF;
    assert_eq!(
        decode_and_verify_vsock_frame(&bad_magic, 4096)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::VsockFrameBadMagic
    );
    let mut bad_ver = valid_wire.clone();
    bad_ver[4] = 2;
    assert_eq!(
        decode_and_verify_vsock_frame(&bad_ver, 4096)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::VsockFrameBadVersion
    );

    // 1-bit payload tamper & 1-bit header seq tamper rejected fail-closed
    let mut payload_flip = valid_wire.clone();
    let last_idx = payload_flip.len() - 1;
    payload_flip[last_idx] ^= 0x01;
    assert_eq!(
        decode_and_verify_vsock_frame(&payload_flip, 4096)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::VsockFrameAuthMismatch
    );
    let mut seq_flip = valid_wire.clone();
    seq_flip[12] ^= 0x01;
    assert_eq!(
        decode_and_verify_vsock_frame(&seq_flip, 4096)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::VsockFrameAuthMismatch
    );

    // Trailing bytes rejected (whole-input exhaustion)
    let mut trailing = valid_wire;
    trailing.push(0x00);
    assert_eq!(
        decode_and_verify_vsock_frame(&trailing, 4096)
            .unwrap_err()
            .kind,
        SharedRingErrorKind::VsockFrameTruncated
    );
}

#[cfg(feature = "std")]
#[test]
fn live_unix_domain_socket_virtio_vsock_connect_ok_and_framed_rpc_e2e() {
    use std::os::unix::net::UnixListener;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use noble_embed::shared_ring_io::vsock_uds::{serve_vsock_uds_session, VsockUdsClient};
    use noble_embed::shared_ring_io::{
        LITERAL_FIND_NOT_FOUND, VSOCK_FLAG_MATCH_FOUND, VSOCK_FLAG_RESPONSE,
    };

    struct TempSockGuard(PathBuf);
    impl Drop for TempSockGuard {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }

    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let unique = COUNTER.fetch_add(1, Ordering::Relaxed);
    let sock_path = std::env::temp_dir().join(format!(
        "noble-vsock-e2e-{}-{unique}.sock",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&sock_path);
    let guard = TempSockGuard(sock_path.clone());

    let listener = UnixListener::bind(&sock_path).expect("bind local UDS vsock socket");
    const GUEST_PORT: u32 = 5005;
    const HOST_PORT: u32 = 1_073_741_824;
    const MAX_PAYLOAD: u32 = 8192;

    // 1. Live CONNECT/OK + 5 framed RPCs across all 4 RingKernelOps (including LiteralFind miss).
    let server = thread::spawn(move || {
        serve_vsock_uds_session(&listener, GUEST_PORT, HOST_PORT, MAX_PAYLOAD, 5)
            .expect("vsock server session ok")
    });

    let mut client =
        VsockUdsClient::connect(&guard.0, GUEST_PORT, MAX_PAYLOAD).expect("vsock client connect");
    assert_eq!(client.host_port(), HOST_PORT);

    // RPC 1: Adler32("Wikipedia")
    let r1 = client
        .call_kernel_op(RingKernelOp::Adler32, 10, ADLER32_INIT, b"Wikipedia")
        .expect("vsock Adler32");
    assert_eq!(r1.seq(), 10);
    assert_eq!(r1.flags(), VSOCK_FLAG_RESPONSE);
    assert_eq!(r1.aux_param(), 0x11E6_0398);

    // RPC 2: Blake3Hash
    let b3_input = b"cloud-hypervisor virtio-vsock verified frame";
    let r2 = client
        .call_kernel_op(RingKernelOp::Blake3Hash, 11, 0, b3_input)
        .expect("vsock Blake3");
    assert_eq!(r2.seq(), 11);
    assert_eq!(r2.payload(), blake3::hash(b3_input).as_bytes());

    // RPC 3: LiteralFind HIT
    let mut lf_hit_payload = Vec::new();
    lf_hit_payload.extend_from_slice(b"VSOCK");
    lf_hit_payload.extend_from_slice(b"---hello-VSOCK-world---");
    let r3 = client
        .call_kernel_op(RingKernelOp::LiteralFind, 12, 5, &lf_hit_payload)
        .expect("vsock LiteralFind hit");
    assert_eq!(r3.seq(), 12);
    assert_eq!(r3.flags(), VSOCK_FLAG_RESPONSE | VSOCK_FLAG_MATCH_FOUND);
    assert_eq!(r3.aux_param(), 9);

    // RPC 4: LiteralFind MISS
    let mut lf_miss_payload = Vec::new();
    lf_miss_payload.extend_from_slice(b"ZZZZZ");
    lf_miss_payload.extend_from_slice(b"---hello-VSOCK-world---");
    let r4 = client
        .call_kernel_op(RingKernelOp::LiteralFind, 13, 5, &lf_miss_payload)
        .expect("vsock LiteralFind miss");
    assert_eq!(r4.seq(), 13);
    assert_eq!(r4.flags(), VSOCK_FLAG_RESPONSE);
    assert_eq!(r4.aux_param(), LITERAL_FIND_NOT_FOUND);

    // RPC 5: Echo
    let echo_msg = b"zero-vm-exit streaming fallback echo";
    let r5 = client
        .call_kernel_op(RingKernelOp::Echo, 14, 0, echo_msg)
        .expect("vsock Echo");
    assert_eq!(r5.seq(), 14);
    assert_eq!(r5.aux_param(), echo_msg.len() as u64);
    assert_eq!(r5.payload(), echo_msg);

    let completions = server.join().expect("server thread joined");
    assert_eq!(completions.len(), 5);

    // 2. Live UDS negative control: oversized frame rejected fail-closed before reading payload.
    let sock_path2 = std::env::temp_dir().join(format!(
        "noble-vsock-oversize-{}-{unique}.sock",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&sock_path2);
    let guard2 = TempSockGuard(sock_path2.clone());
    let listener2 = UnixListener::bind(&sock_path2).expect("bind oversize UDS");
    let server2 = thread::spawn(move || {
        serve_vsock_uds_session(&listener2, GUEST_PORT, HOST_PORT, 128, 1)
    });

    let mut client2 =
        VsockUdsClient::connect(&guard2.0, GUEST_PORT, 4096).expect("connect oversize client");
    let oversize_frame = encode_vsock_frame(
        RingKernelOp::Echo,
        VSOCK_FLAG_REQUEST,
        99,
        0,
        &[0x42u8; 256],
        4096,
    )
    .expect("encode 256B frame");
    client2
        .write_raw_bytes(&oversize_frame)
        .expect("send oversize frame");
    let server2_err = server2
        .join()
        .expect("server2 joined")
        .expect_err("server2 must reject > 128B frame");
    assert_eq!(server2_err.kind, SharedRingErrorKind::VsockFrameOversized);

    // 3. Live UDS negative control: 1-bit tampered frame rejected fail-closed over real socket.
    let sock_path3 = std::env::temp_dir().join(format!(
        "noble-vsock-tamper-{}-{unique}.sock",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&sock_path3);
    let guard3 = TempSockGuard(sock_path3.clone());
    let listener3 = UnixListener::bind(&sock_path3).expect("bind tamper UDS");
    let server3 = thread::spawn(move || {
        serve_vsock_uds_session(&listener3, GUEST_PORT, HOST_PORT, 4096, 1)
    });

    let mut client3 =
        VsockUdsClient::connect(&guard3.0, GUEST_PORT, 4096).expect("connect tamper client");
    let mut tampered_frame = encode_vsock_frame(
        RingKernelOp::Echo,
        VSOCK_FLAG_REQUEST,
        100,
        0,
        b"authentic payload",
        4096,
    )
    .expect("encode frame");
    let idx = tampered_frame.len() - 1;
    tampered_frame[idx] ^= 0x01;
    client3
        .write_raw_bytes(&tampered_frame)
        .expect("send tampered frame");
    let server3_err = server3
        .join()
        .expect("server3 joined")
        .expect_err("server3 must reject 1-bit tampered frame");
    assert_eq!(server3_err.kind, SharedRingErrorKind::VsockFrameAuthMismatch);

    // 4. Live UDS negative control: wrong guest port rejected fail-closed.
    let sock_path4 = std::env::temp_dir().join(format!(
        "noble-vsock-badport-{}-{unique}.sock",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&sock_path4);
    let guard4 = TempSockGuard(sock_path4.clone());
    let listener4 = UnixListener::bind(&sock_path4).expect("bind badport UDS");
    let server4 = thread::spawn(move || {
        serve_vsock_uds_session(&listener4, GUEST_PORT, HOST_PORT, 4096, 1)
    });
    let client4_err = VsockUdsClient::connect(&guard4.0, GUEST_PORT + 1, 4096)
        .expect_err("wrong guest port must fail handshake");
    assert_eq!(client4_err.kind, SharedRingErrorKind::VsockIoError);
    let server4_err = server4
        .join()
        .expect("server4 joined")
        .expect_err("server4 must reject wrong guest port");
    assert_eq!(server4_err.kind, SharedRingErrorKind::VsockPortMismatch);
}
