#![forbid(unsafe_code)]
//! Regression tests for S3 kernel security hardening across:
//! 1. `kernels/os/os_blake3_auth.nssa` (CRITICAL MAC bypass fix + u32 seq wraparound guard)
//! 2. `kernels/gatekeeper/mcp_egress_filter.nssa` (shell metacharacters `\n`, `&`, `>`, `<`, `(`, `)`, `'`)
//! 3. `kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa` (raw + `\n`/`\u00XX` shell metacharacters)
//! 4. `kernels/os/os_cap_arena.nssa` (`rights == 0` rejection, `active_count == 0` underflow guard, `next_epoch == u64::MAX` wrap guard)
//! 5. `kernels/os/os_merkle_cafs.nssa` (`slive <= 1` strict check + `refcount > 0` underflow guard on `FREE_SNAPSHOT`)
//!
//! Every kernel is parsed, compiled to BOTH `x86_64` (`compile_store_world_ssa_regalloc`) and
//! `aarch64` (`lower_nssa_to_aarch64`, verifying LAP roundtrip + AAPCS64 audit), and executed
//! through BOTH `eval_store_world_ssa` and `eval_a64_insts` for dual-ISA semantic parity!

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_lower::aarch64_lower::{eval_a64_insts, lower_nssa_to_aarch64, A64EvalState};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, parse_store_world_ssa, StoreWorldSsaProgram,
};

const A64_SP: u64 = 0x0000_0000_0008_0000;
const A64_RET: u64 = 0xDEAD_BEEF_CAFE_0000;
const BUF0_ADDR: u64 = 0x0000_0000_0010_0000;
const BUF1_ADDR: u64 = 0x0000_0000_0020_0000;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical repo root")
}

struct DualIsaKernel {
    prog: StoreWorldSsaProgram,
    a64_insts: Vec<noble_lower::aarch64_typed::A64Inst>,
}

fn load_dual_isa_kernel(rel_path: &str) -> DualIsaKernel {
    let src = fs::read_to_string(repo_root().join(rel_path))
        .unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog =
        parse_store_world_ssa(&src, &reg).unwrap_or_else(|e| panic!("parse {rel_path}: {e}"));
    let x86 = compile_store_world_ssa_regalloc(&src, None)
        .unwrap_or_else(|e| panic!("x86_64 regalloc {rel_path}: {e:?}"));
    assert!(!x86.text_bytes.is_empty(), "{rel_path}: empty x86_64 text");
    let a64 =
        lower_nssa_to_aarch64(&prog).unwrap_or_else(|e| panic!("aarch64 lower {rel_path}: {e:?}"));
    assert!(
        a64.lap_roundtrip_verified,
        "{rel_path}: LAP roundtrip failed"
    );
    assert!(
        a64.aapcs64_callee_saved_audit_passed,
        "{rel_path}: AAPCS64 callee-saved audit failed"
    );
    DualIsaKernel {
        prog,
        a64_insts: a64.insts,
    }
}

fn write_buf(mem: &mut BTreeMap<u64, u8>, base: u64, bytes: &[u8]) {
    for (i, &b) in bytes.iter().enumerate() {
        mem.insert(base + i as u64, b);
    }
}

fn read_buf(mem: &BTreeMap<u64, u8>, base: u64, len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| *mem.get(&(base + i as u64)).unwrap_or(&0))
        .collect()
}

fn read_u64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().expect("8 bytes"))
}

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

/// Runs a kernel step through BOTH `eval_store_world_ssa` and `eval_a64_insts`, asserting
/// bit-for-bit return value and buffer parity.
fn run_dual_isa(
    k: &DualIsaKernel,
    buf0: &mut [u8],
    buf1: &mut [u8],
    arg2: u64,
    arg3: u64,
    fuel: u64,
) -> i64 {
    let mut sw_mem = BTreeMap::new();
    write_buf(&mut sw_mem, BUF0_ADDR, buf0);
    write_buf(&mut sw_mem, BUF1_ADDR, buf1);
    let sw_rc = eval_store_world_ssa(&k.prog, [BUF0_ADDR, BUF1_ADDR, arg2, arg3], &mut sw_mem)
        .expect("eval_store_world_ssa") as i64;
    let sw_b0 = read_buf(&sw_mem, BUF0_ADDR, buf0.len());
    let sw_b1 = read_buf(&sw_mem, BUF1_ADDR, buf1.len());

    let mut st = A64EvalState::aapcs64_entry(&[BUF0_ADDR, BUF1_ADDR, arg2, arg3], A64_SP, A64_RET);
    st.write_bytes(BUF0_ADDR, buf0);
    st.write_bytes(BUF1_ADDR, buf1);
    let post = eval_a64_insts(&k.a64_insts, st, fuel).expect("eval_a64_insts");
    assert!(post.halted, "aarch64 did not halt");
    assert_eq!(post.sp, A64_SP, "aarch64 SP unbalanced");
    let a64_rc = post.regs[0] as i64;
    let a64_b0 = read_buf(&post.mem, BUF0_ADDR, buf0.len());
    let a64_b1 = read_buf(&post.mem, BUF1_ADDR, buf1.len());

    assert_eq!(a64_rc, sw_rc, "AArch64 vs SSA return mismatch");
    assert_eq!(a64_b0, sw_b0, "AArch64 vs SSA buf0 mismatch");
    assert_eq!(a64_b1, sw_b1, "AArch64 vs SSA buf1 mismatch");

    buf0.copy_from_slice(&sw_b0);
    buf1.copy_from_slice(&sw_b1);
    sw_rc
}

#[test]
fn os_blake3_auth_rejects_packet_mac_tamper_and_seq_u32_wraparound() {
    let k = load_dual_isa_kernel("kernels/os/os_blake3_auth.nssa");

    let mut ctx = vec![0u8; 2048];
    // 256-bit key in ctx[0..32)
    for (i, b) in ctx[0..32].iter_mut().enumerate() {
        *b = (0xA1u8).wrapping_add(i as u8 * 7);
    }

    let make_pkt = |seq: u32, cap_mask: u16, hop: u16, payload: &[u8]| -> Vec<u8> {
        let mut pkt = vec![0u8; 1024];
        put_u32(&mut pkt, 0, 0x4853_4D4E); // "NMSH"
        pkt[4] = 1; // version
        pkt[5] = 7; // opcode
        put_u16(&mut pkt, 6, cap_mask);
        put_u16(&mut pkt, 8, hop);
        put_u16(&mut pkt, 10, 0);
        put_u32(&mut pkt, 12, seq);
        put_u32(&mut pkt, 16, payload.len() as u32);
        put_u32(&mut pkt, 20, 0x1234_5678);
        pkt[24..24 + payload.len()].copy_from_slice(payload);
        pkt
    };

    // 1. Op 1 (SIGN_NMSH_CAP) -> writes 32 B MAC to pkt[24+payload_len..56+payload_len)
    let payload = b"hello-mesh-cap";
    let mut pkt = make_pkt(10, 0x1F, 0, payload);
    assert_eq!(
        run_dual_isa(&k, &mut ctx, &mut pkt, 1, payload.len() as u64, 500_000),
        32
    );
    let mac_off = 24 + payload.len();
    let valid_mac: [u8; 32] = pkt[mac_off..mac_off + 32].try_into().unwrap();
    // Pre-populate ctx[96..128) with the VALID computed MAC to prove the old bypass
    // (comparing against ctx[96..128) instead of pkt[mac_off..]) is completely eliminated!
    ctx[96..128].copy_from_slice(&valid_mac);

    // 2. Flip 1 bit in pkt's MAC tag while ctx[96..128) STILL holds the valid MAC!
    let mut forged_pkt = pkt.clone();
    forged_pkt[mac_off] ^= 0x01;
    assert_eq!(
        run_dual_isa(
            &k,
            &mut ctx,
            &mut forged_pkt,
            2,
            payload.len() as u64,
            500_000
        ),
        -33,
        "1-bit tamper in packet MAC MUST fail closed with -33 even if ctx[96..128) matches!"
    );
    assert_eq!(read_u64(&ctx, 48), 1, "total_rejected_mac incremented");
    assert_eq!(
        read_u64(&ctx, 32),
        0,
        "last_accepted_seq unchanged on bad MAC"
    );

    // 3. Valid packet passes Op 2 (VERIFY_NMSH_CAP) even when ctx[96..128) is zeroed!
    ctx[96..128].fill(0);
    assert_eq!(
        run_dual_isa(&k, &mut ctx, &mut pkt, 2, payload.len() as u64, 500_000),
        0
    );
    assert_eq!(read_u64(&ctx, 32), 10, "last_accepted_seq updated to 10");
    assert_eq!(read_u64(&ctx, 40), 1, "total_verified_packets updated");

    // 4. Op 4 (DELEGATE_SIGNED_CAP): forged parent MAC MUST fail closed with -33 even when
    //    ctx[96..128) holds valid parent MAC!
    let mut parent = make_pkt(20, 0x1F, 1, payload);
    assert_eq!(
        run_dual_isa(&k, &mut ctx, &mut parent, 1, payload.len() as u64, 500_000),
        32
    );
    ctx[96..128].copy_from_slice(&parent[mac_off..mac_off + 32]);
    let mut forged_parent = parent.clone();
    forged_parent[mac_off + 31] ^= 0x80;
    assert_eq!(
        run_dual_isa(&k, &mut ctx, &mut forged_parent, 4, 0x07, 500_000),
        -33,
        "DELEGATE_SIGNED_CAP MUST authenticate parent packet MAC from %pkt, not ctx[96..128)!"
    );

    // 5. Valid Op 4 delegation succeeds & produces a child packet verifiable by Op 2.
    ctx[96..128].fill(0);
    let mut child = parent.clone();
    assert_eq!(run_dual_isa(&k, &mut ctx, &mut child, 4, 0x07, 500_000), 0);
    assert_eq!(
        run_dual_isa(&k, &mut ctx, &mut child, 2, payload.len() as u64, 500_000),
        0
    );
    assert_eq!(read_u64(&ctx, 32), 21, "delegated child seq = 21 accepted");

    // 6. Op 4 u32::MAX wraparound guard: parent with seq == 0xFFFF_FFFF MUST fail closed (-34)!
    let mut max_seq_pkt = make_pkt(u32::MAX, 0x1F, 0, payload);
    assert_eq!(
        run_dual_isa(
            &k,
            &mut ctx,
            &mut max_seq_pkt,
            1,
            payload.len() as u64,
            500_000
        ),
        32
    );
    assert_eq!(
        run_dual_isa(&k, &mut ctx, &mut max_seq_pkt, 4, 0x03, 500_000),
        -34,
        "DELEGATE_SIGNED_CAP MUST reject seq == u32::MAX without wrapping to 0"
    );
}

#[test]
fn mcp_egress_filter_and_json_gatekeeper_reject_shell_metacharacters() {
    let k_raw = load_dual_isa_kernel("kernels/gatekeeper/mcp_egress_filter.nssa");
    let k_json = load_dual_isa_kernel("kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa");

    // 1. Setup policy for `mcp_egress_filter`
    let mut raw_pol = vec![0u8; 128];
    put_u64(&mut raw_pol, 0, 2); // min_len
    put_u64(&mut raw_pol, 8, 4096); // max_len
    put_u64(&mut raw_pol, 16, 1); // slot_count = 1
    put_u64(&mut raw_pol, 24, 11); // prefix_offset inside `{"method":"tools/call",...}`
    let slot0 = b"tools/call";
    raw_pol[32] = slot0.len() as u8;
    raw_pol[33..33 + slot0.len()].copy_from_slice(slot0);

    let clean_req = br#"{"method":"tools/call","params":{"arg":"hello_world_123"}}"#;
    let mut req_buf = vec![0u8; 4096];
    req_buf[..clean_req.len()].copy_from_slice(clean_req);
    assert_eq!(
        run_dual_isa(
            &k_raw,
            &mut req_buf,
            &mut raw_pol,
            clean_req.len() as u64,
            0,
            200_000
        ),
        0,
        "clean payload must be allowed by mcp_egress_filter"
    );

    // Every shell metacharacter from Auditor N4 (`\n`, `&`, `>`, `<`, `(`, `)`, `'`) MUST return -3!
    let forbidden_chars: [(&str, u8); 7] = [
        ("newline", b'\n'),
        ("ampersand", b'&'),
        ("gt", b'>'),
        ("lt", b'<'),
        ("lparen", b'('),
        ("rparen", b')'),
        ("squote", b'\''),
    ];
    for (label, ch) in forbidden_chars {
        let mut bad = clean_req.to_vec();
        // Replace 'w' in hello_world_123 with the forbidden shell metacharacter
        let pos = bad.iter().position(|&b| b == b'w').unwrap();
        bad[pos] = ch;
        req_buf.fill(0);
        req_buf[..bad.len()].copy_from_slice(&bad);
        assert_eq!(
            run_dual_isa(
                &k_raw,
                &mut req_buf,
                &mut raw_pol,
                bad.len() as u64,
                0,
                200_000
            ),
            -3,
            "mcp_egress_filter MUST reject shell metacharacter `{label}` ({ch:#x}) with -3"
        );
    }

    // 2. Setup policy for `mcp_json_egress_gatekeeper`
    let mut json_pol = vec![0u8; 512];
    put_u64(&mut json_pol, 0, 2); // min_len
    put_u64(&mut json_pol, 8, 4096); // max_len
    put_u64(&mut json_pol, 16, 8); // max_depth

    // Clean JSON payload with structural newline OUTSIDE string (allowed RFC 8259 whitespace)
    let clean_json =
        b"{\n  \"jsonrpc\":\"2.0\",\n  \"method\":\"tools/call\",\n  \"params\":{\"cmd\":\"safe_arg\"}\n}";
    req_buf.fill(0);
    req_buf[..clean_json.len()].copy_from_slice(clean_json);
    assert_eq!(
        run_dual_isa(
            &k_json,
            &mut req_buf,
            &mut json_pol,
            clean_json.len() as u64,
            2, // REQUIRE_JSONRPC_2_0
            500_000
        ),
        0,
        "clean multiline JSON payload must be allowed by mcp_json_egress_gatekeeper"
    );

    // Every shell metacharacter inside a JSON string (raw, `\n`, AND `\u00XX` escaped!) MUST fail closed -3!
    let bad_json_args: [(&str, &[u8]); 9] = [
        (
            "escaped_newline",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a\nb"}}"#,
        ),
        (
            "unicode_newline",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a\u000ab"}}"#,
        ),
        (
            "raw_amp",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a&b"}}"#,
        ),
        (
            "unicode_amp",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a\u0026b"}}"#,
        ),
        (
            "raw_gt",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a>b"}}"#,
        ),
        (
            "raw_lt",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a<b"}}"#,
        ),
        (
            "raw_lparen",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a(b"}}"#,
        ),
        (
            "raw_rparen",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a)b"}}"#,
        ),
        (
            "raw_squote",
            br#"{"jsonrpc":"2.0","method":"tools/call","params":{"arg":"a'b"}}"#,
        ),
    ];
    for (label, payload) in bad_json_args {
        req_buf.fill(0);
        req_buf[..payload.len()].copy_from_slice(payload);
        assert_eq!(
            run_dual_isa(
                &k_json,
                &mut req_buf,
                &mut json_pol,
                payload.len() as u64,
                2,
                500_000
            ),
            -3,
            "mcp_json_egress_gatekeeper MUST reject `{label}` inside string with -3"
        );
    }
}

#[test]
fn os_cap_arena_rejects_zero_rights_and_guards_epoch_and_active_count() {
    let k = load_dual_isa_kernel("kernels/os/os_cap_arena.nssa");

    let mut arena = vec![0u8; 2048];
    let mut io = vec![0u8; 64];
    put_u64(&mut arena, 0, 1); // next_epoch = 1

    // 1. MINT with rights == 0 MUST fail closed (-30)
    put_u64(&mut io, 0, 2); // scheme_id = 2
    put_u64(&mut io, 8, 0); // rights = 0 (FORBIDDEN)
    assert_eq!(
        run_dual_isa(&k, &mut arena, &mut io, 1, 0, 100_000),
        -30,
        "MINT with rights == 0 must return -30"
    );
    assert_eq!(read_u64(&arena, 8), 0, "active_count remains 0");

    // 2. MINT valid capability (rights = 0x03)
    put_u64(&mut io, 0, 2);
    put_u64(&mut io, 8, 0x03);
    assert_eq!(run_dual_isa(&k, &mut arena, &mut io, 1, 0, 100_000), 0);
    let slot = read_u64(&io, 32);
    let epoch = read_u64(&io, 40);
    assert_eq!(slot, 0);
    assert_eq!(epoch, 2);
    assert_eq!(read_u64(&arena, 8), 1);

    // 3. CHECK with required_rights == 0 MUST fail closed (-30)!
    put_u64(&mut io, 0, slot);
    put_u64(&mut io, 8, epoch);
    put_u64(&mut io, 16, 2);
    put_u64(&mut io, 24, 0); // required_rights = 0 (FORBIDDEN)
    assert_eq!(
        run_dual_isa(&k, &mut arena, &mut io, 2, 0, 100_000),
        -30,
        "CHECK with required_rights == 0 must return -30"
    );

    // 4. CHECK with valid non-zero required_rights succeeds (0)
    put_u64(&mut io, 24, 0x01);
    assert_eq!(run_dual_isa(&k, &mut arena, &mut io, 2, 0, 100_000), 0);

    // 5. REVOKE when active_count == 0 (corrupted counter) MUST fail closed (-30) without underflow!
    put_u64(&mut arena, 8, 0); // artificially zero active_count while slot 0 is in_use
    put_u64(&mut io, 0, slot);
    put_u64(&mut io, 8, epoch);
    assert_eq!(
        run_dual_isa(&k, &mut arena, &mut io, 4, 0, 100_000),
        -30,
        "REVOKE with active_count == 0 must fail closed without u64 underflow"
    );
    assert_eq!(
        read_u64(&arena, 8),
        0,
        "active_count MUST NOT wrap to u64::MAX"
    );
    // Restore active_count = 1 and confirm clean REVOKE works
    put_u64(&mut arena, 8, 1);
    assert_eq!(run_dual_isa(&k, &mut arena, &mut io, 4, 0, 100_000), 0);
    assert_eq!(read_u64(&arena, 8), 0);

    // 6. MINT when next_epoch == u64::MAX MUST fail closed (-1) without wraparound to 0!
    put_u64(&mut arena, 0, u64::MAX);
    put_u64(&mut io, 0, 2);
    put_u64(&mut io, 8, 0x01);
    assert_eq!(
        run_dual_isa(&k, &mut arena, &mut io, 1, 0, 100_000),
        -1,
        "MINT when next_epoch == u64::MAX must fail closed without wraparound"
    );
    assert_eq!(
        read_u64(&arena, 0),
        u64::MAX,
        "next_epoch MUST NOT wrap to 0"
    );
}

#[test]
fn os_merkle_cafs_guards_slive_and_refcount_underflow() {
    let k = load_dual_isa_kernel("kernels/os/os_merkle_cafs.nssa");

    let mut fs_buf = vec![0u8; 4096];
    let mut io = vec![0u8; 64];
    put_u64(&mut fs_buf, 0, 64); // total_frames
    put_u64(&mut fs_buf, 8, 64); // free_frames
                                 // Mark all 8 leaves unallocated (frame_id = 64)
    for i in 0..8usize {
        put_u64(&mut fs_buf, 576 + i * 16, 64);
    }

    // 1. Allocate leaf 0 (Op 1: ALLOC_LEAF_WRITE)
    put_u64(&mut io, 0, 0); // leaf_idx = 0
    put_u64(&mut io, 8, 0x1111_2222_3333_4444); // w0
    put_u64(&mut io, 16, 0x5555_6666_7777_8888); // w1
    assert_eq!(run_dual_isa(&k, &mut fs_buf, &mut io, 1, 0, 200_000), 0);
    let alloc_fid = read_u64(&fs_buf, 576) as usize;
    assert!(alloc_fid < 64, "allocated frame_id must be in 0..64");
    let ref_off = 64 + alloc_fid * 8;
    assert_eq!(
        read_u64(&fs_buf, ref_off),
        1,
        "allocated frame refcount == 1"
    );
    assert_eq!(read_u64(&fs_buf, 8), 63, "free_frames == 63");

    // 2. Take snapshot 0 (Op 2: COW_SNAPSHOT)
    put_u64(&mut io, 0, 0); // snap_id = 0
    assert_eq!(run_dual_isa(&k, &mut fs_buf, &mut io, 2, 0, 200_000), 0);
    assert_eq!(read_u64(&fs_buf, 16), 1, "snapshot_count == 1");
    assert_eq!(
        read_u64(&fs_buf, ref_off),
        2,
        "allocated frame refcount == 2 (shared CoW)"
    );

    // 3. Corrupted slive == 2 on snapshot 1 MUST be rejected fail-closed (-42) for BOTH Op 2 and Op 4!
    put_u64(&mut fs_buf, 768 + 128, 2); // snap[1].live = 2 (invalid non-boolean!)
    put_u64(&mut io, 0, 1);
    assert_eq!(
        run_dual_isa(&k, &mut fs_buf, &mut io, 2, 0, 200_000),
        -42,
        "COW_SNAPSHOT must reject corrupted slive == 2"
    );
    assert_eq!(
        run_dual_isa(&k, &mut fs_buf, &mut io, 4, 0, 200_000),
        -42,
        "FREE_SNAPSHOT must reject corrupted slive == 2"
    );
    put_u64(&mut fs_buf, 768 + 128, 0); // restore snap[1].live = 0

    // 4. Corrupted refcount == 0 on allocated frame referenced by live snapshot 0:
    //    FREE_SNAPSHOT MUST fail closed (-42) without underflowing refcount to u64::MAX!
    put_u64(&mut fs_buf, ref_off, 0);
    put_u64(&mut io, 0, 0);
    assert_eq!(
        run_dual_isa(&k, &mut fs_buf, &mut io, 4, 0, 200_000),
        -42,
        "FREE_SNAPSHOT must reject zero refcount without u64 underflow"
    );
    assert_eq!(
        read_u64(&fs_buf, ref_off),
        0,
        "refcount MUST NOT wrap to u64::MAX"
    );
    assert_eq!(
        read_u64(&fs_buf, 768),
        1,
        "snapshot 0 remains live on failed pre-check"
    );

    // 5. Restore refcount == 2 and verify clean FREE_SNAPSHOT succeeds!
    put_u64(&mut fs_buf, ref_off, 2);
    assert_eq!(run_dual_isa(&k, &mut fs_buf, &mut io, 4, 0, 200_000), 0);
    assert_eq!(
        read_u64(&fs_buf, ref_off),
        1,
        "refcount decremented cleanly from 2 to 1"
    );
    assert_eq!(read_u64(&fs_buf, 16), 0, "snapshot_count decremented to 0");
    assert_eq!(read_u64(&fs_buf, 768), 0, "snapshot 0 marked dead");

    // 6. Corrupted free_frames == 0 during ALLOC_LEAF_WRITE on unallocated leaf 1 MUST fail
    //    closed (-41) without underflowing free_frames to u64::MAX!
    put_u64(&mut fs_buf, 8, 0);
    put_u64(&mut io, 0, 1); // leaf_idx = 1 (unallocated)
    put_u64(&mut io, 8, 0xAAAA);
    put_u64(&mut io, 16, 0xBBBB);
    assert_eq!(
        run_dual_isa(&k, &mut fs_buf, &mut io, 1, 0, 200_000),
        -41,
        "ALLOC_LEAF_WRITE must fail closed when free_frames == 0"
    );
    assert_eq!(
        read_u64(&fs_buf, 8),
        0,
        "free_frames MUST NOT wrap to u64::MAX"
    );
}
