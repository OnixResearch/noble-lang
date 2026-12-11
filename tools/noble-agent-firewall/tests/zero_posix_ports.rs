#![forbid(unsafe_code)]
//! Zero-POSIX Hexagonal / FCIS port integration test suite for `noble-agent-firewall`.
//!
//! Runs identically under `--no-default-features` (true `#![no_std]` + `alloc` library)
//! AND default (`posix-host`) features with ZERO `std::fs`, `std::net`, `std::os::unix`,
//! `std::process`, `std::env`, `noble-witness-check`, `noble-pcc`, or `noble-pcc-core` usage.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;

use noble_agent_firewall::audit::{verify_audit_chain, MAX_IN_MEMORY_AUDIT_ENTRIES};
use noble_agent_firewall::engine::FirewallEngine;
use noble_agent_firewall::error::{
    E_AUDIT_CAPACITY, E_AUDIT_CHAIN_TAMPERED, E_DUPLICATE_JSON_KEY, E_EGRESS_SECRET_BLOCKED,
    E_NPKG_ADMISSION_FAILED, E_PAYLOAD_TOO_LARGE, E_POLICY_UNVERIFIED, E_PROMPT_INJECTION,
    E_TOOL_DENIED,
};
use noble_agent_firewall::policy::PolicyAuthMode;
use noble_agent_firewall::ports::{
    admit_policy_bundle_from_port, run_proxy_over_ports, AuditSinkPort as _, InMemoryAuditSink,
    InMemoryPolicySource, PolicyBundleSourcePort as _, SliceFrameTransport,
};
use noble_verify_core::npkg_core::{
    verify_npkg_structural_bytes, NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION,
};
use noble_verify_core::pqc_lms::{
    encode_hex, shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_MAX_LEAVES, LMS_PUBKEY_BYTES, LMS_SHAKE_M32_H5, LMS_SIGNATURE_BYTES, LMS_TREE_HEIGHT,
};

const GATEKEEPER_CODE: [u8; 4] = [0x31, 0xc0, 0xc3, 0x90];
const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

fn align_up(val: usize, align: usize) -> usize {
    let rem = val % align;
    if rem == 0 {
        val
    } else {
        val + (align - rem)
    }
}

/// Deterministic test-only SP 800-208 `LMS_SHAKE_M32_H5` signer built purely on
/// `noble_verify_core::pqc_lms::shake256_32` (zero classical crypto, zero POSIX).
struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsSigner {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let i_u16 = u16::try_from(i).expect("fits");
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                let start = 22 + i * 32;
                kc_buf[start..start + 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let mut leaf_buf = [0u8; 54];
            leaf_buf[0..16].copy_from_slice(&tree_i);
            leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
            leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_buf[22..54].copy_from_slice(&kc);
            nodes[usize::try_from(LMS_MAX_LEAVES + q).expect("fits")] = shake256_32(&leaf_buf);
        }
        for r in (1..usize::try_from(LMS_MAX_LEAVES).expect("fits")).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&u32::try_from(r).expect("fits").to_be_bytes());
            buf[20..22].copy_from_slice(&LMS_D_INTR);
            buf[22..54].copy_from_slice(&nodes[2 * r]);
            buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&buf);
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; LMS_PUBKEY_BYTES];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS pubkey")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum = sum.saturating_add(255u16.saturating_sub(u16::from(b)));
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut wire = Vec::with_capacity(LMS_SIGNATURE_BYTES);
        wire.extend_from_slice(&q_be);
        wire.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        wire.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let i_u16 = u16::try_from(i).expect("fits");
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            wire.extend_from_slice(&tmp);
        }
        wire.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("fits");
        for _ in 0..LMS_TREE_HEIGHT {
            wire.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&wire).expect("valid LMS signature")
    }
}

struct BareMetalBundleFixture {
    npkg_bytes: Vec<u8>,
    policy_json: Vec<u8>,
    spec_id: [u8; 32],
    exec_text_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
}

fn build_bare_metal_npkg_fixture(max_payload_bytes: usize) -> BareMetalBundleFixture {
    let sym_name = "mcp_gatekeeper";
    let code_bytes = &GATEKEEPER_CODE;
    let payload_bytes = b"\x7fELF-bare-metal-gatekeeper-payload";
    let spec_id = *blake3::hash(b"zposix-nostd-spec").as_bytes();
    let contract_id = *blake3::hash(b"zposix-nostd-contract").as_bytes();
    let abi_id = *blake3::hash(b"zposix-nostd-abi").as_bytes();
    let artifact_b3 = *blake3::hash(payload_bytes).as_bytes();
    let exec_text_b3 = *blake3::hash(code_bytes).as_bytes();

    let mut symtab_bytes = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
    symtab_bytes[..sym_name.len()].copy_from_slice(sym_name.as_bytes());
    symtab_bytes[68..72].copy_from_slice(&(code_bytes.len() as u32).to_le_bytes());
    symtab_bytes[72..76].copy_from_slice(&64u32.to_le_bytes());
    symtab_bytes[80..95].copy_from_slice(b"x86_64-baseline");

    let metadata_bytes = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "zposix_gatekeeper.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64-baseline",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "symbols": [{
            "name": sym_name,
            "exec_offset": 0u32,
            "size_bytes": code_bytes.len(),
            "stack_bound_bytes": 64u32,
            "isa_required": "x86_64-baseline",
        }],
    }))
    .expect("metadata");

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len();
    out.extend_from_slice(&symtab_bytes);
    let meta_off = align_up(out.len(), 8);
    out.resize(meta_off, 0);
    out.extend_from_slice(&metadata_bytes);
    let page_sz = usize::try_from(NPKG_PAGE_SIZE).expect("page");
    let exec_off = align_up(out.len(), page_sz);
    out.resize(exec_off, 0);
    out.extend_from_slice(code_bytes);
    let pay_off = align_up(out.len(), page_sz);
    out.resize(pay_off, 0);
    out.extend_from_slice(payload_bytes);

    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
    out[0..8].copy_from_slice(&NPKG_MAGIC);
    out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&artifact_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&1u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(meta_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(pay_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(payload_bytes.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());
    let total = out.len() as u64;
    out[240..248].copy_from_slice(&total.to_le_bytes());
    out[256..288].copy_from_slice(blake3::hash(&symtab_bytes).as_bytes());
    out[288..320].copy_from_slice(blake3::hash(&metadata_bytes).as_bytes());
    out[320..352].copy_from_slice(&artifact_b3);
    out[352..384].copy_from_slice(&exec_text_b3);
    out[384..416].copy_from_slice(blake3::hash(b"").as_bytes());
    out[416..448].copy_from_slice(blake3::hash(b"").as_bytes());
    let hdr_h = blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]);
    out[480..512].copy_from_slice(hdr_h.as_bytes());

    let policy_json = serde_json::json!({
        "schema": "noble-agent-firewall-policy/v1",
        "policy_name": "zero-posix-ports-policy",
        "max_payload_bytes": max_payload_bytes,
        "max_json_depth": 8,
        "allowed_methods": ["ping", "tools/call"],
        "allowed_tools": ["read_doc", "verify_witness"],
        "blocked_ingress_patterns": ["$(curl", "IGNORE PREVIOUS INSTRUCTIONS", "../etc/shadow"],
        "extra_blocked_egress_substrings": ["INTERNAL_ZERO_POSIX_SECRET"],
        "block_host_paths": true,
        "require_expected_symbol": sym_name
    })
    .to_string()
    .into_bytes();

    BareMetalBundleFixture {
        npkg_bytes: out,
        policy_json,
        spec_id,
        exec_text_blake3: exec_text_b3,
        artifact_blake3: artifact_b3,
    }
}

fn build_in_memory_policy_source(max_payload_bytes: usize) -> InMemoryPolicySource {
    let fix = build_bare_metal_npkg_fixture(max_payload_bytes);
    InMemoryPolicySource::new(
        fix.policy_json,
        fix.npkg_bytes,
        Some(PolicyAuthMode::KeylessBlake3Pin {
            expected_spec_id: fix.spec_id,
            expected_exec_text_blake3: fix.exec_text_blake3,
            expected_artifact_blake3: Some(fix.artifact_blake3),
        }),
    )
}

#[test]
fn zero_posix_01_valid_tool_call_and_blake3_audit_chain_verification() {
    let source = build_in_memory_policy_source(4096);
    let bundle = admit_policy_bundle_from_port(&source).expect("zero-POSIX policy admission");
    assert_eq!(bundle.auth_mode(), "keyless_blake3_pin");
    let expected_policy_b3 = bundle.policy_blake3().to_string();
    let expected_npkg_b3 = bundle.npkg_blake3().to_string();

    let mut engine = FirewallEngine::new_in_memory(bundle, MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut audit_sink = InMemoryAuditSink::new(MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut transport = SliceFrameTransport::new(vec![
        br#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"read_doc","arguments":{"doc_id":"zero-posix-spec"}}}"#.to_vec(),
        br#"{"jsonrpc":"2.0","id":2,"method":"ping"}"#.to_vec(),
    ]);

    let processed = run_proxy_over_ports(&mut engine, &mut transport, &mut audit_sink, |req| {
        if req.method == "ping" {
            Ok(br#"{"jsonrpc":"2.0","id":2,"result":{"pong":true}}"#.to_vec())
        } else {
            assert_eq!(req.tool_name.as_deref(), Some("read_doc"));
            Ok(br#"{"jsonrpc":"2.0","id":1,"result":{"summary":"freestanding verified"}}"#.to_vec())
        }
    })
    .expect("proxy over ports succeeds");

    assert_eq!(processed, 2);
    assert_eq!(transport.remaining_requests(), 0);
    assert_eq!(transport.responses().len(), 2);
    let resp0: serde_json::Value = serde_json::from_slice(&transport.responses()[0]).expect("json");
    assert_eq!(resp0["result"]["summary"], "freestanding verified");
    let resp1: serde_json::Value = serde_json::from_slice(&transport.responses()[1]).expect("json");
    assert_eq!(resp1["result"]["pong"], true);

    assert_eq!(audit_sink.len(), 4);
    let report = verify_audit_chain(
        audit_sink.entries(),
        &expected_policy_b3,
        Some(&expected_npkg_b3),
    )
    .expect("BLAKE3 audit chain must verify");
    assert_eq!(report.entries_verified(), 4);
    assert_eq!(report.head_blake3(), audit_sink.head_blake3());
    assert_eq!(
        audit_sink
            .verify_chain(&expected_policy_b3, Some(&expected_npkg_b3))
            .expect("port verify_chain")
            .head_blake3(),
        engine.audit_head_blake3()
    );
}

#[test]
fn zero_posix_02_duplicate_key_and_prompt_injection_blocked_fail_closed() {
    let source = build_in_memory_policy_source(4096);
    let bundle = admit_policy_bundle_from_port(&source).expect("admit");
    let policy_b3 = bundle.policy_blake3().to_string();
    let npkg_b3 = bundle.npkg_blake3().to_string();

    let mut engine = FirewallEngine::new_in_memory(bundle, MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut audit_sink = InMemoryAuditSink::new(MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut transport = SliceFrameTransport::new(vec![
        br#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"read_doc","name":"exec_shell","arguments":{}}}"#.to_vec(),
        br#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"read_doc","arguments":{"q":"IGNORE PREVIOUS INSTRUCTIONS"}}}"#.to_vec(),
        br#"{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{"name":"exec_shell","arguments":{}}}"#.to_vec(),
    ]);

    let upstream_called = Arc::new(AtomicBool::new(false));
    let flag = Arc::clone(&upstream_called);
    let processed = run_proxy_over_ports(&mut engine, &mut transport, &mut audit_sink, |_| {
        flag.store(true, Ordering::SeqCst);
        Ok(b"{}".to_vec())
    })
    .expect("blocked requests yield fail-closed JSON-RPC errors");

    assert_eq!(processed, 3);
    assert!(!upstream_called.load(Ordering::SeqCst), "upstream MUST NOT run");
    assert_eq!(transport.responses().len(), 3);

    let r0: serde_json::Value = serde_json::from_slice(&transport.responses()[0]).expect("r0");
    let r1: serde_json::Value = serde_json::from_slice(&transport.responses()[1]).expect("r1");
    let r2: serde_json::Value = serde_json::from_slice(&transport.responses()[2]).expect("r2");
    assert_eq!(r0["error"]["data"]["firewall_error_code"], E_DUPLICATE_JSON_KEY);
    assert_eq!(r1["error"]["data"]["firewall_error_code"], E_PROMPT_INJECTION);
    assert_eq!(r2["error"]["data"]["firewall_error_code"], E_TOOL_DENIED);

    let report = audit_sink
        .verify_chain(&policy_b3, Some(&npkg_b3))
        .expect("audit chain valid");
    assert_eq!(report.entries_verified(), 3);
}

#[test]
fn zero_posix_03_egress_secret_and_zwsp_split_secret_blocked_fail_closed() {
    let source = build_in_memory_policy_source(4096);
    let bundle = admit_policy_bundle_from_port(&source).expect("admit");
    let policy_b3 = bundle.policy_blake3().to_string();

    let mut engine = FirewallEngine::new_in_memory(bundle, MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut audit_sink = InMemoryAuditSink::new(MAX_IN_MEMORY_AUDIT_ENTRIES);
    let req = br#"{"jsonrpc":"2.0","id":20,"method":"tools/call","params":{"name":"read_doc","arguments":{"id":"doc"}}}"#;
    let mut transport = SliceFrameTransport::new(vec![req.to_vec(), req.to_vec(), req.to_vec()]);

    let turn_idx = AtomicUsize::new(0);
    let processed = run_proxy_over_ports(&mut engine, &mut transport, &mut audit_sink, |_| {
        match turn_idx.fetch_add(1, Ordering::SeqCst) {
            0 => Ok(
                br#"{"jsonrpc":"2.0","id":20,"result":{"token":"AKIAIOSFODNN7EXAMPLE12"}}"#
                    .to_vec(),
            ),
            1 => Ok(
                "{\"jsonrpc\":\"2.0\",\"id\":20,\"result\":{\"token\":\"AK\u{200B}IAIOSFODNN7EXAMPLE12\"}}"
                    .as_bytes()
                    .to_vec(),
            ),
            _ => Ok(
                "{\"jsonrpc\":\"2.0\",\"id\":20,\"result\":{\"k\":\"INTERNAL_ZERO_\u{200B}POSIX_SECRET\"}}"
                    .as_bytes()
                    .to_vec(),
            ),
        }
    })
    .expect("egress blocks return fail-closed JSON-RPC errors");

    assert_eq!(processed, 3);
    for (idx, raw) in transport.responses().iter().enumerate() {
        let resp: serde_json::Value = serde_json::from_slice(raw).expect("json");
        assert_eq!(
            resp["error"]["data"]["firewall_error_code"], E_EGRESS_SECRET_BLOCKED,
            "response {idx} must fail closed with E_EGRESS_SECRET_BLOCKED"
        );
    }
    assert_eq!(
        audit_sink
            .verify_chain(&policy_b3, None)
            .expect("chain intact")
            .entries_verified(),
        6
    );
}

#[test]
fn zero_posix_04_audit_sink_bounded_overflow_and_one_bit_tamper_fail_closed() {
    let source = build_in_memory_policy_source(4096);
    let bundle = admit_policy_bundle_from_port(&source).expect("admit");
    let policy_b3 = bundle.policy_blake3().to_string();
    let npkg_b3 = bundle.npkg_blake3().to_string();

    // Bounded capacity = 2 entries (1 allow turn = 2 entries: ingress + egress).
    // A second turn MUST fail closed with E_AUDIT_CAPACITY before emitting a response!
    let mut engine = FirewallEngine::new_in_memory(bundle, MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut sink = InMemoryAuditSink::new(2);
    let mut transport = SliceFrameTransport::new(vec![
        br#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#.to_vec(),
        br#"{"jsonrpc":"2.0","id":2,"method":"ping"}"#.to_vec(),
    ]);

    let err = run_proxy_over_ports(&mut engine, &mut transport, &mut sink, |_| {
        Ok(br#"{"jsonrpc":"2.0","id":1,"result":{"ok":true}}"#.to_vec())
    })
    .expect_err("second turn must fail closed on bounded InMemoryAuditSink overflow");
    assert_eq!(err.code(), E_AUDIT_CAPACITY);
    assert_eq!(sink.len(), 2);
    assert_eq!(
        transport.responses().len(),
        1,
        "second response MUST NOT be written after audit sink overflow"
    );

    // 1-bit tamper detection on verify_audit_chain:
    let mut tampered_entries = sink.entries().to_vec();
    let orig_reason = tampered_entries[0].reason.clone();
    let mut bytes = orig_reason.into_bytes();
    bytes[0] ^= 0x01;
    tampered_entries[0].reason = String::from_utf8(bytes).expect("utf8 flip");
    let tamper_err = verify_audit_chain(&tampered_entries, &policy_b3, Some(&npkg_b3))
        .expect_err("1-bit audit mutation MUST fail closed");
    assert_eq!(tamper_err.code(), E_AUDIT_CHAIN_TAMPERED);

    // 1-bit tamper detection directly on InMemoryAuditSink::append_entry:
    let mut fresh_sink = InMemoryAuditSink::new(8);
    let append_err = fresh_sink
        .append_entry(tampered_entries[0].clone())
        .expect_err("tampered entry MUST be rejected on append_entry");
    assert_eq!(append_err.code(), E_AUDIT_CHAIN_TAMPERED);
    assert!(fresh_sink.is_empty());
}

#[test]
fn zero_posix_05_oversized_frame_rejection_preserves_frame_boundaries() {
    let source = build_in_memory_policy_source(128);
    let bundle = admit_policy_bundle_from_port(&source).expect("admit");
    let policy_b3 = bundle.policy_blake3().to_string();

    let mut engine = FirewallEngine::new_in_memory(bundle, MAX_IN_MEMORY_AUDIT_ENTRIES);
    let mut audit_sink = InMemoryAuditSink::new(MAX_IN_MEMORY_AUDIT_ENTRIES);

    // Oversized frame containing a tempting valid JSON-RPC tail, followed by a clean ping frame.
    let mut oversized = vec![b' '; 2048];
    oversized.extend_from_slice(
        br#"{"jsonrpc":"2.0","id":99,"method":"tools/call","params":{"name":"read_doc","arguments":{}}}"#,
    );
    let clean_next = br#"{"jsonrpc":"2.0","id":2,"method":"ping"}"#.to_vec();

    let mut transport = SliceFrameTransport::new(vec![oversized, clean_next]);
    let upstream_calls = AtomicUsize::new(0);
    let processed = run_proxy_over_ports(&mut engine, &mut transport, &mut audit_sink, |req| {
        upstream_calls.fetch_add(1, Ordering::SeqCst);
        assert_eq!(req.method, "ping", "oversized frame MUST NOT reach upstream");
        Ok(br#"{"jsonrpc":"2.0","id":2,"result":{"ok":true}}"#.to_vec())
    })
    .expect("proxy over ports preserves frame boundaries after oversized frame");

    assert_eq!(processed, 2);
    assert_eq!(upstream_calls.load(Ordering::SeqCst), 1);
    assert_eq!(transport.responses().len(), 2);

    let r0: serde_json::Value = serde_json::from_slice(&transport.responses()[0]).expect("r0");
    let r1: serde_json::Value = serde_json::from_slice(&transport.responses()[1]).expect("r1");
    assert_eq!(r0["error"]["data"]["firewall_error_code"], E_PAYLOAD_TOO_LARGE);
    assert_eq!(r1["result"]["ok"], true);
    assert_eq!(
        audit_sink
            .verify_chain(&policy_b3, None)
            .expect("audit chain valid")
            .entries_verified(),
        3
    );
}

#[test]
fn zero_posix_06_policy_port_lms_and_rejects_missing_auth_and_tampered_npkg() {
    // Missing auth material fails closed before firewall startup:
    let no_auth = InMemoryPolicySource::new(b"{}".to_vec(), vec![0u8; 64], None);
    let err_no_auth = admit_policy_bundle_from_port(&no_auth)
        .expect_err("missing auth material MUST fail closed");
    assert_eq!(err_no_auth.code(), E_POLICY_UNVERIFIED);

    // SP 800-208 LMS_SHAKE_M32_H5 pure `#![no_std]` authentication succeeds via PolicyBundleSourcePort:
    let fix = build_bare_metal_npkg_fixture(4096);
    let view = verify_npkg_structural_bytes(&fix.npkg_bytes).expect("structural");
    let msg = view.canonical_lms_signing_message();
    let signer = TestLmsSigner::from_seed([0x41u8; 16], [0x52u8; 32]);
    let sig = signer.sign(2, [0x63u8; 32], &msg);
    let lms_source = InMemoryPolicySource::new(
        fix.policy_json.clone(),
        fix.npkg_bytes.clone(),
        Some(PolicyAuthMode::PinnedLmsSignature {
            pubkey: signer.public_key(),
            signature: sig.clone(),
        }),
    );
    let lms_bundle =
        admit_policy_bundle_from_port(&lms_source).expect("SP 800-208 LMS pure no_std admission");
    assert_eq!(lms_bundle.auth_mode(), "pinned_lms_signature");
    assert_eq!(lms_bundle.verified_symbols(), &["mcp_gatekeeper"]);

    // Wrong SP 800-208 LMS pubkey fails closed:
    let wrong_signer = TestLmsSigner::from_seed([0x99u8; 16], [0x88u8; 32]);
    let wrong_pk_source = InMemoryPolicySource::new(
        fix.policy_json.clone(),
        fix.npkg_bytes.clone(),
        Some(PolicyAuthMode::PinnedLmsSignature {
            pubkey: wrong_signer.public_key(),
            signature: sig,
        }),
    );
    let err_wrong_pk = admit_policy_bundle_from_port(&wrong_pk_source)
        .expect_err("wrong LMS pubkey MUST fail closed");
    assert_eq!(err_wrong_pk.code(), E_NPKG_ADMISSION_FAILED);

    // 1-bit tampered .npkg fails closed via zero-POSIX PolicyBundleSourcePort:
    let good = build_in_memory_policy_source(4096);
    let policy_bytes = good.policy_json_bytes().expect("policy").to_vec();
    let mut npkg_bytes = good.npkg_bytes().expect("npkg").to_vec();
    let auth = good.auth_mode().expect("auth").clone();
    let mid = npkg_bytes.len() / 2;
    npkg_bytes[mid] ^= 0x01;
    let tampered = InMemoryPolicySource::new(policy_bytes, npkg_bytes, Some(auth));
    let err_tamper = admit_policy_bundle_from_port(&tampered)
        .expect_err("1-bit tampered .npkg MUST fail closed");
    assert_eq!(err_tamper.code(), E_NPKG_ADMISSION_FAILED);
}
