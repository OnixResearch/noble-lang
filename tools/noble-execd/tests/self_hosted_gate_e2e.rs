#![forbid(unsafe_code)]
//! Self-Hosted Pure `.nssa` Admission & Capability Gatekeeper End-to-End Parity & Zen 5 Hardware Test.
//!
//! Compiles ONE canonical Noble SSA source (`kernels/gatekeeper/agent_eval_admit.nssa`) to BOTH:
//!   1. Native x86-64 System V AMD64 machine code (`noble-lower compile-store-world-superopt`
//!      and `noble-lower compile-store-world-regalloc`), AND
//!   2. WebAssembly 1.0 portable bytecode (`noble_lower::wasm_emit::lower_store_world_source_to_wasm`,
//!      `T2_PORTABLE_BYTECODE`),
//!
//! and proves:
//!   - 3-way 100% bit-identical admission parity across return `i64` AND the entire 128-byte
//!     post-call `%policy` state + audit buffer (`Rust reference == Native x86-64 .nssa == wasm32 .nssa`)
//!     over valid manifests, sequential monotonic nonce streams, and all 13 distinct fail-closed
//!     denial classes (bad magic, bad version, truncated/oversized manifest, framing & pre-wrap
//!     trailer overflow, 1-bit BLAKE3 digest tamper across all 4 u64 words, capability escalation,
//!     stack overflow, memory exceeded, fuel bomb, missing AVX-512 host ISA bit, replayed/saturated
//!     nonce, bad policy/flags, and compound multi-violation attacks);
//!   - `>= 5,000` live Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack hardware
//!     calls (`0` mismatches, `0` SIGSEGV, `0` callee-saved GPR clobbers, `0` manifest mutations);
//!   - Measured pinned (`taskset -c 2` / CPU 2 affinity) sub-microsecond admission latency (`ns/call`)
//!     alongside exact compiled x86-64 `.text` and `.wasm` byte sizes.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

// Wire & ABI constants matching `kernels/gatekeeper/agent_eval_admit.nssa`
const MANIFEST_MAGIC: u64 = 0x4D44_4145_4C42_4F4E; // "NOBLEADM" LE
const MANIFEST_VERSION: u32 = 1;
const MANIFEST_HEADER_BYTES: u32 = 128;
const MANIFEST_MAX_BYTES: u64 = 4096;
const MANIFEST_MAX_TRAILER_BYTES: u64 = 3968;
const POLICY_BYTES: usize = 128;

// Caller flags
const FLAG_DRY_RUN: u64 = 1 << 0;

// Capability rights bits
const CAP_EVAL_PURE: u64 = 1 << 0;
const CAP_READ_INPUT: u64 = 1 << 1;
const CAP_WRITE_OUTPUT: u64 = 1 << 2;
const CAP_DETERMINISTIC_MEM: u64 = 1 << 3;
const CAP_NET_RAW: u64 = 1 << 63;

// ISA feature bits
const ISA_X86_64_BASE: u64 = 1 << 0;
const ISA_AVX2: u64 = 1 << 1;
const ISA_BMI1_BMI2: u64 = 1 << 2;
const ISA_AVX512F: u64 = 1 << 3;
const ISA_WASM32_V1: u64 = 1 << 4;

// Distinct fail-closed return codes
const ADMIT_ALLOW: i64 = 0;
const E_ADMIT_TRUNCATED: i64 = -1;
const E_ADMIT_OVERSIZED: i64 = -2;
const E_ADMIT_BAD_MAGIC: i64 = -3;
const E_ADMIT_BAD_VERSION: i64 = -4;
const E_ADMIT_BAD_FRAMING: i64 = -5;
const E_ADMIT_DIGEST_MISMATCH: i64 = -6;
const E_ADMIT_CAP_ESCALATION: i64 = -7;
const E_ADMIT_STACK_EXCEEDED: i64 = -8;
const E_ADMIT_MEM_EXCEEDED: i64 = -9;
const E_ADMIT_FUEL_EXCEEDED: i64 = -10;
const E_ADMIT_ISA_MISMATCH: i64 = -11;
const E_ADMIT_REPLAY_NONCE: i64 = -12;
const E_ADMIT_BAD_POLICY: i64 = -13;

// Audit failed_check_mask bits
const MASK_TRUNCATED: u64 = 1 << 0;
const MASK_OVERSIZED: u64 = 1 << 1;
const MASK_BAD_MAGIC: u64 = 1 << 2;
const MASK_BAD_VERSION: u64 = 1 << 3;
const MASK_BAD_FRAMING: u64 = 1 << 4;
const MASK_DIGEST: u64 = 1 << 5;
const MASK_CAP: u64 = 1 << 6;
const MASK_STACK: u64 = 1 << 7;
const MASK_MEM: u64 = 1 << 8;
const MASK_FUEL: u64 = 1 << 9;
const MASK_ISA: u64 = 1 << 10;
const MASK_NONCE: u64 = 1 << 11;
const MASK_BAD_POLICY: u64 = 1 << 12;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn artifact_dir() -> (PathBuf, bool) {
    if let Ok(dir) = std::env::var("NOBLE_SELF_EXECD_ARTIFACT_DIR") {
        let p = PathBuf::from(dir);
        fs::create_dir_all(&p).expect("create NOBLE_SELF_EXECD_ARTIFACT_DIR");
        return (p, false);
    }
    let p = std::env::temp_dir().join(format!("noble-self-execd-gate-{}", std::process::id()));
    fs::create_dir_all(&p).expect("create temp artifact dir");
    (p, true)
}

fn resolve_clang_bin() -> String {
    for env_key in ["NOBLE_CLANG", "NOBLE_HOST_CC", "CC"] {
        if let Ok(c) = std::env::var(env_key) {
            if !c.is_empty()
                && (Path::new(&c).is_file()
                    || Command::new(&c).arg("--version").output().is_ok())
            {
                return c;
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn resolve_bun_bin() -> String {
    for env_key in ["NOBLE_BUN_BIN", "BUN_BIN"] {
        if let Ok(b) = std::env::var(env_key) {
            if !b.is_empty()
                && (Path::new(&b).is_file()
                    || Command::new(&b).arg("--version").output().is_ok())
            {
                return b;
            }
        }
    }
    if Command::new("bun").arg("--version").output().is_ok() {
        return "bun".to_string();
    }
    let mut fallbacks: Vec<PathBuf> = Vec::new();
    if let Ok(home) = std::env::var("HOME") {
        fallbacks.push(PathBuf::from(&home).join(".bun/bin/bun"));
        fallbacks.push(PathBuf::from(&home).join(".nix-profile/bin/bun"));
    }
    fallbacks.push(PathBuf::from("/run/current-system/sw/bin/bun"));
    for cand in fallbacks {
        if cand.is_file() {
            return cand.to_string_lossy().into_owned();
        }
    }
    "bun".to_string()
}

fn read_u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

fn write_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn write_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

fn hex_decode(hex: &str) -> Vec<u8> {
    assert!(hex.len().is_multiple_of(2), "odd hex length");
    let mut out = Vec::with_capacity(hex.len() / 2);
    let raw = hex.as_bytes();
    let mut i = 0usize;
    while i < raw.len() {
        let s = std::str::from_utf8(&raw[i..i + 2]).expect("ascii hex");
        out.push(u8::from_str_radix(s, 16).expect("valid hex byte"));
        i += 2;
    }
    out
}

/// Pure Rust reference oracle matching `kernels/gatekeeper/agent_eval_admit.nssa` bit-for-bit.
fn reference_agent_eval_admit(
    manifest: &[u8],
    policy: &mut [u8; POLICY_BYTES],
    manifest_len_arg: u64,
    flags: u64,
) -> i64 {
    let policy_max_len = read_u64_le(policy, 72);
    let policy_resv = read_u64_le(policy, 80);
    let last_nonce = read_u64_le(policy, 88);

    let mut decision: i64 = E_ADMIT_BAD_POLICY;
    let mut fail_mask: u64 = MASK_BAD_POLICY;
    let mut eff_rights: u64 = 0;
    let mut out_nonce: u64 = last_nonce;

    let policy_bad = (flags & !FLAG_DRY_RUN) != 0
        || policy_max_len < u64::from(MANIFEST_HEADER_BYTES)
        || policy_max_len > MANIFEST_MAX_BYTES
        || policy_resv != 0;

    if !policy_bad {
        if manifest_len_arg < u64::from(MANIFEST_HEADER_BYTES) {
            decision = E_ADMIT_TRUNCATED;
            fail_mask = MASK_TRUNCATED;
        } else if manifest_len_arg > MANIFEST_MAX_BYTES || manifest_len_arg > policy_max_len {
            decision = E_ADMIT_OVERSIZED;
            fail_mask = MASK_OVERSIZED;
        } else {
            assert!(
                manifest.len() >= MANIFEST_HEADER_BYTES as usize,
                "reference caller passed short slice for non-truncated length"
            );
            let magic = read_u64_le(manifest, 0);
            if magic != MANIFEST_MAGIC {
                decision = E_ADMIT_BAD_MAGIC;
                fail_mask = MASK_BAD_MAGIC;
            } else {
                let version = read_u32_le(manifest, 8);
                if version != MANIFEST_VERSION {
                    decision = E_ADMIT_BAD_VERSION;
                    fail_mask = MASK_BAD_VERSION;
                } else {
                    let hdr_bytes = read_u32_le(manifest, 12);
                    let decl_total = read_u64_le(manifest, 16);
                    let resv0 = read_u64_le(manifest, 24);
                    let trailer_len = read_u64_le(manifest, 112);
                    let resv1 = read_u64_le(manifest, 120);

                    let framing_bad = hdr_bytes != MANIFEST_HEADER_BYTES
                        || decl_total != manifest_len_arg
                        || resv0 != 0
                        || resv1 != 0
                        || trailer_len > MANIFEST_MAX_TRAILER_BYTES
                        || (u64::from(MANIFEST_HEADER_BYTES).wrapping_add(trailer_len)
                            != decl_total);

                    if framing_bad {
                        decision = E_ADMIT_BAD_FRAMING;
                        fail_mask = MASK_BAD_FRAMING;
                    } else {
                        // Constant-time 32-byte BLAKE3 equality across all 4 x u64 words.
                        let mut digest_diff: u64 = 0;
                        for w in 0..4usize {
                            let mw = read_u64_le(manifest, 32 + w * 8);
                            let pw = read_u64_le(policy, w * 8);
                            digest_diff |= mw ^ pw;
                        }
                        let err_digest = digest_diff != 0;

                        let req_rights = read_u64_le(manifest, 64);
                        let grant_rights = read_u64_le(policy, 32);
                        let err_cap = req_rights == 0 || (req_rights & !grant_rights) != 0;

                        let req_stack = read_u64_le(manifest, 72);
                        let max_stack = read_u64_le(policy, 40);
                        let err_stack = req_stack == 0 || req_stack > max_stack;

                        let req_mem = read_u64_le(manifest, 80);
                        let max_mem = read_u64_le(policy, 48);
                        let err_mem = req_mem == 0 || req_mem > max_mem;

                        let req_fuel = read_u64_le(manifest, 88);
                        let max_fuel = read_u64_le(policy, 56);
                        let err_fuel = req_fuel == 0 || req_fuel > max_fuel;

                        let req_isa = read_u64_le(manifest, 96);
                        let host_isa = read_u64_le(policy, 64);
                        let err_isa = req_isa == 0 || (req_isa & !host_isa) != 0;

                        let nonce = read_u64_le(manifest, 104);
                        let err_nonce = nonce <= last_nonce;

                        fail_mask = (u64::from(err_digest) << 5)
                            | (u64::from(err_cap) << 6)
                            | (u64::from(err_stack) << 7)
                            | (u64::from(err_mem) << 8)
                            | (u64::from(err_fuel) << 9)
                            | (u64::from(err_isa) << 10)
                            | (u64::from(err_nonce) << 11);

                        if err_digest {
                            decision = E_ADMIT_DIGEST_MISMATCH;
                        } else if err_cap {
                            decision = E_ADMIT_CAP_ESCALATION;
                        } else if err_stack {
                            decision = E_ADMIT_STACK_EXCEEDED;
                        } else if err_mem {
                            decision = E_ADMIT_MEM_EXCEEDED;
                        } else if err_fuel {
                            decision = E_ADMIT_FUEL_EXCEEDED;
                        } else if err_isa {
                            decision = E_ADMIT_ISA_MISMATCH;
                        } else if err_nonce {
                            decision = E_ADMIT_REPLAY_NONCE;
                        } else {
                            decision = ADMIT_ALLOW;
                            eff_rights = req_rights & grant_rights;
                            out_nonce = nonce;
                            if (flags & FLAG_DRY_RUN) == 0 {
                                write_u64_le(policy, 88, nonce);
                            }
                        }
                    }
                }
            }
        }
    }

    write_u64_le(policy, 96, decision as u64);
    write_u64_le(policy, 104, fail_mask);
    write_u64_le(policy, 112, eff_rights);
    write_u64_le(policy, 120, out_nonce);
    decision
}

#[derive(Clone)]
struct ManifestSpec {
    magic: u64,
    version: u32,
    header_bytes: u32,
    declared_total_len: u64,
    reserved_zero_0: u64,
    artifact_blake3: [u8; 32],
    req_rights: u64,
    req_stack_bytes: u64,
    req_mem_bytes: u64,
    req_fuel: u64,
    required_isa: u64,
    nonce: u64,
    trailer_len: u64,
    reserved_zero_1: u64,
    trailer_bytes: Vec<u8>,
}

impl ManifestSpec {
    fn valid_default(digest: [u8; 32]) -> Self {
        Self {
            magic: MANIFEST_MAGIC,
            version: MANIFEST_VERSION,
            header_bytes: MANIFEST_HEADER_BYTES,
            declared_total_len: 128,
            reserved_zero_0: 0,
            artifact_blake3: digest,
            req_rights: CAP_EVAL_PURE | CAP_READ_INPUT | CAP_WRITE_OUTPUT,
            req_stack_bytes: 2048,
            req_mem_bytes: 65_536,
            req_fuel: 250_000,
            required_isa: ISA_X86_64_BASE | ISA_AVX2,
            nonce: 42,
            trailer_len: 0,
            reserved_zero_1: 0,
            trailer_bytes: Vec::new(),
        }
    }

    fn encode(&self) -> Vec<u8> {
        let mut out = vec![0u8; 128 + self.trailer_bytes.len()];
        write_u64_le(&mut out, 0, self.magic);
        write_u32_le(&mut out, 8, self.version);
        write_u32_le(&mut out, 12, self.header_bytes);
        write_u64_le(&mut out, 16, self.declared_total_len);
        write_u64_le(&mut out, 24, self.reserved_zero_0);
        out[32..64].copy_from_slice(&self.artifact_blake3);
        write_u64_le(&mut out, 64, self.req_rights);
        write_u64_le(&mut out, 72, self.req_stack_bytes);
        write_u64_le(&mut out, 80, self.req_mem_bytes);
        write_u64_le(&mut out, 88, self.req_fuel);
        write_u64_le(&mut out, 96, self.required_isa);
        write_u64_le(&mut out, 104, self.nonce);
        write_u64_le(&mut out, 112, self.trailer_len);
        write_u64_le(&mut out, 120, self.reserved_zero_1);
        out[128..].copy_from_slice(&self.trailer_bytes);
        out
    }
}

#[derive(Clone)]
struct PolicySpec {
    expected_blake3: [u8; 32],
    grant_rights: u64,
    max_stack_bytes: u64,
    max_mem_bytes: u64,
    max_fuel: u64,
    host_isa_mask: u64,
    policy_max_manifest_bytes: u64,
    reserved_policy_flags: u64,
    last_seen_nonce: u64,
}

impl PolicySpec {
    fn valid_default(digest: [u8; 32]) -> Self {
        Self {
            expected_blake3: digest,
            grant_rights: CAP_EVAL_PURE | CAP_READ_INPUT | CAP_WRITE_OUTPUT | CAP_DETERMINISTIC_MEM,
            max_stack_bytes: 8192,
            max_mem_bytes: 1_048_576,
            max_fuel: 1_000_000,
            host_isa_mask: ISA_X86_64_BASE | ISA_AVX2 | ISA_BMI1_BMI2 | ISA_WASM32_V1,
            policy_max_manifest_bytes: 4096,
            reserved_policy_flags: 0,
            last_seen_nonce: 41,
        }
    }

    fn encode(&self, audit_poison: u8) -> [u8; POLICY_BYTES] {
        let mut out = [audit_poison; POLICY_BYTES];
        out[0..32].copy_from_slice(&self.expected_blake3);
        write_u64_le(&mut out, 32, self.grant_rights);
        write_u64_le(&mut out, 40, self.max_stack_bytes);
        write_u64_le(&mut out, 48, self.max_mem_bytes);
        write_u64_le(&mut out, 56, self.max_fuel);
        write_u64_le(&mut out, 64, self.host_isa_mask);
        write_u64_le(&mut out, 72, self.policy_max_manifest_bytes);
        write_u64_le(&mut out, 80, self.reserved_policy_flags);
        write_u64_le(&mut out, 88, self.last_seen_nonce);
        out
    }
}

struct GateTestCase {
    name: String,
    manifest: Vec<u8>,
    manifest_len_arg: u64,
    policy_in: [u8; POLICY_BYTES],
    flags: u64,
    expected_rc: i64,
    expected_mask: u64,
    expected_policy_out: [u8; POLICY_BYTES],
}

fn make_case(
    name: &str,
    manifest: Vec<u8>,
    manifest_len_arg: u64,
    policy_in: [u8; POLICY_BYTES],
    flags: u64,
    want_rc: i64,
    want_mask: u64,
) -> GateTestCase {
    let mut pol_out = policy_in;
    let rc = reference_agent_eval_admit(&manifest, &mut pol_out, manifest_len_arg, flags);
    assert_eq!(rc, want_rc, "reference rc mismatch for case `{name}`");
    let got_mask = read_u64_le(&pol_out, 104);
    assert_eq!(got_mask, want_mask, "reference mask mismatch for case `{name}`");
    GateTestCase {
        name: name.to_string(),
        manifest,
        manifest_len_arg,
        policy_in,
        flags,
        expected_rc: rc,
        expected_mask: got_mask,
        expected_policy_out: pol_out,
    }
}

fn build_adversarial_and_valid_corpus() -> Vec<GateTestCase> {
    let digest = *blake3::hash(b"noble-agent-eval-verified-artifact/v1").as_bytes();
    let base_m = ManifestSpec::valid_default(digest);
    let base_p = PolicySpec::valid_default(digest);
    let mut cases = Vec::new();

    // 1. Valid manifests (exact 128 B, with trailer, max 4096 B, exact ceilings, dry-run)
    cases.push(make_case(
        "valid_exact_128b",
        base_m.encode(),
        128,
        base_p.encode(0xCC),
        0,
        ADMIT_ALLOW,
        0,
    ));

    {
        let mut m = base_m.clone();
        m.trailer_len = 384;
        m.declared_total_len = 512;
        m.trailer_bytes = (0..384u32).map(|i| ((i * 37 + 11) & 0xff) as u8).collect();
        cases.push(make_case(
            "valid_with_384b_trailer",
            m.encode(),
            512,
            base_p.encode(0x5A),
            0,
            ADMIT_ALLOW,
            0,
        ));
    }

    {
        let mut m = base_m.clone();
        m.trailer_len = MANIFEST_MAX_TRAILER_BYTES;
        m.declared_total_len = MANIFEST_MAX_BYTES;
        m.trailer_bytes = vec![0xAB; MANIFEST_MAX_TRAILER_BYTES as usize];
        cases.push(make_case(
            "valid_max_4096b_manifest",
            m.encode(),
            MANIFEST_MAX_BYTES,
            base_p.encode(0xFF),
            0,
            ADMIT_ALLOW,
            0,
        ));
    }

    {
        let mut m = base_m.clone();
        m.req_rights = base_p.grant_rights;
        m.req_stack_bytes = base_p.max_stack_bytes;
        m.req_mem_bytes = base_p.max_mem_bytes;
        m.req_fuel = base_p.max_fuel;
        m.required_isa = base_p.host_isa_mask;
        m.nonce = u64::MAX;
        cases.push(make_case(
            "valid_exact_boundary_ceilings_and_u64max_nonce",
            m.encode(),
            128,
            base_p.encode(0xA5),
            0,
            ADMIT_ALLOW,
            0,
        ));
    }

    {
        let mut p = base_p.encode(0xCC);
        let orig_nonce = read_u64_le(&p, 88);
        let c = make_case(
            "valid_dry_run_preserves_last_seen_nonce",
            base_m.encode(),
            128,
            p,
            FLAG_DRY_RUN,
            ADMIT_ALLOW,
            0,
        );
        assert_eq!(read_u64_le(&c.expected_policy_out, 88), orig_nonce);
        assert_eq!(read_u64_le(&c.expected_policy_out, 120), base_m.nonce);
        p[88..96].copy_from_slice(&orig_nonce.to_le_bytes());
        cases.push(c);
    }

    // 2. Attack Class A: Truncated manifests (0 B, 1 B, 7 B, 63 B, 127 B) -> -1
    for trunc_len in [0usize, 1, 7, 63, 127] {
        let raw = base_m.encode()[..trunc_len].to_vec();
        cases.push(make_case(
            &format!("attack_truncated_{trunc_len}b"),
            raw,
            trunc_len as u64,
            base_p.encode(0xCC),
            0,
            E_ADMIT_TRUNCATED,
            MASK_TRUNCATED,
        ));
    }

    // 3. Attack Class B: Oversized manifests (> policy_max and > hard 4096 B) -> -2
    {
        let mut p = base_p.clone();
        p.policy_max_manifest_bytes = 256;
        let mut m = base_m.clone();
        m.trailer_len = 256;
        m.declared_total_len = 384;
        m.trailer_bytes = vec![0x11; 256];
        cases.push(make_case(
            "attack_oversized_above_policy_cap",
            m.encode(),
            384,
            p.encode(0xCC),
            0,
            E_ADMIT_OVERSIZED,
            MASK_OVERSIZED,
        ));
    }
    cases.push(make_case(
        "attack_oversized_4097b_arg",
        base_m.encode(),
        4097,
        base_p.encode(0xCC),
        0,
        E_ADMIT_OVERSIZED,
        MASK_OVERSIZED,
    ));
    cases.push(make_case(
        "attack_oversized_u64max_arg",
        base_m.encode(),
        u64::MAX,
        base_p.encode(0xCC),
        0,
        E_ADMIT_OVERSIZED,
        MASK_OVERSIZED,
    ));

    // 4. Attack Class C: Bad magic -> -3
    {
        let mut m = base_m.clone();
        m.magic ^= 1;
        cases.push(make_case(
            "attack_bad_magic_1bit",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_BAD_MAGIC,
            MASK_BAD_MAGIC,
        ));
    }
    {
        let mut m = base_m.clone();
        m.magic = 0;
        cases.push(make_case(
            "attack_bad_magic_zero",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_BAD_MAGIC,
            MASK_BAD_MAGIC,
        ));
    }

    // 5. Attack Class D: Bad version -> -4
    for bad_ver in [0u32, 2, u32::MAX] {
        let mut m = base_m.clone();
        m.version = bad_ver;
        cases.push(make_case(
            &format!("attack_bad_version_{bad_ver}"),
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_BAD_VERSION,
            MASK_BAD_VERSION,
        ));
    }

    // 6. Attack Class E: Framing & pre-wrap integer overflow -> -5
    {
        let mut m = base_m.clone();
        m.header_bytes = 64;
        cases.push(make_case(
            "attack_framing_bad_header_bytes",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_BAD_FRAMING,
            MASK_BAD_FRAMING,
        ));
    }
    {
        let mut m = base_m.clone();
        m.declared_total_len = 256;
        cases.push(make_case(
            "attack_framing_declared_len_mismatch",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_BAD_FRAMING,
            MASK_BAD_FRAMING,
        ));
    }
    {
        let mut m = base_m.clone();
        m.reserved_zero_0 = 1;
        cases.push(make_case(
            "attack_framing_reserved0_nonzero",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_BAD_FRAMING,
            MASK_BAD_FRAMING,
        ));
    }
    {
        let mut m = base_m.clone();
        m.reserved_zero_1 = 1 << 63;
        cases.push(make_case(
            "attack_framing_reserved1_nonzero",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_BAD_FRAMING,
            MASK_BAD_FRAMING,
        ));
    }
    {
        // Pre-wrap overflow attack: 128u64.wrapping_add(u64::MAX - 127) wraps to 0,
        // so pre-wrap `trailer_len > 3968` MUST reject before addition!
        let mut m = base_m.clone();
        m.trailer_len = u64::MAX - 127;
        cases.push(make_case(
            "attack_framing_trailer_u64_wraparound",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_BAD_FRAMING,
            MASK_BAD_FRAMING,
        ));
    }

    // 7. Attack Class F: 1-bit BLAKE3 digest tamper across ALL 4 u64 words -> -6
    for (byte_idx, bit_mask, tag) in [
        (0usize, 0x01u8, "word0_bit0"),
        (8usize, 0x80u8, "word1_bit63"),
        (16usize, 0x08u8, "word2_bit3"),
        (31usize, 0x80u8, "word3_msb"),
    ] {
        let mut m = base_m.clone();
        m.artifact_blake3[byte_idx] ^= bit_mask;
        cases.push(make_case(
            &format!("attack_digest_1bit_tamper_{tag}"),
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_DIGEST_MISMATCH,
            MASK_DIGEST,
        ));
    }

    // 8. Attack Class G: Capability escalation -> -7
    {
        let mut m = base_m.clone();
        m.req_rights |= CAP_NET_RAW;
        cases.push(make_case(
            "attack_cap_escalation_net_raw_msb",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_CAP_ESCALATION,
            MASK_CAP,
        ));
    }
    {
        let mut m = base_m.clone();
        m.req_rights |= 1 << 4;
        cases.push(make_case(
            "attack_cap_escalation_single_ungranted_bit",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_CAP_ESCALATION,
            MASK_CAP,
        ));
    }
    {
        let mut m = base_m.clone();
        m.req_rights = 0;
        cases.push(make_case(
            "attack_cap_zero_rights",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_CAP_ESCALATION,
            MASK_CAP,
        ));
    }

    // 9. Attack Class H: Stack budget exceeded / zero -> -8
    for (bad_stack, tag) in [
        (base_p.max_stack_bytes + 1, "plus1"),
        (u64::MAX, "u64max"),
        (0, "zero"),
    ] {
        let mut m = base_m.clone();
        m.req_stack_bytes = bad_stack;
        cases.push(make_case(
            &format!("attack_stack_overflow_{tag}"),
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_STACK_EXCEEDED,
            MASK_STACK,
        ));
    }

    // 10. Attack Class I: Memory budget exceeded / zero -> -9
    for (bad_mem, tag) in [
        (base_p.max_mem_bytes + 1, "plus1"),
        (u64::MAX, "u64max"),
        (0, "zero"),
    ] {
        let mut m = base_m.clone();
        m.req_mem_bytes = bad_mem;
        cases.push(make_case(
            &format!("attack_mem_exceeded_{tag}"),
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_MEM_EXCEEDED,
            MASK_MEM,
        ));
    }

    // 11. Attack Class J: Fuel bomb / zero -> -10
    for (bad_fuel, tag) in [
        (base_p.max_fuel + 1, "plus1"),
        (u64::MAX, "u64max"),
        (0, "zero"),
    ] {
        let mut m = base_m.clone();
        m.req_fuel = bad_fuel;
        cases.push(make_case(
            &format!("attack_fuel_bomb_{tag}"),
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_FUEL_EXCEEDED,
            MASK_FUEL,
        ));
    }

    // 12. Attack Class K: Missing AVX-512 host ISA bit / zero ISA -> -11
    {
        let mut m = base_m.clone();
        m.required_isa = ISA_X86_64_BASE | ISA_AVX2 | ISA_AVX512F;
        cases.push(make_case(
            "attack_missing_avx512_host_bit",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_ISA_MISMATCH,
            MASK_ISA,
        ));
    }
    {
        let mut m = base_m.clone();
        m.required_isa = 0;
        cases.push(make_case(
            "attack_zero_isa_mask",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_ISA_MISMATCH,
            MASK_ISA,
        ));
    }

    // 13. Attack Class L: Replayed, stale, zero, and saturated-u64max nonces -> -12
    for (bad_nonce, tag) in [(41u64, "exact_replay"), (40, "older"), (0, "zero")] {
        let mut m = base_m.clone();
        m.nonce = bad_nonce;
        cases.push(make_case(
            &format!("attack_replay_nonce_{tag}"),
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_REPLAY_NONCE,
            MASK_NONCE,
        ));
    }
    {
        let mut p = base_p.clone();
        p.last_seen_nonce = u64::MAX;
        let mut m = base_m.clone();
        m.nonce = u64::MAX;
        cases.push(make_case(
            "attack_replay_nonce_saturated_u64max",
            m.encode(),
            128,
            p.encode(0xCC),
            0,
            E_ADMIT_REPLAY_NONCE,
            MASK_NONCE,
        ));
    }

    // 14. Attack Class M: Bad policy / unknown flags -> -13
    cases.push(make_case(
        "attack_unknown_flag_bit1",
        base_m.encode(),
        128,
        base_p.encode(0xCC),
        2,
        E_ADMIT_BAD_POLICY,
        MASK_BAD_POLICY,
    ));
    {
        let mut p = base_p.clone();
        p.policy_max_manifest_bytes = 64;
        cases.push(make_case(
            "attack_bad_policy_max_too_small",
            base_m.encode(),
            128,
            p.encode(0xCC),
            0,
            E_ADMIT_BAD_POLICY,
            MASK_BAD_POLICY,
        ));
    }
    {
        let mut p = base_p.clone();
        p.policy_max_manifest_bytes = 4097;
        cases.push(make_case(
            "attack_bad_policy_max_too_large",
            base_m.encode(),
            128,
            p.encode(0xCC),
            0,
            E_ADMIT_BAD_POLICY,
            MASK_BAD_POLICY,
        ));
    }
    {
        let mut p = base_p.clone();
        p.reserved_policy_flags = 1;
        cases.push(make_case(
            "attack_bad_policy_reserved_nonzero",
            base_m.encode(),
            128,
            p.encode(0xCC),
            0,
            E_ADMIT_BAD_POLICY,
            MASK_BAD_POLICY,
        ));
    }

    // 15. Attack Class N: Compound multi-violation attack verifying simultaneous failed_check_mask!
    {
        let mut m = base_m.clone();
        m.artifact_blake3[19] ^= 0x40;
        m.req_rights |= CAP_NET_RAW;
        m.req_fuel = base_p.max_fuel + 999;
        m.required_isa |= ISA_AVX512F;
        m.nonce = 41;
        cases.push(make_case(
            "attack_compound_digest_cap_fuel_isa_nonce",
            m.encode(),
            128,
            base_p.encode(0xCC),
            0,
            E_ADMIT_DIGEST_MISMATCH,
            MASK_DIGEST | MASK_CAP | MASK_FUEL | MASK_ISA | MASK_NONCE,
        ));
    }

    cases
}

struct CompiledArtifacts {
    ssa_blake3: String,
    superopt_bin_path: PathBuf,
    superopt_text_bytes: usize,
    regalloc_bin_path: PathBuf,
    regalloc_text_bytes: usize,
    wasm_path: PathBuf,
    wasm_bytes: Vec<u8>,
    wasm_blake3: String,
}

fn compile_nssa_to_x86_and_wasm(root: &Path, out_dir: &Path) -> CompiledArtifacts {
    let nssa_path = root.join("kernels/gatekeeper/agent_eval_admit.nssa");
    assert!(
        nssa_path.is_file(),
        "missing canonical gatekeeper kernel: {}",
        nssa_path.display()
    );

    let root_manifest = root.join("Cargo.toml");
    let superopt_bin_path = out_dir.join("agent_eval_admit_superopt.bin");
    let superopt_elf_path = out_dir.join("agent_eval_admit_superopt.so");
    let regalloc_bin_path = out_dir.join("agent_eval_admit_regalloc.bin");
    let regalloc_elf_path = out_dir.join("agent_eval_admit_regalloc.so");

    // 1. Compile native x86-64 via `noble-lower compile-store-world-superopt`
    let mut cmd_super = Command::new("cargo");
    cmd_super
        .arg("--offline")
        .arg("run")
        .arg("--manifest-path")
        .arg(&root_manifest)
        .args(["-p", "noble-lower", "--bin", "noble-lower", "--"])
        .arg("compile-store-world-superopt")
        .arg("--ssa")
        .arg(&nssa_path)
        .arg("--out-bin")
        .arg(&superopt_bin_path)
        .arg("--out-elf")
        .arg(&superopt_elf_path);
    let out_super = cmd_super
        .output()
        .expect("invoke noble-lower compile-store-world-superopt");
    assert!(
        out_super.status.success(),
        "noble-lower compile-store-world-superopt failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out_super.stdout),
        String::from_utf8_lossy(&out_super.stderr)
    );
    let super_json: serde_json::Value =
        serde_json::from_slice(&out_super.stdout).expect("parse superopt json");
    let ssa_blake3 = super_json["ssa_blake3"]
        .as_str()
        .expect("ssa_blake3")
        .to_string();
    let superopt_text_bytes =
        usize::try_from(super_json["text_bytes"].as_u64().expect("text_bytes")).expect("usize");
    assert_eq!(
        fs::read(&superopt_bin_path).expect("read superopt bin").len(),
        superopt_text_bytes
    );

    // 2. Compile native x86-64 via `noble-lower compile-store-world-regalloc`
    let mut cmd_reg = Command::new("cargo");
    cmd_reg
        .arg("--offline")
        .arg("run")
        .arg("--manifest-path")
        .arg(&root_manifest)
        .args(["-p", "noble-lower", "--bin", "noble-lower", "--"])
        .arg("compile-store-world-regalloc")
        .arg("--ssa")
        .arg(&nssa_path)
        .arg("--out-bin")
        .arg(&regalloc_bin_path)
        .arg("--out-elf")
        .arg(&regalloc_elf_path);
    let out_reg = cmd_reg
        .output()
        .expect("invoke noble-lower compile-store-world-regalloc");
    assert!(
        out_reg.status.success(),
        "noble-lower compile-store-world-regalloc failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out_reg.stdout),
        String::from_utf8_lossy(&out_reg.stderr)
    );
    let reg_json: serde_json::Value =
        serde_json::from_slice(&out_reg.stdout).expect("parse regalloc json");
    assert_eq!(
        reg_json["ssa_blake3"].as_str().expect("reg ssa_blake3"),
        ssa_blake3
    );
    let regalloc_text_bytes =
        usize::try_from(reg_json["regalloc_text_len"].as_u64().expect("regalloc_text_len"))
            .expect("usize");
    assert_eq!(
        fs::read(&regalloc_bin_path).expect("read regalloc bin").len(),
        regalloc_text_bytes
    );

    // 3. Compile the exact same `.nssa` source to `wasm32` using canonical `noble_lower::wasm_emit`
    let driver_dir = out_dir.join("wasm_emit_driver");
    let driver_src_dir = driver_dir.join("src");
    fs::create_dir_all(&driver_src_dir).expect("create wasm_emit_driver/src");
    let noble_lower_path = root.join("crates/noble-lower");
    let driver_toml = format!(
        "[workspace]\n\n[package]\nname = \"noble-wasm-emit-driver\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nnoble-lower = {{ path = {:?} }}\n",
        noble_lower_path.display().to_string()
    );
    fs::write(driver_dir.join("Cargo.toml"), driver_toml).expect("write driver Cargo.toml");
    fs::copy(root.join("Cargo.lock"), driver_dir.join("Cargo.lock"))
        .expect("copy Cargo.lock for offline driver");

    let driver_main = r#"#![forbid(unsafe_code)]
use std::env;
use std::fs;
use noble_lower::wasm_emit::{
    lower_store_world_source_to_wasm, validate_wasm_module_bytes, WasmEmitOptions,
    WasmImportPolicy,
};

fn main() {
    let args: Vec<String> = env::args().collect();
    assert_eq!(args.len(), 3, "usage: driver <in.nssa> <out.wasm>");
    let src = fs::read_to_string(&args[1]).expect("read .nssa");
    let opts = WasmEmitOptions::defined_memory(1, Some(4)).expect("defined memory opts");
    let art = lower_store_world_source_to_wasm(&src, &opts).expect("lower .nssa to wasm32");
    validate_wasm_module_bytes(&art.wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("validate emitted wasm32 module under deny_all import policy");
    fs::write(&args[2], &art.wasm_bytes).expect("write .wasm");
    println!(
        "{{\"fn_name\":\"{}\",\"ssa_blake3\":\"{}\",\"wasm_bytes\":{},\"wasm_raw_blake3\":\"{}\",\"wasm_artifact_blake3\":\"{}\",\"tier\":\"{}\",\"host_jit_outside_tcb\":{}}}",
        art.metadata.fn_name,
        art.metadata.ssa_blake3,
        art.wasm_bytes.len(),
        art.metadata.wasm_raw_blake3,
        art.metadata.wasm_artifact_blake3,
        art.metadata.verification_tier.canonical_name(),
        art.metadata.host_wasm_jit_outside_lean_tcb,
    );
}
"#;
    fs::write(driver_src_dir.join("main.rs"), driver_main).expect("write driver main.rs");

    let wasm_path = out_dir.join("agent_eval_admit.wasm");
    let mut cmd_wasm = Command::new("cargo");
    cmd_wasm
        .arg("--offline")
        .arg("run")
        .arg("--manifest-path")
        .arg(driver_dir.join("Cargo.toml"))
        .arg("--")
        .arg(&nssa_path)
        .arg(&wasm_path);
    let out_wasm = cmd_wasm.output().expect("compile .nssa to wasm32");
    assert!(
        out_wasm.status.success(),
        "wasm_emit driver failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out_wasm.stdout),
        String::from_utf8_lossy(&out_wasm.stderr)
    );
    let wasm_json: serde_json::Value =
        serde_json::from_slice(&out_wasm.stdout).expect("parse wasm_emit json");
    assert_eq!(
        wasm_json["ssa_blake3"].as_str().expect("wasm ssa_blake3"),
        ssa_blake3,
        "x86-64 and wasm32 must compile from the EXACT same alpha-canonical ssa_blake3"
    );
    assert_eq!(
        wasm_json["tier"].as_str().expect("tier"),
        "T2_PORTABLE_BYTECODE"
    );
    assert_eq!(
        wasm_json["host_jit_outside_tcb"].as_bool().expect("host_jit_outside_tcb"),
        true
    );

    let wasm_bytes = fs::read(&wasm_path).expect("read agent_eval_admit.wasm");
    assert_eq!(&wasm_bytes[0..4], b"\x00asm");
    let wasm_blake3 = wasm_json["wasm_raw_blake3"]
        .as_str()
        .expect("wasm_raw_blake3")
        .to_string();

    CompiledArtifacts {
        ssa_blake3,
        superopt_bin_path,
        superopt_text_bytes,
        regalloc_bin_path,
        regalloc_text_bytes,
        wasm_path,
        wasm_bytes,
        wasm_blake3,
    }
}

fn verify_wasm32_parity_under_bun(
    wasm_path: &Path,
    cases: &[GateTestCase],
    out_dir: &Path,
) {
    let bun = resolve_bun_bin();
    let req_cases: Vec<serde_json::Value> = cases
        .iter()
        .map(|c| {
            serde_json::json!({
                "name": c.name,
                "manifest_hex": hex_encode(&c.manifest),
                "manifest_len_arg": c.manifest_len_arg.to_string(),
                "policy_hex": hex_encode(&c.policy_in),
                "flags": c.flags.to_string(),
            })
        })
        .collect();

    // Also include a stateful 5-step monotonic nonce sequence in Bun linear memory.
    let digest = *blake3::hash(b"noble-agent-eval-stream/v1").as_bytes();
    let mut stream_pol = PolicySpec::valid_default(digest);
    stream_pol.last_seen_nonce = 10;
    let stream_nonces: [u64; 5] = [11, 12, 1000, 1000, 11];
    let mut stream_ref_pol = stream_pol.encode(0xCC);
    let mut stream_steps_json = Vec::new();
    let mut stream_expected_rcs = Vec::new();
    let mut stream_expected_pols = Vec::new();
    for &n in &stream_nonces {
        let mut m = ManifestSpec::valid_default(digest);
        m.nonce = n;
        let bytes = m.encode();
        let rc = reference_agent_eval_admit(&bytes, &mut stream_ref_pol, 128, 0);
        stream_expected_rcs.push(rc);
        stream_expected_pols.push(stream_ref_pol);
        stream_steps_json.push(serde_json::json!({
            "manifest_hex": hex_encode(&bytes),
            "manifest_len_arg": "128",
            "flags": "0",
        }));
    }
    assert_eq!(
        stream_expected_rcs,
        vec![
            ADMIT_ALLOW,
            ADMIT_ALLOW,
            ADMIT_ALLOW,
            E_ADMIT_REPLAY_NONCE,
            E_ADMIT_REPLAY_NONCE
        ]
    );

    let payload_path = out_dir.join("wasm_parity_req.json");
    let payload = serde_json::json!({
        "wasm_path": wasm_path.display().to_string(),
        "cases": req_cases,
        "stream_init_policy_hex": hex_encode(&stream_pol.encode(0xCC)),
        "stream_steps": stream_steps_json,
    });
    fs::write(&payload_path, serde_json::to_vec(&payload).expect("serialize wasm req"))
        .expect("write wasm_parity_req.json");

    let bun_script = r#"
import fs from 'node:fs';
const req = JSON.parse(fs.readFileSync(process.argv[1], 'utf8'));
const wasmBytes = new Uint8Array(fs.readFileSync(req.wasm_path));
if (!WebAssembly.validate(wasmBytes)) {
  throw new Error('WebAssembly.validate returned false');
}
const mod = new WebAssembly.Module(wasmBytes);
const exportsList = WebAssembly.Module.exports(mod).map((e) => e.name);
const inst = new WebAssembly.Instance(mod, {});
const mem = inst.exports.memory;
const fn = inst.exports.agent_eval_admit;
if (typeof fn !== 'function') {
  throw new Error('missing export agent_eval_admit');
}
const u8 = new Uint8Array(mem.buffer);

function writeHex(base, hex) {
  const n = hex.length / 2;
  for (let i = 0; i < n; i++) {
    u8[base + i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return n;
}
function readHex(base, len) {
  let out = '';
  for (let i = 0; i < len; i++) {
    out += u8[base + i].toString(16).padStart(2, '0');
  }
  return out;
}

const MANIFEST_OFF = 0x1000;
const POLICY_OFF = 0x3000;

const results = [];
for (const c of req.cases) {
  u8.fill(0xEE, MANIFEST_OFF, MANIFEST_OFF + 4096);
  const mBytes = writeHex(MANIFEST_OFF, c.manifest_hex);
  const beforeHex = readHex(MANIFEST_OFF, mBytes);
  writeHex(POLICY_OFF, c.policy_hex);
  const rc = fn(
    BigInt(MANIFEST_OFF),
    BigInt(POLICY_OFF),
    BigInt.asIntN(64, BigInt(c.manifest_len_arg)),
    BigInt.asIntN(64, BigInt(c.flags)),
  );
  const afterHex = readHex(MANIFEST_OFF, mBytes);
  if (beforeHex !== afterHex) {
    throw new Error('wasm32 mutated read-only manifest in case ' + c.name);
  }
  results.push({
    name: c.name,
    rc: rc.toString(),
    policy_out_hex: readHex(POLICY_OFF, 128),
  });
}

// Stateful monotonic nonce stream
writeHex(POLICY_OFF, req.stream_init_policy_hex);
const streamResults = [];
for (const s of req.stream_steps) {
  writeHex(MANIFEST_OFF, s.manifest_hex);
  const rc = fn(
    BigInt(MANIFEST_OFF),
    BigInt(POLICY_OFF),
    BigInt.asIntN(64, BigInt(s.manifest_len_arg)),
    BigInt.asIntN(64, BigInt(s.flags)),
  );
  streamResults.push({
    rc: rc.toString(),
    policy_out_hex: readHex(POLICY_OFF, 128),
  });
}

console.log(JSON.stringify({ exports: exportsList, results, stream_results: streamResults }));
"#;

    let out = Command::new(&bun)
        .arg("-e")
        .arg(bun_script)
        .arg(&payload_path)
        .output()
        .expect("run Bun wasm32 parity harness");
    assert!(
        out.status.success(),
        "Bun wasm32 harness failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let parsed: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse Bun parity json");
    let results = parsed["results"].as_array().expect("results array");
    assert_eq!(results.len(), cases.len(), "wasm32 result count mismatch");

    for (c, r) in cases.iter().zip(results.iter()) {
        let wasm_rc: i64 = r["rc"].as_str().expect("rc str").parse().expect("i64 rc");
        let wasm_pol = hex_decode(r["policy_out_hex"].as_str().expect("policy_out_hex"));
        assert_eq!(
            wasm_rc, c.expected_rc,
            "wasm32 vs Rust return code divergence on `{}`",
            c.name
        );
        assert_eq!(
            wasm_pol.as_slice(),
            c.expected_policy_out.as_slice(),
            "wasm32 vs Rust 128-byte policy/audit output divergence on `{}`",
            c.name
        );
        assert_eq!(
            read_u64_le(&wasm_pol, 104),
            c.expected_mask,
            "wasm32 audit failed_check_mask mismatch on `{}`",
            c.name
        );
    }

    let stream_results = parsed["stream_results"]
        .as_array()
        .expect("stream_results array");
    assert_eq!(stream_results.len(), stream_expected_rcs.len());
    for (idx, r) in stream_results.iter().enumerate() {
        let rc: i64 = r["rc"].as_str().expect("rc").parse().expect("i64");
        let pol = hex_decode(r["policy_out_hex"].as_str().expect("pol"));
        assert_eq!(rc, stream_expected_rcs[idx], "wasm32 stream step {idx} rc");
        assert_eq!(
            pol.as_slice(),
            stream_expected_pols[idx].as_slice(),
            "wasm32 stream step {idx} policy"
        );
    }
}

struct Zen5HardwareMetrics {
    prot_none_calls: u64,
    superopt_ns_per_call: f64,
    regalloc_ns_per_call: f64,
    pinned_cpu: i32,
}

fn verify_native_x86_prot_none_and_latency(
    art: &CompiledArtifacts,
    cases: &[GateTestCase],
    out_dir: &Path,
) -> Zen5HardwareMetrics {
    // Serialize deterministic corpus for the C hardware harness
    let vec_path = out_dir.join("x86_parity_cases.bin");
    let mut vec_buf = Vec::new();
    vec_buf.extend_from_slice(&(cases.len() as u32).to_le_bytes());
    for c in cases {
        vec_buf.extend_from_slice(&(c.manifest.len() as u32).to_le_bytes());
        vec_buf.extend_from_slice(&c.manifest_len_arg.to_le_bytes());
        vec_buf.extend_from_slice(&c.flags.to_le_bytes());
        vec_buf.extend_from_slice(&c.expected_rc.to_le_bytes());
        vec_buf.extend_from_slice(&c.policy_in);
        vec_buf.extend_from_slice(&c.expected_policy_out);
        vec_buf.extend_from_slice(&c.manifest);
    }
    fs::write(&vec_path, &vec_buf).expect("write x86_parity_cases.bin");

    let harness_c = r#"
#define _GNU_SOURCE
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef int64_t (*admit_fn_t)(const uint8_t*, uint8_t*, uint64_t, uint64_t);

static const uint64_t MANIFEST_MAGIC = 0x4D4441454C424F4EULL;

static uint32_t rd32(const uint8_t* p, size_t off) {
    uint32_t v = 0;
    memcpy(&v, p + off, 4);
    return v;
}

static uint64_t rd64(const uint8_t* p, size_t off) {
    uint64_t v = 0;
    memcpy(&v, p + off, 8);
    return v;
}

static void wr64(uint8_t* p, size_t off, uint64_t v) {
    memcpy(p + off, &v, 8);
}

static int64_t ref_admit(const uint8_t* manifest, uint8_t* policy, uint64_t mlen, uint64_t flags) {
    uint64_t policy_max_len = rd64(policy, 72);
    uint64_t policy_resv = rd64(policy, 80);
    uint64_t last_nonce = rd64(policy, 88);

    int64_t decision = -13;
    uint64_t fail_mask = 4096ULL;
    uint64_t eff_rights = 0;
    uint64_t out_nonce = last_nonce;

    int policy_bad = ((flags & ~1ULL) != 0) || (policy_max_len < 128ULL) ||
                     (policy_max_len > 4096ULL) || (policy_resv != 0);
    if (!policy_bad) {
        if (mlen < 128ULL) {
            decision = -1;
            fail_mask = 1ULL;
        } else if (mlen > 4096ULL || mlen > policy_max_len) {
            decision = -2;
            fail_mask = 2ULL;
        } else {
            uint64_t magic = rd64(manifest, 0);
            if (magic != MANIFEST_MAGIC) {
                decision = -3;
                fail_mask = 4ULL;
            } else {
                uint32_t ver = rd32(manifest, 8);
                if (ver != 1u) {
                    decision = -4;
                    fail_mask = 8ULL;
                } else {
                    uint32_t hdr_bytes = rd32(manifest, 12);
                    uint64_t decl_total = rd64(manifest, 16);
                    uint64_t resv0 = rd64(manifest, 24);
                    uint64_t trailer_len = rd64(manifest, 112);
                    uint64_t resv1 = rd64(manifest, 120);
                    int framing_bad = (hdr_bytes != 128u) || (decl_total != mlen) ||
                                      (resv0 != 0) || (resv1 != 0) ||
                                      (trailer_len > 3968ULL) ||
                                      ((128ULL + trailer_len) != decl_total);
                    if (framing_bad) {
                        decision = -5;
                        fail_mask = 16ULL;
                    } else {
                        uint64_t diff = 0;
                        for (size_t w = 0; w < 4; w++) {
                            diff |= (rd64(manifest, 32 + w * 8) ^ rd64(policy, w * 8));
                        }
                        uint64_t err_digest = (diff != 0) ? 1ULL : 0ULL;
                        uint64_t req_rights = rd64(manifest, 64);
                        uint64_t grant_rights = rd64(policy, 32);
                        uint64_t err_cap = (req_rights == 0 || (req_rights & ~grant_rights) != 0) ? 1ULL : 0ULL;
                        uint64_t req_stack = rd64(manifest, 72);
                        uint64_t max_stack = rd64(policy, 40);
                        uint64_t err_stack = (req_stack == 0 || req_stack > max_stack) ? 1ULL : 0ULL;
                        uint64_t req_mem = rd64(manifest, 80);
                        uint64_t max_mem = rd64(policy, 48);
                        uint64_t err_mem = (req_mem == 0 || req_mem > max_mem) ? 1ULL : 0ULL;
                        uint64_t req_fuel = rd64(manifest, 88);
                        uint64_t max_fuel = rd64(policy, 56);
                        uint64_t err_fuel = (req_fuel == 0 || req_fuel > max_fuel) ? 1ULL : 0ULL;
                        uint64_t req_isa = rd64(manifest, 96);
                        uint64_t host_isa = rd64(policy, 64);
                        uint64_t err_isa = (req_isa == 0 || (req_isa & ~host_isa) != 0) ? 1ULL : 0ULL;
                        uint64_t nonce = rd64(manifest, 104);
                        uint64_t err_nonce = (nonce <= last_nonce) ? 1ULL : 0ULL;

                        fail_mask = (err_digest << 5) | (err_cap << 6) | (err_stack << 7) |
                                    (err_mem << 8) | (err_fuel << 9) | (err_isa << 10) |
                                    (err_nonce << 11);
                        if (err_digest) decision = -6;
                        else if (err_cap) decision = -7;
                        else if (err_stack) decision = -8;
                        else if (err_mem) decision = -9;
                        else if (err_fuel) decision = -10;
                        else if (err_isa) decision = -11;
                        else if (err_nonce) decision = -12;
                        else {
                            decision = 0;
                            eff_rights = req_rights & grant_rights;
                            out_nonce = nonce;
                            if ((flags & 1ULL) == 0) {
                                wr64(policy, 88, nonce);
                            }
                        }
                    }
                }
            }
        }
    }
    wr64(policy, 96, (uint64_t)decision);
    wr64(policy, 104, fail_mask);
    wr64(policy, 112, eff_rights);
    wr64(policy, 120, out_nonce);
    return decision;
}

static uint8_t* map_rx_code(const char* path) {
    FILE* f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = ((size_t)sz + page - 1) & ~(page - 1);
    if (map_sz == 0) map_sz = page;
    uint8_t* p = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap code"); exit(2); }
    if ((long)fread(p, 1, (size_t)sz, f) != sz) { perror("fread code"); exit(2); }
    fclose(f);
    if (mprotect(p, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    return p;
}

static uint8_t* alloc_guarded_page(size_t data_sz) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t* raw = mmap(NULL, page + data_sz + page, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap guard"); exit(2); }
    if (mprotect(raw, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(raw + page + data_sz, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    return raw + page;
}

/* Pre-poison 2 KiB of the callee stack area with 0xA5A5A5A5DEADBEEF before each call. */
__attribute__((noinline))
static void poison_callee_stack(void) {
    volatile uint64_t dirty[256];
    for (int i = 0; i < 256; i++) {
        dirty[i] = 0xA5A5A5A5DEADBEEFULL;
    }
    __asm__ volatile("" : : "r"(dirty) : "memory");
}

/* System V AMD64 checked trampoline: poisons callee stack, checks caller stack sentinels
 * and all 6 callee-saved GPRs (rbx, rbp, r12, r13, r14, r15) for bit-exact preservation. */
__attribute__((noinline))
static int64_t call_nssa_checked(
    admit_fn_t fn, const uint8_t* a0, uint8_t* a1, uint64_t a2, uint64_t a3, int* abi_err
) {
    volatile uint64_t sentinel[64];
    for (int i = 0; i < 64; i++) sentinel[i] = 0xA5A5A5A5DEADBEEFULL;
    uint64_t pre[6], post[6];
    poison_callee_stack();
    __asm__ volatile (
        "movq %%rbx, 0(%[pre])\n\t"
        "movq %%rbp, 8(%[pre])\n\t"
        "movq %%r12, 16(%[pre])\n\t"
        "movq %%r13, 24(%[pre])\n\t"
        "movq %%r14, 32(%[pre])\n\t"
        "movq %%r15, 40(%[pre])\n\t"
        : : [pre] "r"(pre) : "memory"
    );
    int64_t ret = fn(a0, a1, a2, a3);
    __asm__ volatile (
        "movq %%rbx, 0(%[post])\n\t"
        "movq %%rbp, 8(%[post])\n\t"
        "movq %%r12, 16(%[post])\n\t"
        "movq %%r13, 24(%[post])\n\t"
        "movq %%r14, 32(%[post])\n\t"
        "movq %%r15, 40(%[post])\n\t"
        : : [post] "r"(post) : "memory"
    );
    for (int i = 0; i < 6; i++) {
        if (pre[i] != post[i]) *abi_err = 1;
    }
    for (int i = 0; i < 64; i++) {
        if (sentinel[i] != 0xA5A5A5A5DEADBEEFULL) *abi_err = 2;
    }
    return ret;
}

static uint64_t xorshift64(uint64_t* state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static double bench_ns_per_call(admit_fn_t fn, const uint8_t* manifest, uint8_t* policy) {
    volatile int64_t sink = 0;
    for (int i = 0; i < 10000; i++) {
        sink ^= fn(manifest, policy, 128ULL, 1ULL);
    }
    struct timespec t0, t1;
    const uint64_t ITERS = 200000ULL;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t0);
    for (uint64_t i = 0; i < ITERS; i++) {
        sink ^= fn(manifest, policy, 128ULL, 1ULL);
    }
    clock_gettime(CLOCK_MONOTONIC_RAW, &t1);
    if (sink != 0) {
        fprintf(stderr, "benchmark unexpected non-zero decision sink=%lld\n", (long long)sink);
        exit(3);
    }
    double elapsed_ns = (double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec);
    return elapsed_ns / (double)ITERS;
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    admit_fn_t fn_super = (admit_fn_t)map_rx_code(argv[1]);
    admit_fn_t fn_reg   = (admit_fn_t)map_rx_code(argv[2]);

    FILE* f = fopen(argv[3], "rb");
    if (!f) { perror(argv[3]); return 2; }
    fseek(f, 0, SEEK_END);
    long flen = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t* vbuf = malloc((size_t)flen);
    if (!vbuf || (long)fread(vbuf, 1, (size_t)flen, f) != flen) return 2;
    fclose(f);

    uint8_t* in_base  = alloc_guarded_page(4096);
    uint8_t* pol_base = alloc_guarded_page(4096);

    uint32_t count = 0;
    memcpy(&count, vbuf, 4);

    uint64_t total_calls = 0;
    uint64_t mismatches = 0;
    uint64_t abi_errs = 0;
    uint64_t mut_errs = 0;

    /* Pass 1: 100% bit-exact parity across all Rust-generated deterministic corpus cases on BOTH
     * superopt and regalloc, alternating LO and HI PROT_NONE guard-page placement. */
    admit_fn_t fns[2] = { fn_super, fn_reg };
    for (int fi = 0; fi < 2; fi++) {
        for (int align_hi = 0; align_hi < 2; align_hi++) {
            size_t pos = 4;
            for (uint32_t idx = 0; idx < count; idx++) {
                uint32_t m_slice_len = rd32(vbuf, pos); pos += 4;
                uint64_t m_len_arg   = rd64(vbuf, pos); pos += 8;
                uint64_t flags       = rd64(vbuf, pos); pos += 8;
                int64_t  exp_rc      = (int64_t)rd64(vbuf, pos); pos += 8;
                const uint8_t* pol_in  = vbuf + pos; pos += 128;
                const uint8_t* pol_exp = vbuf + pos; pos += 128;
                const uint8_t* m_data  = vbuf + pos; pos += m_slice_len;

                uint8_t* m_ptr = align_hi ? (in_base + 4096 - m_slice_len) : in_base;
                uint8_t* p_ptr = align_hi ? (pol_base + 4096 - 128) : pol_base;
                if (m_slice_len > 0) memcpy(m_ptr, m_data, m_slice_len);
                memcpy(p_ptr, pol_in, 128);

                int abi_err = 0;
                int64_t rc = call_nssa_checked(fns[fi], m_ptr, p_ptr, m_len_arg, flags, &abi_err);
                total_calls++;
                if (abi_err != 0) abi_errs++;
                if (rc != exp_rc || memcmp(p_ptr, pol_exp, 128) != 0) {
                    fprintf(stderr, "CORPUS MISMATCH fn=%d align_hi=%d idx=%u rc=%lld exp=%lld\n",
                            fi, align_hi, idx, (long long)rc, (long long)exp_rc);
                    mismatches++;
                }
                if (m_slice_len > 0 && memcmp(m_ptr, m_data, m_slice_len) != 0) {
                    mut_errs++;
                }
            }
        }
    }

    /* Pass 2: 6,000 randomized live Zen 5 PROT_NONE + poisoned-stack fuzz calls (3,000 superopt +
     * 3,000 regalloc) covering valid, truncated, oversized, framing, 1-bit digest, cap, stack,
     * memory, fuel, ISA, replay nonce, and compound mutations! */
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    uint8_t m_work[4096];
    uint8_t p_work[128];
    uint8_t p_ref[128];

    for (uint32_t iter = 0; iter < 6000; iter++) {
        admit_fn_t fn = (iter < 3000) ? fn_super : fn_reg;
        memset(m_work, 0, sizeof(m_work));
        uint64_t r0 = xorshift64(&rng);
        uint64_t r1 = xorshift64(&rng);
        uint64_t r2 = xorshift64(&rng);
        uint64_t r3 = xorshift64(&rng);

        /* Construct a valid baseline manifest + policy, then apply structured adversarial mutation */
        uint64_t trailer = (r0 & 3ULL) ? 0ULL : ((r1 % 3969ULL));
        uint64_t total_len = 128ULL + trailer;
        wr64(m_work, 0, MANIFEST_MAGIC);
        uint32_t v1 = 1u, h128 = 128u;
        memcpy(m_work + 8, &v1, 4);
        memcpy(m_work + 12, &h128, 4);
        wr64(m_work, 16, total_len);
        wr64(m_work, 24, 0ULL);
        wr64(m_work, 32, r0); wr64(m_work, 40, r1); wr64(m_work, 48, r2); wr64(m_work, 56, r3);
        uint64_t grant = (r0 | 1ULL);
        uint64_t req_r = (r1 & grant) | 1ULL;
        uint64_t max_stk = 1024ULL + (r2 & 0xFFFFULL);
        uint64_t max_mem = 4096ULL + (r3 & 0xFFFFFULL);
        uint64_t max_fuel = 10000ULL + (r0 & 0xFFFFFULL);
        uint64_t host_isa = (r1 | 1ULL);
        uint64_t req_isa = (r2 & host_isa) | 1ULL;
        uint64_t last_nonce = r3 >> 1;
        uint64_t nonce = last_nonce + 1ULL + (r0 & 0xFFULL);

        wr64(m_work, 64, req_r);
        wr64(m_work, 72, 1ULL + (r0 % max_stk));
        wr64(m_work, 80, 1ULL + (r1 % max_mem));
        wr64(m_work, 88, 1ULL + (r2 % max_fuel));
        wr64(m_work, 96, req_isa);
        wr64(m_work, 104, nonce);
        wr64(m_work, 112, trailer);
        wr64(m_work, 120, 0ULL);

        memset(p_work, (iter & 1u) ? 0xCC : 0x5A, 128);
        wr64(p_work, 0, r0); wr64(p_work, 8, r1); wr64(p_work, 16, r2); wr64(p_work, 24, r3);
        wr64(p_work, 32, grant);
        wr64(p_work, 40, max_stk);
        wr64(p_work, 48, max_mem);
        wr64(p_work, 56, max_fuel);
        wr64(p_work, 64, host_isa);
        wr64(p_work, 72, 4096ULL);
        wr64(p_work, 80, 0ULL);
        wr64(p_work, 88, last_nonce);

        uint64_t mlen_arg = total_len;
        size_t copy_len = (size_t)total_len;
        uint64_t flags = (r2 & 1ULL);

        uint32_t mut = iter % 15u;
        switch (mut) {
            case 0: break; /* pure valid */
            case 1: mlen_arg = r0 % 128ULL; copy_len = (size_t)mlen_arg; break; /* truncated */
            case 2: mlen_arg = 4097ULL + (r0 & 0xFFFULL); copy_len = 128; break; /* oversized */
            case 3: wr64(m_work, 0, MANIFEST_MAGIC ^ (1ULL << (r0 & 63u))); break; /* bad magic */
            case 4: { uint32_t bv = (r0 & 1u) ? 0u : 2u; memcpy(m_work + 8, &bv, 4); break; }
            case 5: wr64(m_work, 112, UINT64_MAX - 127ULL + total_len); break; /* wrap trailer */
            case 6: m_work[32 + (r0 & 31u)] ^= (uint8_t)(1u << (r1 & 7u)); break; /* 1-bit digest */
            case 7: wr64(p_work, 32, grant & ~(1ULL << 5)); wr64(m_work, 64, req_r | (1ULL << 5)); break;
            case 8: wr64(m_work, 72, max_stk + 1ULL); break; /* stack exceeded */
            case 9: wr64(m_work, 80, max_mem + 1ULL); break; /* mem exceeded */
            case 10: wr64(m_work, 88, max_fuel + 1ULL); break; /* fuel bomb */
            case 11: wr64(p_work, 64, host_isa & ~(1ULL << 3)); wr64(m_work, 96, req_isa | (1ULL << 3)); break;
            case 12: wr64(m_work, 104, last_nonce - (r0 & 1ULL)); break; /* replay nonce */
            case 13: flags = 2ULL | (r0 & 0xFFULL); break; /* bad flags */
            case 14: /* compound */
                m_work[32 + (r0 & 31u)] ^= 0x80u;
                wr64(m_work, 88, max_fuel + 7ULL);
                wr64(m_work, 104, last_nonce);
                break;
        }

        memcpy(p_ref, p_work, 128);
        int64_t ref_rc = ref_admit(m_work, p_ref, mlen_arg, flags);

        uint8_t* m_ptr = (iter & 1u) ? (in_base + 4096 - copy_len) : in_base;
        uint8_t* p_ptr = (iter & 1u) ? (pol_base + 4096 - 128) : pol_base;
        if (copy_len > 0) memcpy(m_ptr, m_work, copy_len);
        memcpy(p_ptr, p_work, 128);

        int abi_err = 0;
        int64_t got_rc = call_nssa_checked(fn, m_ptr, p_ptr, mlen_arg, flags, &abi_err);
        total_calls++;
        if (abi_err != 0) abi_errs++;
        if (got_rc != ref_rc || memcmp(p_ptr, p_ref, 128) != 0) {
            fprintf(stderr, "FUZZ MISMATCH iter=%u mut=%u got=%lld ref=%lld\n",
                    iter, mut, (long long)got_rc, (long long)ref_rc);
            mismatches++;
        }
        if (copy_len > 0 && memcmp(m_ptr, m_work, copy_len) != 0) {
            mut_errs++;
        }
    }

    /* Pass 3: Pin to CPU 2 (equivalent to taskset -c 2) and measure hot valid admission latency */
    int pinned_cpu = -1;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(2, &set);
    if (sched_setaffinity(0, sizeof(set), &set) == 0) {
        pinned_cpu = 2;
    }

    /* Use first corpus case (valid_exact_128b) for hot latency measurement */
    size_t pos = 4;
    uint32_t m0_len = rd32(vbuf, pos); pos += 4;
    pos += 24; /* m_len_arg, flags, exp_rc */
    const uint8_t* p0_in = vbuf + pos; pos += 256;
    const uint8_t* m0_data = vbuf + pos;
    memcpy(in_base, m0_data, m0_len);
    memcpy(pol_base, p0_in, 128);

    double super_ns = bench_ns_per_call(fn_super, in_base, pol_base);
    double reg_ns   = bench_ns_per_call(fn_reg, in_base, pol_base);

    printf("{\"prot_none_calls\":%llu,\"mismatches\":%llu,\"abi_errs\":%llu,\"mut_errs\":%llu,\"superopt_ns_per_call\":%.3f,\"regalloc_ns_per_call\":%.3f,\"pinned_cpu\":%d}\n",
           (unsigned long long)total_calls,
           (unsigned long long)mismatches,
           (unsigned long long)abi_errs,
           (unsigned long long)mut_errs,
           super_ns,
           reg_ns,
           pinned_cpu);
    free(vbuf);
    return (mismatches == 0 && abi_errs == 0 && mut_errs == 0) ? 0 : 1;
}
"#;

    let harness_c_path = out_dir.join("zen5_self_hosted_gate_harness.c");
    let harness_bin_path = out_dir.join("zen5_self_hosted_gate_harness");
    fs::write(&harness_c_path, harness_c).expect("write zen5 harness C source");

    let clang_bin = resolve_clang_bin();
    let cc_out = Command::new(&clang_bin)
        .args(["-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&harness_c_path)
        .arg("-o")
        .arg(&harness_bin_path)
        .output()
        .expect("compile Zen 5 PROT_NONE C harness");
    assert!(
        cc_out.status.success(),
        "clang failed compiling Zen 5 harness ({clang_bin}):\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&harness_bin_path)
        .arg(&art.superopt_bin_path)
        .arg(&art.regalloc_bin_path)
        .arg(&vec_path)
        .output()
        .expect("execute Zen 5 PROT_NONE hardware harness");
    let stdout = String::from_utf8_lossy(&run_out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&run_out.stderr).into_owned();
    assert!(
        run_out.status.success(),
        "Zen 5 PROT_NONE hardware harness failed!\nstdout: {stdout}\nstderr: {stderr}"
    );

    let parsed: serde_json::Value =
        serde_json::from_str(stdout.trim()).expect("parse Zen 5 harness json");
    let prot_none_calls = parsed["prot_none_calls"].as_u64().expect("prot_none_calls");
    let mismatches = parsed["mismatches"].as_u64().expect("mismatches");
    let abi_errs = parsed["abi_errs"].as_u64().expect("abi_errs");
    let mut_errs = parsed["mut_errs"].as_u64().expect("mut_errs");
    let superopt_ns_per_call = parsed["superopt_ns_per_call"]
        .as_f64()
        .expect("superopt_ns_per_call");
    let regalloc_ns_per_call = parsed["regalloc_ns_per_call"]
        .as_f64()
        .expect("regalloc_ns_per_call");
    let pinned_cpu = i32::try_from(parsed["pinned_cpu"].as_i64().expect("pinned_cpu"))
        .expect("pinned_cpu i32");

    assert!(
        prot_none_calls >= 5_000,
        "expected >= 5,000 live PROT_NONE calls, got {prot_none_calls}"
    );
    assert_eq!(mismatches, 0, "x86-64 hardware mismatches must be 0");
    assert_eq!(abi_errs, 0, "callee-saved / poisoned-stack ABI errors must be 0");
    assert_eq!(mut_errs, 0, "read-only manifest mutations must be 0");
    assert!(
        superopt_ns_per_call < 1_000.0 && regalloc_ns_per_call < 1_000.0,
        "admission latency must be sub-microsecond (< 1000 ns/call): superopt={superopt_ns_per_call:.3}ns regalloc={regalloc_ns_per_call:.3}ns"
    );

    Zen5HardwareMetrics {
        prot_none_calls,
        superopt_ns_per_call,
        regalloc_ns_per_call,
        pinned_cpu,
    }
}

#[test]
fn self_hosted_agent_eval_gate_three_way_parity_and_zen5_prot_none() {
    let root = repo_root();
    let (out_dir, cleanup_out_dir) = artifact_dir();

    // 1. Compile ONE canonical `.nssa` source to BOTH native x86-64 AND wasm32.
    let art = compile_nssa_to_x86_and_wasm(&root, &out_dir);

    // 2. Build deterministic corpus covering valid manifests + all 13 fail-closed attack classes.
    let cases = build_adversarial_and_valid_corpus();
    assert!(cases.len() >= 35, "expected rich adversarial corpus");

    // 3. Verify 100% bit-identical Rust reference == wasm32 `.nssa` under live Bun.
    verify_wasm32_parity_under_bun(&art.wasm_path, &cases, &out_dir);

    // 4. Verify 100% bit-identical Rust reference == native x86-64 `.nssa` (superopt + regalloc)
    //    with >= 5,000 live Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack calls + latency.
    let hw = verify_native_x86_prot_none_and_latency(&art, &cases, &out_dir);

    if cleanup_out_dir {
        let _ = fs::remove_dir_all(&out_dir);
    }

    eprintln!(
        "SELF_HOSTED_GATE_E2E_PASSED ssa_blake3={} x86_superopt_bytes={} x86_regalloc_bytes={} wasm32_bytes={} wasm32_blake3={} corpus_cases={} prot_none_calls={} pinned_cpu={} superopt_ns_per_call={:.3} regalloc_ns_per_call={:.3}",
        art.ssa_blake3,
        art.superopt_text_bytes,
        art.regalloc_text_bytes,
        art.wasm_bytes.len(),
        art.wasm_blake3,
        cases.len(),
        hw.prot_none_calls,
        hw.pinned_cpu,
        hw.superopt_ns_per_call,
        hw.regalloc_ns_per_call,
    );
}
