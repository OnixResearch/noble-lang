#![forbid(unsafe_code)]
//! Deterministic pure-Rust generator for the Canonical Cross-Language `NSTO` v1
//! Conformance Suite (`tests/nsto-conformance-v1/`).
//!
//! Replaces `tests/nsto-conformance-v1/generate_nsto_fixtures.py` and reproduces
//! all 8 binary `.nsto` fixtures (< 16 KiB total) and all 40 conformance vectors
//! (`conformance_vectors.json`) byte-for-byte.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_pcc_elf_core::store_link_core::{
    check_nsto_hotswap_subsumption, NstoEntryRecord, NSTO_A64_BRK0, NSTO_A64_NOP,
    NSTO_DEP_RECORD_BYTES, NSTO_ENTRY_RECORD_BYTES, NSTO_HEADER_BYTES, NSTO_ISA_AARCH64_NEON,
    NSTO_ISA_X86_64_BASELINE, NSTO_MAGIC, NSTO_MAX_DEPS, NSTO_MAX_ENTRIES, NSTO_TRAMPOLINE_STRIDE,
    NSTO_VERSION,
};
use noble_verify_core::{parse_and_verify_nsto, NstoDepRecord};
use serde::Serialize;

use crate::util::{hex_encode, repo_root};

const MAX_TOTAL_FIXTURE_BYTES: usize = 16 * 1024;

// Real executable System V AMD64 machine code (u32(u32, u32) -> u32):
//   add_u32_v1: mov eax, edi; add eax, esi; ret
const X86_ADD_U32_V1: &[u8] = &[0x89, 0xf8, 0x01, 0xf0, 0xc3];
//   add_u32_v2: lea eax, [rdi + rsi]; ret  (distinct encoding, same contract)
const X86_ADD_U32_V2: &[u8] = &[0x8d, 0x04, 0x37, 0xc3];
//   xor_tag_v1: mov eax, edi; xor eax, esi; add eax, 1; ret  -> (a ^ b) + 1
const X86_XOR_TAG_V1: &[u8] = &[0x89, 0xf8, 0x31, 0xf0, 0x83, 0xc0, 0x01, 0xc3];
//   xor_tag_v2: mov eax, edi; xor eax, esi; add eax, 2; ret  -> (a ^ b) + 2
const X86_XOR_TAG_V2: &[u8] = &[0x89, 0xf8, 0x31, 0xf0, 0x83, 0xc0, 0x02, 0xc3];
//   mul_u32:    mov eax, edi; imul eax, esi; ret
const X86_MUL_U32: &[u8] = &[0x89, 0xf8, 0x0f, 0xaf, 0xc6, 0xc3];

// Real AAPCS64 AArch64 machine code (u32(u32, u32) -> u32):
//   add w0, w0, w1; ret
const A64_ADD_U32: &[u8] = &[0x00, 0x00, 0x01, 0x0b, 0xc0, 0x03, 0x5f, 0xd6];
//   eor w0, w0, w1; ret
const A64_XOR_U32: &[u8] = &[0x00, 0x00, 0x01, 0x4a, 0xc0, 0x03, 0x5f, 0xd6];

struct FixtureEntrySpec<'a> {
    contract_id: [u8; 32],
    body: &'a [u8],
    stack_bound_bytes: u32,
    cap_mask: u64,
    pre_gap: &'a [u8],
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum NstoMutation {
    Truncate { len: usize },
    XorByte { offset: usize, mask: u8 },
    OverwriteHex { offset: usize, bytes_hex: String },
    AppendHex { bytes_hex: String },
}

#[derive(Serialize)]
struct NstoVectorDoc {
    id: &'static str,
    category: &'static str,
    operation: &'static str,
    description: &'static str,
    nsto_file: &'static str,
    base_nsto_file: Option<&'static str>,
    mutation: Option<NstoMutation>,
    expected_artifact_blake3: Option<String>,
    expected_code_blake3: Option<String>,
    expected_isa_wire_id: Option<u32>,
    expected_entry_count: Option<u32>,
    expected_dep_count: Option<u32>,
    expected_accept: bool,
    expected_error_code: Option<&'static str>,
    applicable_verifiers: Vec<&'static str>,
    verifier_divergences: BTreeMap<String, String>,
}

#[derive(Serialize)]
struct NstoSuiteDoc {
    schema: &'static str,
    scope_card_boundary: &'static str,
    verifiers: Vec<&'static str>,
    fixtures_total_bytes: usize,
    known_divergences: Vec<String>,
    vectors: Vec<NstoVectorDoc>,
}

/// Complete in-memory generated output for `tests/nsto-conformance-v1/`.
pub struct GeneratedNstoSuite {
    pub fixtures: Vec<(String, Vec<u8>)>,
    pub vectors_json: String,
    pub vector_count: usize,
    pub positive_count: usize,
    pub negative_count: usize,
    pub total_fixture_bytes: usize,
}

fn usage() -> &'static str {
    "\
Usage: cargo xtask generate-nsto-fixtures [--check] [--out-dir <path>]

Deterministic pure-Rust generator for tests/nsto-conformance-v1/:
  --check           Verify generated artifacts match on-disk files byte-for-byte (no writes)
  --out-dir <path>  Target suite directory (default: tests/nsto-conformance-v1)
  -h, --help        Show this help message
"
}

fn tag_hash(label: &str) -> [u8; 32] {
    let input = format!("noble-nsto-conformance-v1/{label}");
    *blake3::hash(input.as_bytes()).as_bytes()
}

fn align_up_16(v: usize) -> usize {
    (v + 15) & !15
}

/// Raw `NSTO` v1 binary builder preserving explicit `pre_gap` and `tail_pad` bytes
/// (including intentionally invalid boundary fixtures for negative conformance controls).
fn build_raw_nsto_bytes(
    isa_wire_id: u32,
    entries: &[FixtureEntrySpec<'_>],
    deps: &[NstoDepRecord],
    tail_pad: &[u8],
) -> Result<Vec<u8>, String> {
    if isa_wire_id != NSTO_ISA_X86_64_BASELINE && isa_wire_id != NSTO_ISA_AARCH64_NEON {
        return Err(format!("unsupported isa_wire_id {isa_wire_id}"));
    }
    if entries.is_empty() || entries.len() > NSTO_MAX_ENTRIES as usize {
        return Err(format!("invalid entry_count {}", entries.len()));
    }
    if deps.len() > NSTO_MAX_DEPS as usize {
        return Err(format!("invalid dep_count {}", deps.len()));
    }

    let a64_brk0 = NSTO_A64_BRK0.to_le_bytes();
    let tramp_len = entries.len() * NSTO_TRAMPOLINE_STRIDE as usize;
    let mut body_buf = Vec::new();
    let mut body_offsets = Vec::with_capacity(entries.len());

    for e in entries {
        body_buf.extend_from_slice(e.pre_gap);
        body_offsets.push(tramp_len + body_buf.len());
        body_buf.extend_from_slice(e.body);
    }
    body_buf.extend_from_slice(tail_pad);

    let mut tramp_buf = Vec::with_capacity(tramp_len);
    for (idx, &body_off) in body_offsets.iter().enumerate() {
        let slot_off = idx * NSTO_TRAMPOLINE_STRIDE as usize;
        if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
            let rel32 = i32::try_from(
                (body_off as i64)
                    .checked_sub((slot_off as i64) + 5)
                    .ok_or_else(|| "x86 rel32 underflow".to_string())?,
            )
            .map_err(|_| "x86 rel32 overflow".to_string())?;
            tramp_buf.push(0xE9);
            tramp_buf.extend_from_slice(&rel32.to_le_bytes());
            tramp_buf.extend_from_slice(&[0xCC, 0xCC, 0xCC]);
        } else {
            let delta = body_off
                .checked_sub(slot_off)
                .ok_or_else(|| "aarch64 trampoline delta underflow".to_string())?;
            if delta == 0 || delta % 4 != 0 {
                return Err(format!("aarch64 trampoline delta {delta} unaligned"));
            }
            let insn = 0x1400_0000u32 | ((delta as u32) >> 2);
            tramp_buf.extend_from_slice(&insn.to_le_bytes());
            tramp_buf.extend_from_slice(&a64_brk0);
        }
    }

    let mut rx_code = Vec::with_capacity(tramp_buf.len() + body_buf.len());
    rx_code.extend_from_slice(&tramp_buf);
    rx_code.extend_from_slice(&body_buf);

    let table_end = NSTO_HEADER_BYTES
        + deps.len() * NSTO_DEP_RECORD_BYTES
        + entries.len() * NSTO_ENTRY_RECORD_BYTES;
    let code_offset = align_up_16(table_end);

    let mut out = Vec::with_capacity(code_offset + rx_code.len());
    out.extend_from_slice(&NSTO_MAGIC);
    out.extend_from_slice(&NSTO_VERSION.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&isa_wire_id.to_le_bytes());
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    out.extend_from_slice(&(deps.len() as u32).to_le_bytes());
    out.extend_from_slice(&NSTO_TRAMPOLINE_STRIDE.to_le_bytes());
    out.extend_from_slice(&(code_offset as u64).to_le_bytes());
    out.extend_from_slice(&(rx_code.len() as u64).to_le_bytes());

    for dep in deps {
        out.extend_from_slice(&dep.dep_artifact_blake3);
        out.extend_from_slice(&dep.dep_abi_id);
    }
    for (idx, (e, &body_off)) in entries.iter().zip(body_offsets.iter()).enumerate() {
        out.extend_from_slice(&e.contract_id);
        out.extend_from_slice(&(idx as u32).to_le_bytes());
        out.extend_from_slice(&(body_off as u32).to_le_bytes());
        out.extend_from_slice(&(e.body.len() as u32).to_le_bytes());
        out.extend_from_slice(&e.stack_bound_bytes.to_le_bytes());
        out.extend_from_slice(&e.cap_mask.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
    }
    out.resize(code_offset, 0);
    out.extend_from_slice(&rx_code);
    Ok(out)
}

fn u32_le_hex(v: u32) -> String {
    hex_encode(&v.to_le_bytes())
}

fn i32_le_hex(v: i32) -> String {
    hex_encode(&v.to_le_bytes())
}

fn u64_le_hex(v: u64) -> String {
    hex_encode(&v.to_le_bytes())
}

/// Generate the entire `NSTO` v1 conformance suite deterministically in memory.
pub fn generate_suite() -> Result<GeneratedNstoSuite, String> {
    let a64_nop = NSTO_A64_NOP.to_le_bytes();
    let a64_brk0 = NSTO_A64_BRK0.to_le_bytes();
    let a64_two_nops: Vec<u8> = [a64_nop, a64_nop].concat();

    let c_add = tag_hash("contract/add_u32");
    let c_xor_tag = tag_hash("contract/xor_tag_u32");
    let c_mul = tag_hash("contract/mul_u32");
    let c_a64_add = tag_hash("contract/a64_add_u32");
    let c_a64_xor = tag_hash("contract/a64_xor_u32");

    // Fixture 1: x86_64_v1.nsto (208 B)
    let x86_v1 = build_raw_nsto_bytes(
        NSTO_ISA_X86_64_BASELINE,
        &[
            FixtureEntrySpec {
                contract_id: c_add,
                body: X86_ADD_U32_V1,
                stack_bound_bytes: 64,
                cap_mask: 0x07,
                pre_gap: b"",
            },
            FixtureEntrySpec {
                contract_id: c_xor_tag,
                body: X86_XOR_TAG_V1,
                stack_bound_bytes: 128,
                cap_mask: 0x0F,
                pre_gap: &[0xcc, 0xcc, 0xcc],
            },
        ],
        &[],
        b"",
    )?;
    let art_x86_v1 = parse_and_verify_nsto(&x86_v1)
        .map_err(|e| format!("x86_64_v1 failed parse_and_verify_nsto: {e}"))?;

    // Fixture 2: x86_64_v2_hotswap.nsto (312 B, monotone subsumption v2 <= v1)
    let x86_v2 = build_raw_nsto_bytes(
        NSTO_ISA_X86_64_BASELINE,
        &[
            FixtureEntrySpec {
                contract_id: c_add,
                body: X86_ADD_U32_V2,
                stack_bound_bytes: 32,
                cap_mask: 0x03,
                pre_gap: &[0xcc; 8],
            },
            FixtureEntrySpec {
                contract_id: c_xor_tag,
                body: X86_XOR_TAG_V2,
                stack_bound_bytes: 64,
                cap_mask: 0x05,
                pre_gap: &[0x90; 12],
            },
            FixtureEntrySpec {
                contract_id: c_mul,
                body: X86_MUL_U32,
                stack_bound_bytes: 16,
                cap_mask: 0x01,
                pre_gap: &[0xcc; 8],
            },
        ],
        &[],
        &[0xcc, 0xcc],
    )?;
    let art_x86_v2 = parse_and_verify_nsto(&x86_v2)
        .map_err(|e| format!("x86_64_v2_hotswap failed parse_and_verify_nsto: {e}"))?;
    let v1_core_entries: Vec<NstoEntryRecord> =
        art_x86_v1.entries().iter().map(|e| e.core_record()).collect();
    let v2_core_entries: Vec<NstoEntryRecord> =
        art_x86_v2.entries().iter().map(|e| e.core_record()).collect();
    check_nsto_hotswap_subsumption(&v2_core_entries, &v1_core_entries)
        .map_err(|e| format!("x86_64_v2_hotswap failed hotswap subsumption check: {e:?}"))?;

    // Fixture 3: aarch64_v1.nsto (216 B)
    let a64_v1 = build_raw_nsto_bytes(
        NSTO_ISA_AARCH64_NEON,
        &[
            FixtureEntrySpec {
                contract_id: c_a64_add,
                body: A64_ADD_U32,
                stack_bound_bytes: 32,
                cap_mask: 0x03,
                pre_gap: b"",
            },
            FixtureEntrySpec {
                contract_id: c_a64_xor,
                body: A64_XOR_U32,
                stack_bound_bytes: 64,
                cap_mask: 0x07,
                pre_gap: &a64_nop,
            },
        ],
        &[],
        &a64_brk0,
    )?;
    let art_a64_v1 = parse_and_verify_nsto(&a64_v1)
        .map_err(|e| format!("aarch64_v1 failed parse_and_verify_nsto: {e}"))?;

    // Fixture 4: x86_64_multi_dep.nsto (336 B, dep_count = 2, entry_count = 2)
    let x86_multi_dep = build_raw_nsto_bytes(
        NSTO_ISA_X86_64_BASELINE,
        &[
            FixtureEntrySpec {
                contract_id: c_add,
                body: X86_ADD_U32_V1,
                stack_bound_bytes: 48,
                cap_mask: 0x01,
                pre_gap: b"",
            },
            FixtureEntrySpec {
                contract_id: c_mul,
                body: X86_MUL_U32,
                stack_bound_bytes: 48,
                cap_mask: 0x03,
                pre_gap: &[0x90, 0x90, 0x90],
            },
        ],
        &[
            NstoDepRecord {
                dep_artifact_blake3: art_x86_v1.artifact_blake3(),
                dep_abi_id: tag_hash("abi/dep0_x86_v1"),
            },
            NstoDepRecord {
                dep_artifact_blake3: tag_hash("dep1/synthetic_artifact"),
                dep_abi_id: tag_hash("abi/dep1_helper"),
            },
        ],
        &[0xcc, 0xcc],
    )?;
    let art_x86_multi_dep = parse_and_verify_nsto(&x86_multi_dep)
        .map_err(|e| format!("x86_64_multi_dep failed parse_and_verify_nsto: {e}"))?;

    // Boundary negative fixtures:
    // Fixture 5: neg_dirty_header_pad.nsto (224 B)
    let mut neg_dirty_header_pad = x86_v1[..176].to_vec();
    neg_dirty_header_pad[32..40].copy_from_slice(&192u64.to_le_bytes());
    neg_dirty_header_pad.push(0xff);
    neg_dirty_header_pad.extend_from_slice(&[0x00; 15]);
    neg_dirty_header_pad.extend_from_slice(&x86_v1[176..]);

    // Fixture 6: neg_gap_16_nops.nsto (221 B)
    let neg_gap_16_nops = build_raw_nsto_bytes(
        NSTO_ISA_X86_64_BASELINE,
        &[
            FixtureEntrySpec {
                contract_id: c_add,
                body: X86_ADD_U32_V1,
                stack_bound_bytes: 64,
                cap_mask: 0x07,
                pre_gap: b"",
            },
            FixtureEntrySpec {
                contract_id: c_xor_tag,
                body: X86_XOR_TAG_V1,
                stack_bound_bytes: 128,
                cap_mask: 0x0F,
                pre_gap: &[0x90; 16],
            },
        ],
        &[],
        b"",
    )?;

    // Fixture 7: neg_a64_unaligned_body_len.nsto (133 B)
    let neg_a64_unaligned_body_len = build_raw_nsto_bytes(
        NSTO_ISA_AARCH64_NEON,
        &[FixtureEntrySpec {
            contract_id: c_a64_add,
            body: &A64_ADD_U32[..5],
            stack_bound_bytes: 32,
            cap_mask: 0x03,
            pre_gap: &a64_two_nops,
        }],
        &[],
        b"",
    )?;

    // Fixture 8: neg_a64_unaligned_code_len.nsto (134 B)
    let neg_a64_unaligned_code_len = build_raw_nsto_bytes(
        NSTO_ISA_AARCH64_NEON,
        &[FixtureEntrySpec {
            contract_id: c_a64_add,
            body: &A64_ADD_U32[4..8],
            stack_bound_bytes: 32,
            cap_mask: 0x03,
            pre_gap: &a64_two_nops,
        }],
        &[],
        &[0x1f, 0x20],
    )?;

    // Self-check that all 4 negative boundary fixtures are rejected fail-closed by noble-verify-core.
    for (name, blob) in [
        ("neg_dirty_header_pad.nsto", &neg_dirty_header_pad),
        ("neg_gap_16_nops.nsto", &neg_gap_16_nops),
        ("neg_a64_unaligned_body_len.nsto", &neg_a64_unaligned_body_len),
        ("neg_a64_unaligned_code_len.nsto", &neg_a64_unaligned_code_len),
    ] {
        if parse_and_verify_nsto(blob).is_ok() {
            return Err(format!(
                "negative fixture {name} unexpectedly accepted by noble-verify-core"
            ));
        }
    }

    let mut wrong_x86_v1_code_b3 = art_x86_v1.code_blake3();
    wrong_x86_v1_code_b3[0] ^= 0x01;
    let wrong_x86_v1_code_b3_hex = hex_encode(&wrong_x86_v1_code_b3);

    let fixtures = vec![
        ("x86_64_v1.nsto".to_string(), x86_v1),
        ("x86_64_v2_hotswap.nsto".to_string(), x86_v2),
        ("aarch64_v1.nsto".to_string(), a64_v1),
        ("x86_64_multi_dep.nsto".to_string(), x86_multi_dep),
        ("neg_dirty_header_pad.nsto".to_string(), neg_dirty_header_pad),
        ("neg_gap_16_nops.nsto".to_string(), neg_gap_16_nops),
        (
            "neg_a64_unaligned_body_len.nsto".to_string(),
            neg_a64_unaligned_body_len,
        ),
        (
            "neg_a64_unaligned_code_len.nsto".to_string(),
            neg_a64_unaligned_code_len,
        ),
    ];
    let total_fixture_bytes: usize = fixtures.iter().map(|(_, b)| b.len()).sum();
    if total_fixture_bytes >= MAX_TOTAL_FIXTURE_BYTES {
        return Err(format!(
            "fixtures {total_fixture_bytes} B >= {MAX_TOTAL_FIXTURE_BYTES} B"
        ));
    }

    let all_verifiers = vec!["sdk-python", "sdk-bun", "sdk-go"];
    let art_x86_v1_hex = hex_encode(&art_x86_v1.artifact_blake3());
    let code_x86_v1_hex = hex_encode(&art_x86_v1.code_blake3());
    let art_a64_v1_hex = hex_encode(&art_a64_v1.artifact_blake3());
    let code_a64_v1_hex = hex_encode(&art_a64_v1.code_blake3());
    let art_multi_hex = hex_encode(&art_x86_multi_dep.artifact_blake3());
    let code_multi_hex = hex_encode(&art_x86_multi_dep.code_blake3());
    let art_x86_v2_hex = hex_encode(&art_x86_v2.artifact_blake3());
    let code_x86_v2_hex = hex_encode(&art_x86_v2.code_blake3());

    let vectors = vec![
        // ---- Positive vectors (4) ----
        NstoVectorDoc {
            id: "pos_01_x86_64_v1_valid",
            category: "positive",
            operation: "verify",
            description: "Valid x86_64-baseline NSTO v1 artifact (2 entries, 0 deps, 3B 0xCC gap) with exact artifact & code BLAKE3 pins",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: Some(art_x86_v1_hex.clone()),
            expected_code_blake3: Some(code_x86_v1_hex),
            expected_isa_wire_id: Some(NSTO_ISA_X86_64_BASELINE),
            expected_entry_count: Some(2),
            expected_dep_count: Some(0),
            expected_accept: true,
            expected_error_code: None,
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "pos_02_aarch64_v1_valid",
            category: "positive",
            operation: "verify",
            description: "Valid aarch64-neon NSTO v1 artifact (2 entries, B imm26 + BRK #0 trampolines, NOP gap + BRK tail) with exact BLAKE3 pins",
            nsto_file: "fixtures/aarch64_v1.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: Some(art_a64_v1_hex),
            expected_code_blake3: Some(code_a64_v1_hex),
            expected_isa_wire_id: Some(NSTO_ISA_AARCH64_NEON),
            expected_entry_count: Some(2),
            expected_dep_count: Some(0),
            expected_accept: true,
            expected_error_code: None,
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "pos_03_x86_64_multi_dep_valid",
            category: "positive",
            operation: "verify",
            description: "Valid x86_64-baseline NSTO v1 artifact with 2 O(artifacts) dependencies and 2 exported slots",
            nsto_file: "fixtures/x86_64_multi_dep.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: Some(art_multi_hex),
            expected_code_blake3: Some(code_multi_hex),
            expected_isa_wire_id: Some(NSTO_ISA_X86_64_BASELINE),
            expected_entry_count: Some(2),
            expected_dep_count: Some(2),
            expected_accept: true,
            expected_error_code: None,
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "pos_04_x86_64_hotswap_subsumption_valid",
            category: "positive",
            operation: "hotswap",
            description: "Valid zero-rebuild monotone hot-swap v1 -> v2 (entries 2->3, shifted body_offset 16->32 & 24->48, tighter cap_mask & stack_bound)",
            nsto_file: "fixtures/x86_64_v2_hotswap.nsto",
            base_nsto_file: Some("fixtures/x86_64_v1.nsto"),
            mutation: None,
            expected_artifact_blake3: Some(art_x86_v2_hex),
            expected_code_blake3: Some(code_x86_v2_hex),
            expected_isa_wire_id: Some(NSTO_ISA_X86_64_BASELINE),
            expected_entry_count: Some(3),
            expected_dep_count: Some(0),
            expected_accept: true,
            expected_error_code: None,
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        // ---- Negative vectors (26 fail-closed adversarial controls) ----
        NstoVectorDoc {
            id: "neg_01_truncated_header",
            category: "negative",
            operation: "verify",
            description: "Truncated 32-byte header rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::Truncate { len: 32 }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_TRUNCATED"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_02_bad_magic",
            category: "negative",
            operation: "verify",
            description: "Corrupted magic byte [0] rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::XorByte {
                offset: 0,
                mask: 0x01,
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_MAGIC"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_03_bad_version",
            category: "negative",
            operation: "verify",
            description: "Unsupported NSTO version=2 rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 8,
                bytes_hex: u32_le_hex(2),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_VERSION"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_04_nonzero_flags",
            category: "negative",
            operation: "verify",
            description: "Non-zero header flags=1 rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 12,
                bytes_hex: u32_le_hex(1),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_FLAGS"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_05_unsupported_isa",
            category: "negative",
            operation: "verify",
            description: "Unsupported isa_wire_id=5 (wasm32) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 16,
                bytes_hex: u32_le_hex(5),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_UNSUPPORTED_ISA"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_06_zero_entry_count",
            category: "negative",
            operation: "verify",
            description: "Zero entry_count rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 20,
                bytes_hex: u32_le_hex(0),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_ENTRY_COUNT"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_07_dep_count_exceeds_max",
            category: "negative",
            operation: "verify",
            description: "dep_count=65 (> max 64) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 24,
                bytes_hex: u32_le_hex(65),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_DEP_COUNT"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_08_bad_trampoline_stride",
            category: "negative",
            operation: "verify",
            description: "trampoline_stride=16 (!= 8) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 28,
                bytes_hex: u32_le_hex(16),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_TRAMPOLINE_STRIDE"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_09_bad_code_offset",
            category: "negative",
            operation: "verify",
            description: "Misaligned/shifted code_offset (192 != expected 176) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 32,
                bytes_hex: u64_le_hex(192),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_CODE_OFFSET"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_10_trailing_bytes",
            category: "negative",
            operation: "verify",
            description: "Appended trailing byte after code_offset + code_len rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::AppendHex {
                bytes_hex: "00".to_string(),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_TRAILING_BYTES"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_11_duplicate_contract_id",
            category: "negative",
            operation: "verify",
            description: "Duplicate contract_id across entry 0 and entry 1 rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 112,
                bytes_hex: hex_encode(&c_add),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_DUPLICATE_CONTRACT_ID"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_12_bad_slot_index",
            category: "negative",
            operation: "verify",
            description: "Entry 1 slot_index=2 (!= 1) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 144,
                bytes_hex: u32_le_hex(2),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_SLOT_INDEX"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_13_nonzero_entry_reserved",
            category: "negative",
            operation: "verify",
            description: "Non-zero entry 0 reserved u64 field rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 104,
                bytes_hex: u64_le_hex(1),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_RESERVED"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_14_body_overlap_unsorted",
            category: "negative",
            operation: "verify",
            description: "Entry 1 body_offset=18 overlapping entry 0 [16..21) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 148,
                bytes_hex: u32_le_hex(18),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BODY_OVERLAP_OR_UNSORTED"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_15_body_oob",
            category: "negative",
            operation: "verify",
            description: "Entry 1 body_len=16 extending past code_len=32 rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 152,
                bytes_hex: u32_le_hex(16),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BODY_OOB"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_16_x86_indirect_0xff_gadget_in_trampoline",
            category: "negative",
            operation: "verify",
            description: "Indirect 0xFF (jmp rax) gadget injected in x86_64 trampoline slot 0 rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 176,
                bytes_hex: "ffe0cccccccccccc".to_string(),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_INDIRECT_GADGET_FORBIDDEN"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_17_x86_forged_trampoline_target",
            category: "negative",
            operation: "verify",
            description: "Forged x86_64 trampoline slot 0 rel32 shifted by +1 byte rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 177,
                bytes_hex: i32_le_hex(12),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_TRAMPOLINE_TARGET"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_18_x86_dirty_trampoline_pad",
            category: "negative",
            operation: "verify",
            description: "x86_64 trampoline slot 0 trailing pad byte replaced with 0x90 (!= 0xCC) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 183,
                bytes_hex: "90".to_string(),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BAD_TRAMPOLINE_PAD"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_19_x86_unverified_gap_bytes",
            category: "negative",
            operation: "verify",
            description: "Unverified 0xC3 (ret gadget) injected in x86_64 inter-body gap rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 197,
                bytes_hex: "c3".to_string(),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_UNVERIFIED_GAP_BYTES"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_20_a64_indirect_br_gadget_in_trampoline",
            category: "negative",
            operation: "verify",
            description: "Indirect BR x0 gadget injected in AArch64 trampoline slot 0 rejected fail-closed",
            nsto_file: "fixtures/aarch64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 176,
                bytes_hex: "00001fd6000020d4".to_string(),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_INDIRECT_GADGET_FORBIDDEN"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_21_a64_unverified_gap_bytes",
            category: "negative",
            operation: "verify",
            description: "Unverified RET instruction injected in AArch64 inter-body gap rejected fail-closed",
            nsto_file: "fixtures/aarch64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 200,
                bytes_hex: "c0035fd6".to_string(),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_UNVERIFIED_GAP_BYTES"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_22_one_bit_body_tamper_pin_mismatch",
            category: "negative",
            operation: "verify",
            description: "1-bit tamper in verified x86_64 function body rejected by pinned artifact_blake3 BEFORE any mmap",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::XorByte {
                offset: 192,
                mask: 0x01,
            }),
            expected_artifact_blake3: Some(art_x86_v1_hex),
            expected_code_blake3: None,
            expected_isa_wire_id: Some(NSTO_ISA_X86_64_BASELINE),
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_ARTIFACT_PIN_MISMATCH"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_23_hotswap_cap_escalation",
            category: "negative",
            operation: "hotswap",
            description: "Hot-swap v1 -> v2 with escalated cap_mask (0x0F vs old 0x07) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v2_hotswap.nsto",
            base_nsto_file: Some("fixtures/x86_64_v1.nsto"),
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 96,
                bytes_hex: u64_le_hex(0x0F),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_HOTSWAP_CAP_ESCALATION"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_24_hotswap_stack_widened",
            category: "negative",
            operation: "hotswap",
            description: "Hot-swap v1 -> v2 with widened stack_bound_bytes (68 > old 64) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v2_hotswap.nsto",
            base_nsto_file: Some("fixtures/x86_64_v1.nsto"),
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 92,
                bytes_hex: u32_le_hex(68),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_HOTSWAP_STACK_WIDENED"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_25_hotswap_contract_mismatch",
            category: "negative",
            operation: "hotswap",
            description: "Hot-swap v1 -> v2 with mutated slot 0 contract_id rejected fail-closed",
            nsto_file: "fixtures/x86_64_v2_hotswap.nsto",
            base_nsto_file: Some("fixtures/x86_64_v1.nsto"),
            mutation: Some(NstoMutation::XorByte {
                offset: 48,
                mask: 0x80,
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_HOTSWAP_CONTRACT_MISMATCH"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_26_hotswap_isa_mismatch",
            category: "negative",
            operation: "hotswap",
            description: "Hot-swap x86_64-baseline -> aarch64-neon rejected fail-closed",
            nsto_file: "fixtures/aarch64_v1.nsto",
            base_nsto_file: Some("fixtures/x86_64_v1.nsto"),
            mutation: None,
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_HOTSWAP_ISA_MISMATCH"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        // ---- Boundary negative vectors (10 additional fail-closed controls: 40 total) ----
        NstoVectorDoc {
            id: "neg_31_dirty_header_to_code_padding",
            category: "negative",
            operation: "verify",
            description: "Non-zero 0xFF byte inside [table_end=176, code_offset=192) header-to-code padding rejected fail-closed",
            nsto_file: "fixtures/neg_dirty_header_pad.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_DIRTY_HEADER_GAP"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_32_code_gap_exceeds_15_bytes",
            category: "negative",
            operation: "verify",
            description: "16-byte 0x90 NOP inter-body gap (> max 15 B) rejected fail-closed",
            nsto_file: "fixtures/neg_gap_16_nops.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_GAP_TOO_LARGE"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_33_body_offset_inside_trampoline_table",
            category: "negative",
            operation: "verify",
            description: "Entry 0 body_offset=8 inside trampoline table (< tramp_end=16) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 84,
                bytes_hex: u32_le_hex(8),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_BODY_IN_TRAMPOLINES"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_34_body_len_zero",
            category: "negative",
            operation: "verify",
            description: "Entry 0 body_len=0 rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 88,
                bytes_hex: u32_le_hex(0),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_EMPTY_BODY"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_35_aarch64_unaligned_body_offset",
            category: "negative",
            operation: "verify",
            description: "AArch64 entry 0 body_offset=18 (not 4-byte aligned) rejected fail-closed",
            nsto_file: "fixtures/aarch64_v1.nsto",
            base_nsto_file: None,
            mutation: Some(NstoMutation::OverwriteHex {
                offset: 84,
                bytes_hex: u32_le_hex(18),
            }),
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_A64_UNALIGNED"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_36_aarch64_unaligned_body_len",
            category: "negative",
            operation: "verify",
            description: "AArch64 body_offset=16, body_len=5, code_len=21 (exact P1-2 truncated ARM64 body repro) rejected fail-closed",
            nsto_file: "fixtures/neg_a64_unaligned_body_len.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_A64_UNALIGNED"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_37_aarch64_unaligned_code_len",
            category: "negative",
            operation: "verify",
            description: "AArch64 body_offset=16, body_len=4, code_len=22 (unaligned code_len) rejected fail-closed",
            nsto_file: "fixtures/neg_a64_unaligned_code_len.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_A64_UNALIGNED"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_38_hotswap_entry_count_shrink",
            category: "negative",
            operation: "hotswap",
            description: "Hot-swap v2 (3 entries) -> v1 (2 entries) rejected fail-closed on entry_count shrink",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: Some("fixtures/x86_64_v2_hotswap.nsto"),
            mutation: None,
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: None,
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_HOTSWAP_ENTRY_SHRINK"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_39_expected_code_blake3_pin_mismatch",
            category: "negative",
            operation: "verify",
            description: "1-bit mismatch in expected_code_blake3 pin rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: None,
            expected_code_blake3: Some(wrong_x86_v1_code_b3_hex),
            expected_isa_wire_id: Some(NSTO_ISA_X86_64_BASELINE),
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_CODE_PIN_MISMATCH"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
        NstoVectorDoc {
            id: "neg_40_expected_isa_wire_id_pin_mismatch",
            category: "negative",
            operation: "verify",
            description: "x86_64-baseline artifact pinned to expected_isa_wire_id=4 (aarch64-neon) rejected fail-closed",
            nsto_file: "fixtures/x86_64_v1.nsto",
            base_nsto_file: None,
            mutation: None,
            expected_artifact_blake3: None,
            expected_code_blake3: None,
            expected_isa_wire_id: Some(NSTO_ISA_AARCH64_NEON),
            expected_entry_count: None,
            expected_dep_count: None,
            expected_accept: false,
            expected_error_code: Some("E_NSTO_ISA_MISMATCH"),
            applicable_verifiers: all_verifiers.clone(),
            verifier_divergences: BTreeMap::new(),
        },
    ];

    let vector_count = vectors.len();
    let positive_count = vectors.iter().filter(|v| v.expected_accept).count();
    let negative_count = vector_count - positive_count;

    let suite = NstoSuiteDoc {
        schema: "noble-nsto-conformance-vectors/v1",
        scope_card_boundary: "Per docs/SCOPE_CARD.md and Wave 54: NSTO v1 store-linked verification yields trust_level=authenticated_store_linked_code (lean_proof_replayed=false). It enforces 48-byte NSTO header invariants, O(artifacts) dependency/entry tables, fixed-stride 8-byte W^X trampolines (zero indirect 0xFF/BR/BLR gadgets), strictly ascending disjoint function bodies, zero unverified gap/tail bytes (<= 15 B), BLAKE3-256 content pins, and monotone hot-swap contract subsumption (c_new <= c_old) BEFORE any mmap.",
        verifiers: all_verifiers,
        fixtures_total_bytes: total_fixture_bytes,
        known_divergences: Vec::new(),
        vectors,
    };
    let mut vectors_json = serde_json::to_string_pretty(&suite)
        .map_err(|e| format!("failed to serialize nsto conformance vectors: {e}"))?;
    vectors_json.push('\n');

    Ok(GeneratedNstoSuite {
        fixtures,
        vectors_json,
        vector_count,
        positive_count,
        negative_count,
        total_fixture_bytes,
    })
}

fn check_matches_disk(suite: &GeneratedNstoSuite, suite_dir: &Path) -> Result<(), String> {
    let fixtures_dir = suite_dir.join("fixtures");
    let vectors_path = suite_dir.join("conformance_vectors.json");

    for (name, expected) in &suite.fixtures {
        let path = fixtures_dir.join(name);
        let actual = fs::read(&path)
            .map_err(|e| format!("missing/unreadable fixture {}: {e}", path.display()))?;
        if actual != *expected {
            return Err(format!(
                "fixture {} differs from deterministic generator (disk {} B vs generated {} B)",
                path.display(),
                actual.len(),
                expected.len()
            ));
        }
    }
    let actual_vectors = fs::read_to_string(&vectors_path)
        .map_err(|e| format!("missing/unreadable {}: {e}", vectors_path.display()))?;
    if actual_vectors != suite.vectors_json {
        return Err(format!(
            "{} differs from deterministic generator",
            vectors_path.display()
        ));
    }
    Ok(())
}

fn write_to_disk(suite: &GeneratedNstoSuite, suite_dir: &Path) -> Result<(), String> {
    let fixtures_dir = suite_dir.join("fixtures");
    fs::create_dir_all(&fixtures_dir)
        .map_err(|e| format!("failed to create {}: {e}", fixtures_dir.display()))?;
    for (name, blob) in &suite.fixtures {
        let path = fixtures_dir.join(name);
        fs::write(&path, blob)
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    }
    let vectors_path = suite_dir.join("conformance_vectors.json");
    fs::write(&vectors_path, &suite.vectors_json)
        .map_err(|e| format!("failed to write {}: {e}", vectors_path.display()))?;
    Ok(())
}

pub fn run(args: &[String]) -> Result<(), String> {
    let mut check_only = false;
    let mut out_dir_override: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(());
            }
            "--check" => {
                check_only = true;
                i += 1;
            }
            "--out-dir" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("--out-dir requires a path argument".to_string());
                };
                out_dir_override = Some(PathBuf::from(val));
                i += 2;
            }
            other => {
                return Err(format!(
                    "unknown argument `{other}` for generate-nsto-fixtures\n\n{}",
                    usage()
                ));
            }
        }
    }

    let root = repo_root()?;
    let suite_dir =
        out_dir_override.unwrap_or_else(|| root.join("tests").join("nsto-conformance-v1"));
    let suite = generate_suite()?;

    if check_only {
        check_matches_disk(&suite, &suite_dir)?;
        println!(
            "PASS: {} nsto fixtures ({} B < {} B) and {} conformance vectors ({} pos, {} neg) match disk byte-for-byte.",
            suite.fixtures.len(),
            suite.total_fixture_bytes,
            MAX_TOTAL_FIXTURE_BYTES,
            suite.vector_count,
            suite.positive_count,
            suite.negative_count,
        );
    } else {
        write_to_disk(&suite, &suite_dir)?;
        println!(
            "Generated {} fixtures ({} B < {} B) and {} conformance vectors ({} pos, {} neg).",
            suite.fixtures.len(),
            suite.total_fixture_bytes,
            MAX_TOTAL_FIXTURE_BYTES,
            suite.vector_count,
            suite.positive_count,
            suite.negative_count,
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_nsto_suite_matches_committed_files_byte_for_byte() {
        let root = repo_root().expect("repo_root");
        let suite = generate_suite().expect("generate_suite");
        assert_eq!(suite.fixtures.len(), 8);
        assert_eq!(suite.vector_count, 40);
        assert_eq!(suite.positive_count, 4);
        assert_eq!(suite.negative_count, 36);
        assert!(suite.total_fixture_bytes < MAX_TOTAL_FIXTURE_BYTES);
        let committed_dir = root.join("tests").join("nsto-conformance-v1");
        check_matches_disk(&suite, &committed_dir)
            .expect("generated nsto fixtures/vectors must match committed files byte-for-byte");
    }

    #[test]
    fn nsto_generation_is_deterministic() {
        let a = generate_suite().expect("first generation");
        let b = generate_suite().expect("second generation");
        assert_eq!(a.fixtures, b.fixtures);
        assert_eq!(a.vectors_json, b.vectors_json);
    }
}
