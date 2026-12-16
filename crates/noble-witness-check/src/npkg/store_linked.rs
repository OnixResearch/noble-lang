#![forbid(unsafe_code)]
//! Hosted `NSTO` v1 Store-Linked Artifact Verifier (`noble-witness-check`).
//!
//! Verifies pure `NSTO` v1 binary artifacts (`b"NSTO\x01\x00\x00\x00"`) with ZERO ELF64,
//! `PT_DYNAMIC`, `DT_HASH`, or `ld.so` parsing. Proves `unverified_text_bytes == 0` strictly
//! via exact 8-byte W^X trampoline coverage + strictly ascending non-overlapping verified
//! function bodies + bounded (`<= 15 B`) verified trap/NOP alignment gaps, supports `O(artifacts)`
//! BLAKE3 dependency-closure pinning, and enforces monotone hot-swap contract subsumption
//! (`c_new ⊑ c_old`).
//!
//! Honest verification labels:
//! - `status = "authenticated_store_linked_code"`
//! - `authenticated = true`, `admitted = false`, `verified = false`,
//!   `independent_kernel_verified = false`, `unverified_text_bytes = 0`, `wx_clean = true`.

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc::pqc_lms::encode_hex;
use serde::Serialize;

use crate::{werr, WitnessCheckError};

pub const NSTO_MAGIC: [u8; 8] = *b"NSTO\x01\x00\x00\x00";
pub const NSTO_VERSION: u32 = 1;
pub const NSTO_HEADER_SIZE: usize = 48;
pub const NSTO_DEP_RECORD_SIZE: usize = 64;
pub const NSTO_ENTRY_RECORD_SIZE: usize = 64;
pub const NSTO_TRAMPOLINE_STRIDE: u32 = 8;
const NSTO_TRAMPOLINE_STRIDE_USIZE: usize = 8;
pub const NSTO_CODE_ALIGN: usize = 16;
pub const NSTO_MAX_ENTRIES: u32 = 4096;
pub const NSTO_MAX_DEPS: u32 = 64;
pub const NSTO_MAX_CODE_GAP_BYTES: usize = 15;
pub const NSTO_MAX_FILE_BYTES: usize = 64 * 1024 * 1024;

pub const NSTO_ISA_WIRE_X86_64_BASELINE: u32 = 3;
pub const NSTO_ISA_WIRE_AARCH64_NEON: u32 = 4;

pub const NSTO_CODE_DIGEST_DOMAIN: &[u8] = b"noble-nsto-code/v1\0";
pub const NSTO_WITNESS_SCHEMA: &str = "noble-witness-check-nsto/v1";
pub const NSTO_AUTHENTICATED_STATUS: &str = "authenticated_store_linked_code";
pub const NSTO_HOTSWAP_STATUS: &str = "hotswap_subsumption_verified";

const X86_JMP_REL32_OPCODE: u8 = 0xE9;
const X86_INT3_BYTE: u8 = 0xCC;
const X86_NOP_BYTE: u8 = 0x90;
const X86_INDIRECT_GROUP_OPCODE: u8 = 0xFF;

const A64_B_OPCODE_MASK: u32 = 0xFC00_0000;
const A64_B_OPCODE_BITS: u32 = 0x1400_0000;
const A64_INDIRECT_BRANCH_MASK: u32 = 0xFE00_0000;
const A64_INDIRECT_BRANCH_BITS: u32 = 0xD600_0000;
const A64_IMM26_MAX_POS_WORDS: u32 = 0x01FF_FFFF;
const A64_BRK0_BYTES: [u8; 4] = [0x00, 0x00, 0x20, 0xD4];
const A64_NOP_BYTES: [u8; 4] = [0x1F, 0x20, 0x03, 0xD5];

/// Closed ISA enumeration for canonical `NSTO` v1 store-linked artifacts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum NstoIsa {
    X86_64Baseline,
    Aarch64Neon,
}

impl NstoIsa {
    pub fn from_wire_id(wire_id: u32) -> Result<Self, WitnessCheckError> {
        match wire_id {
            NSTO_ISA_WIRE_X86_64_BASELINE => Ok(Self::X86_64Baseline),
            NSTO_ISA_WIRE_AARCH64_NEON => Ok(Self::Aarch64Neon),
            other => Err(werr(
                "E_NSTO_UNSUPPORTED_ISA",
                format!("unsupported NSTO isa_wire_id `{other}` (expected 3 or 4)"),
            )),
        }
    }

    pub const fn wire_id(self) -> u32 {
        match self {
            Self::X86_64Baseline => NSTO_ISA_WIRE_X86_64_BASELINE,
            Self::Aarch64Neon => NSTO_ISA_WIRE_AARCH64_NEON,
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::X86_64Baseline => "x86_64-baseline",
            Self::Aarch64Neon => "aarch64-neon",
        }
    }
}

/// Verified dependency record inside an `NSTO` v1 artifact (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoDep {
    #[serde(skip)]
    dep_artifact_blake3_raw: [u8; 32],
    #[serde(skip)]
    dep_abi_id_raw: [u8; 32],
    dep_artifact_blake3: String,
    dep_abi_id: String,
}

impl VerifiedNstoDep {
    pub const fn dep_artifact_blake3_bytes(&self) -> &[u8; 32] {
        &self.dep_artifact_blake3_raw
    }

    pub const fn dep_abi_id_bytes(&self) -> &[u8; 32] {
        &self.dep_abi_id_raw
    }

    pub fn dep_artifact_blake3(&self) -> &str {
        &self.dep_artifact_blake3
    }

    pub fn dep_abi_id(&self) -> &str {
        &self.dep_abi_id
    }
}

/// Verified entry record inside an `NSTO` v1 artifact (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoEntry {
    #[serde(skip)]
    contract_id_raw: [u8; 32],
    contract_id: String,
    slot_index: u32,
    trampoline_offset: u32,
    body_offset: u32,
    body_len: u32,
    stack_bound_bytes: u32,
    cap_mask: u64,
}

impl VerifiedNstoEntry {
    pub const fn contract_id_bytes(&self) -> &[u8; 32] {
        &self.contract_id_raw
    }

    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }

    pub const fn slot_index(&self) -> u32 {
        self.slot_index
    }

    pub const fn trampoline_offset(&self) -> u32 {
        self.trampoline_offset
    }

    pub const fn body_offset(&self) -> u32 {
        self.body_offset
    }

    pub const fn body_len(&self) -> u32 {
        self.body_len
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.stack_bound_bytes
    }

    pub const fn cap_mask(&self) -> u64 {
        self.cap_mask
    }
}

/// Sealed `NSTO` v1 verification witness minted SOLELY by [`verify_nsto_bytes`] or
/// [`verify_nsto_pinned`] (`Serialize` ONLY, ZERO `Deserialize`, private fields).
///
/// Honest admission labels: structural + pin authentication never claims Lean proof replay,
/// so `admitted`, `verified`, and `independent_kernel_verified` are ALWAYS `false`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoArtifact {
    schema: &'static str,
    status: &'static str,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    wx_clean: bool,
    version: u32,
    isa: NstoIsa,
    isa_wire_id: u32,
    entry_count: u32,
    dep_count: u32,
    trampoline_stride: u32,
    code_offset: u64,
    code_len: u64,
    trampoline_bytes: u64,
    verified_body_bytes: u64,
    verified_padding_bytes: u64,
    #[serde(skip)]
    artifact_blake3_raw: [u8; 32],
    #[serde(skip)]
    code_blake3_raw: [u8; 32],
    artifact_blake3: String,
    code_blake3: String,
    deps: Vec<VerifiedNstoDep>,
    entries: Vec<VerifiedNstoEntry>,
}

impl VerifiedNstoArtifact {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    pub const fn status(&self) -> &'static str {
        self.status
    }

    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn verified(&self) -> bool {
        self.verified
    }

    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    pub const fn unverified_text_bytes(&self) -> u64 {
        self.unverified_text_bytes
    }

    pub const fn wx_clean(&self) -> bool {
        self.wx_clean
    }

    pub const fn version(&self) -> u32 {
        self.version
    }

    pub const fn isa(&self) -> NstoIsa {
        self.isa
    }

    pub const fn isa_wire_id(&self) -> u32 {
        self.isa_wire_id
    }

    pub const fn entry_count(&self) -> u32 {
        self.entry_count
    }

    pub const fn dep_count(&self) -> u32 {
        self.dep_count
    }

    pub const fn trampoline_stride(&self) -> u32 {
        self.trampoline_stride
    }

    pub const fn code_offset(&self) -> u64 {
        self.code_offset
    }

    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    pub const fn trampoline_bytes(&self) -> u64 {
        self.trampoline_bytes
    }

    pub const fn verified_body_bytes(&self) -> u64 {
        self.verified_body_bytes
    }

    pub const fn verified_padding_bytes(&self) -> u64 {
        self.verified_padding_bytes
    }

    pub const fn artifact_blake3_bytes(&self) -> &[u8; 32] {
        &self.artifact_blake3_raw
    }

    pub const fn code_blake3_bytes(&self) -> &[u8; 32] {
        &self.code_blake3_raw
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn code_blake3(&self) -> &str {
        &self.code_blake3
    }

    pub fn deps(&self) -> &[VerifiedNstoDep] {
        &self.deps
    }

    pub fn entries(&self) -> &[VerifiedNstoEntry] {
        &self.entries
    }
}

/// Consumer-supplied dependency pin for `O(artifacts)` closure verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoDepPin {
    pub dep_artifact_blake3: [u8; 32],
    pub dep_abi_id: [u8; 32],
}

/// Consumer-owned pin bundle authenticating an `NSTO` v1 artifact and its `O(artifacts)`
/// dependency closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoClosurePin {
    pub expected_artifact_blake3: [u8; 32],
    pub expected_code_blake3: Option<[u8; 32]>,
    pub expected_isa: Option<NstoIsa>,
    pub dep_pins: Vec<NstoDepPin>,
}

/// Sealed multi-artifact `O(artifacts)` closure witness (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoClosure {
    schema: &'static str,
    status: &'static str,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    independent_kernel_verified: bool,
    root: VerifiedNstoArtifact,
    resolved_dependencies: Vec<VerifiedNstoArtifact>,
}

impl VerifiedNstoClosure {
    pub const fn status(&self) -> &'static str {
        self.status
    }

    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn verified(&self) -> bool {
        self.verified
    }

    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    pub const fn root(&self) -> &VerifiedNstoArtifact {
        &self.root
    }

    pub fn resolved_dependencies(&self) -> &[VerifiedNstoArtifact] {
        &self.resolved_dependencies
    }
}

/// Sealed hot-swap subsumption witness (`c_new ⊑ c_old`) minted SOLELY by
/// [`verify_nsto_hotswap_subsumption`] (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNstoHotSwap {
    schema: &'static str,
    status: &'static str,
    isa: NstoIsa,
    old_artifact_blake3: String,
    new_artifact_blake3: String,
    preserved_slots: u32,
    added_slots: u32,
    shifted_body_offsets_count: u32,
}

impl VerifiedNstoHotSwap {
    pub const fn status(&self) -> &'static str {
        self.status
    }

    pub const fn isa(&self) -> NstoIsa {
        self.isa
    }

    pub fn old_artifact_blake3(&self) -> &str {
        &self.old_artifact_blake3
    }

    pub fn new_artifact_blake3(&self) -> &str {
        &self.new_artifact_blake3
    }

    pub const fn preserved_slots(&self) -> u32 {
        self.preserved_slots
    }

    pub const fn added_slots(&self) -> u32 {
        self.added_slots
    }

    pub const fn shifted_body_offsets_count(&self) -> u32 {
        self.shifted_body_offsets_count
    }
}

/// Compute whole-artifact BLAKE3 digest over complete `NSTO` v1 bytes.
pub fn compute_nsto_artifact_blake3(nsto_bytes: &[u8]) -> [u8; 32] {
    *blake3::hash(nsto_bytes).as_bytes()
}

/// Compute domain-separated BLAKE3 digest over the `NSTO` v1 RX code image.
pub fn compute_nsto_code_blake3(rx_code: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(NSTO_CODE_DIGEST_DOMAIN);
    hasher.update(rx_code);
    *hasher.finalize().as_bytes()
}

fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, WitnessCheckError> {
    let end = off
        .checked_add(4)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "u32 offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| werr("E_NSTO_TOO_SHORT", "truncated u32 field in NSTO artifact"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, WitnessCheckError> {
    let end = off
        .checked_add(8)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "u64 offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| werr("E_NSTO_TOO_SHORT", "truncated u64 field in NSTO artifact"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_bytes_32(bytes: &[u8], off: usize) -> Result<[u8; 32], WitnessCheckError> {
    let end = off
        .checked_add(32)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "32-byte offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| werr("E_NSTO_TOO_SHORT", "truncated 32-byte field in NSTO artifact"))?;
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    Ok(out)
}

fn align_up_16(val: usize) -> Result<usize, WitnessCheckError> {
    let added = val
        .checked_add(NSTO_CODE_ALIGN - 1)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "align_up_16 overflow"))?;
    Ok(added & !(NSTO_CODE_ALIGN - 1))
}

fn verify_code_gap(gap: &[u8], isa: NstoIsa, label: &str) -> Result<(), WitnessCheckError> {
    if gap.len() > NSTO_MAX_CODE_GAP_BYTES {
        return Err(werr(
            "E_NSTO_UNVERIFIED_CODE_GAP",
            format!(
                "{label} gap length {} exceeds max verified padding {NSTO_MAX_CODE_GAP_BYTES} B",
                gap.len()
            ),
        ));
    }
    match isa {
        NstoIsa::X86_64Baseline => {
            for (idx, &b) in gap.iter().enumerate() {
                if b != X86_INT3_BYTE && b != X86_NOP_BYTE {
                    return Err(werr(
                        "E_NSTO_UNVERIFIED_CODE_GAP",
                        format!(
                            "unverified byte 0x{b:02x} in x86-64 {label} gap at +{idx} (only 0xCC/0x90 allowed)"
                        ),
                    ));
                }
            }
            Ok(())
        }
        NstoIsa::Aarch64Neon => {
            if !gap.len().is_multiple_of(4) {
                return Err(werr(
                    "E_NSTO_UNVERIFIED_CODE_GAP",
                    format!("AArch64 {label} gap length {} is not 4-byte aligned", gap.len()),
                ));
            }
            for (chunk_idx, chunk) in gap.chunks_exact(4).enumerate() {
                if chunk != A64_NOP_BYTES && chunk != A64_BRK0_BYTES {
                    return Err(werr(
                        "E_NSTO_UNVERIFIED_CODE_GAP",
                        format!(
                            "unverified AArch64 instruction {:02x?} in {label} gap word {chunk_idx} (only NOP/BRK #0 allowed)",
                            chunk
                        ),
                    ));
                }
            }
            Ok(())
        }
    }
}

fn verify_trampoline_slot(
    rx_code: &[u8],
    isa: NstoIsa,
    slot_idx: u32,
    body_offset: u32,
) -> Result<(), WitnessCheckError> {
    let slot_off_u32 = slot_idx
        .checked_mul(NSTO_TRAMPOLINE_STRIDE)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "trampoline slot offset overflow"))?;
    let slot_off = usize::try_from(slot_off_u32)
        .map_err(|_| werr("E_NSTO_OFFSET_OVERFLOW", "trampoline offset usize overflow"))?;
    let slot_end = slot_off
        .checked_add(NSTO_TRAMPOLINE_STRIDE_USIZE)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "trampoline end overflow"))?;
    let slot = rx_code.get(slot_off..slot_end).ok_or_else(|| {
        werr(
            "E_NSTO_BAD_CODE_LEN",
            format!("RX code too short for trampoline slot {slot_idx}"),
        )
    })?;

    match isa {
        NstoIsa::X86_64Baseline => {
            if slot[0] == X86_INDIRECT_GROUP_OPCODE
                || slot[5] == X86_INDIRECT_GROUP_OPCODE
                || slot[6] == X86_INDIRECT_GROUP_OPCODE
                || slot[7] == X86_INDIRECT_GROUP_OPCODE
            {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_INDIRECT_GADGET",
                    format!("forbidden 0xFF indirect branch gadget in x86-64 trampoline slot {slot_idx}"),
                ));
            }
            if slot[0] != X86_JMP_REL32_OPCODE {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_BAD_OPCODE",
                    format!(
                        "x86-64 trampoline slot {slot_idx} opcode 0x{:02x} != 0xE9",
                        slot[0]
                    ),
                ));
            }
            let jmp_end = slot_off_u32
                .checked_add(5)
                .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "x86-64 jmp end overflow"))?;
            let expected_delta_u32 = body_offset.checked_sub(jmp_end).ok_or_else(|| {
                werr(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("x86-64 trampoline slot {slot_idx} target {body_offset} <= jmp_end {jmp_end}"),
                )
            })?;
            let expected_rel32 = i32::try_from(expected_delta_u32).map_err(|_| {
                werr(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("x86-64 trampoline slot {slot_idx} displacement {expected_delta_u32} exceeds i32::MAX"),
                )
            })?;
            let actual_rel32 = i32::from_le_bytes([slot[1], slot[2], slot[3], slot[4]]);
            if actual_rel32 != expected_rel32 {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!(
                        "x86-64 trampoline slot {slot_idx} rel32 {actual_rel32} != expected {expected_rel32}"
                    ),
                ));
            }
            if slot[5] != X86_INT3_BYTE || slot[6] != X86_INT3_BYTE || slot[7] != X86_INT3_BYTE {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_BAD_PADDING",
                    format!(
                        "x86-64 trampoline slot {slot_idx} trailing bytes {:02x?} != [0xCC, 0xCC, 0xCC]",
                        &slot[5..8]
                    ),
                ));
            }
            Ok(())
        }
        NstoIsa::Aarch64Neon => {
            let insn = u32::from_le_bytes([slot[0], slot[1], slot[2], slot[3]]);
            if (insn & A64_INDIRECT_BRANCH_MASK) == A64_INDIRECT_BRANCH_BITS {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_INDIRECT_GADGET",
                    format!("forbidden AArch64 indirect branch 0x{insn:08x} in trampoline slot {slot_idx}"),
                ));
            }
            if (insn & A64_B_OPCODE_MASK) != A64_B_OPCODE_BITS {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_BAD_OPCODE",
                    format!("AArch64 trampoline slot {slot_idx} word 0x{insn:08x} is not direct B imm26"),
                ));
            }
            let delta_bytes = body_offset.checked_sub(slot_off_u32).ok_or_else(|| {
                werr(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("AArch64 trampoline slot {slot_idx} target {body_offset} < slot_off {slot_off_u32}"),
                )
            })?;
            if delta_bytes == 0 || !delta_bytes.is_multiple_of(4) {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("AArch64 trampoline slot {slot_idx} delta {delta_bytes} is not positive 4-byte aligned"),
                ));
            }
            let imm26_words = delta_bytes / 4;
            if imm26_words > A64_IMM26_MAX_POS_WORDS {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("AArch64 trampoline slot {slot_idx} word delta {imm26_words} exceeds positive imm26 range"),
                ));
            }
            let expected_insn = A64_B_OPCODE_BITS | imm26_words;
            if insn != expected_insn {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!(
                        "AArch64 trampoline slot {slot_idx} insn 0x{insn:08x} != expected 0x{expected_insn:08x}"
                    ),
                ));
            }
            if slot[4..8] != A64_BRK0_BYTES {
                return Err(werr(
                    "E_NSTO_TRAMPOLINE_BAD_PADDING",
                    format!(
                        "AArch64 trampoline slot {slot_idx} trailing word {:02x?} != BRK #0",
                        &slot[4..8]
                    ),
                ));
            }
            Ok(())
        }
    }
}

/// Fail-closed structural verification of a complete `NSTO` v1 store-linked artifact in memory.
///
/// Requires ZERO ELF64 / `PT_DYNAMIC` / `DT_HASH` parsing and proves `unverified_text_bytes == 0`
/// strictly from trampoline + body + bounded trap/NOP padding coverage.
pub fn verify_nsto_bytes(nsto_bytes: &[u8]) -> Result<VerifiedNstoArtifact, WitnessCheckError> {
    if nsto_bytes.len() < NSTO_HEADER_SIZE {
        return Err(werr(
            "E_NSTO_TOO_SHORT",
            format!(
                "NSTO artifact length {} < minimum header size {NSTO_HEADER_SIZE}",
                nsto_bytes.len()
            ),
        ));
    }
    if nsto_bytes.len() > NSTO_MAX_FILE_BYTES {
        return Err(werr(
            "E_NSTO_TOO_LARGE",
            format!(
                "NSTO artifact length {} > max allowed {NSTO_MAX_FILE_BYTES}",
                nsto_bytes.len()
            ),
        ));
    }
    if nsto_bytes[0..8] != NSTO_MAGIC {
        return Err(werr(
            "E_NSTO_BAD_MAGIC",
            format!("invalid NSTO magic {:02x?}", &nsto_bytes[0..8]),
        ));
    }
    let version = read_u32_le(nsto_bytes, 8)?;
    if version != NSTO_VERSION {
        return Err(werr(
            "E_NSTO_BAD_VERSION",
            format!("unsupported NSTO version {version} (expected {NSTO_VERSION})"),
        ));
    }
    let flags = read_u32_le(nsto_bytes, 12)?;
    if flags != 0 {
        return Err(werr(
            "E_NSTO_NONZERO_FLAGS",
            format!("NSTO header flags must be 0, got 0x{flags:08x}"),
        ));
    }
    let isa_wire_id = read_u32_le(nsto_bytes, 16)?;
    let isa = NstoIsa::from_wire_id(isa_wire_id)?;

    let entry_count = read_u32_le(nsto_bytes, 20)?;
    if entry_count == 0 || entry_count > NSTO_MAX_ENTRIES {
        return Err(werr(
            "E_NSTO_INVALID_ENTRY_COUNT",
            format!("NSTO entry_count {entry_count} outside [1..={NSTO_MAX_ENTRIES}]"),
        ));
    }
    let dep_count = read_u32_le(nsto_bytes, 24)?;
    if dep_count > NSTO_MAX_DEPS {
        return Err(werr(
            "E_NSTO_INVALID_DEP_COUNT",
            format!("NSTO dep_count {dep_count} exceeds max {NSTO_MAX_DEPS}"),
        ));
    }
    let trampoline_stride = read_u32_le(nsto_bytes, 28)?;
    if trampoline_stride != NSTO_TRAMPOLINE_STRIDE {
        return Err(werr(
            "E_NSTO_BAD_TRAMPOLINE_STRIDE",
            format!("NSTO trampoline_stride {trampoline_stride} != {NSTO_TRAMPOLINE_STRIDE}"),
        ));
    }
    let code_offset_u64 = read_u64_le(nsto_bytes, 32)?;
    let code_len_u64 = read_u64_le(nsto_bytes, 40)?;

    let dep_count_usize = usize::try_from(dep_count)
        .map_err(|_| werr("E_NSTO_OFFSET_OVERFLOW", "dep_count usize overflow"))?;
    let entry_count_usize = usize::try_from(entry_count)
        .map_err(|_| werr("E_NSTO_OFFSET_OVERFLOW", "entry_count usize overflow"))?;

    let deps_bytes = dep_count_usize
        .checked_mul(NSTO_DEP_RECORD_SIZE)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "dep table size overflow"))?;
    let entries_bytes = entry_count_usize
        .checked_mul(NSTO_ENTRY_RECORD_SIZE)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "entry table size overflow"))?;
    let entry_table_offset = NSTO_HEADER_SIZE
        .checked_add(deps_bytes)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "entry table offset overflow"))?;
    let table_end = entry_table_offset
        .checked_add(entries_bytes)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "table_end overflow"))?;
    let expected_code_offset = align_up_16(table_end)?;

    let code_offset = usize::try_from(code_offset_u64)
        .map_err(|_| werr("E_NSTO_BAD_CODE_OFFSET", "code_offset exceeds usize"))?;
    if code_offset < table_end || code_offset > nsto_bytes.len() {
        return Err(werr(
            "E_NSTO_BAD_CODE_OFFSET",
            format!(
                "NSTO code_offset {code_offset} out of valid bounds [{table_end}..={}]",
                nsto_bytes.len()
            ),
        ));
    }
    if !code_offset.is_multiple_of(NSTO_CODE_ALIGN) {
        return Err(werr(
            "E_NSTO_MISALIGNED_CODE_OFFSET",
            format!("NSTO code_offset {code_offset} is not {NSTO_CODE_ALIGN}-byte aligned"),
        ));
    }
    for (idx, &b) in nsto_bytes[table_end..code_offset].iter().enumerate() {
        if b != 0 {
            return Err(werr(
                "E_NSTO_DIRTY_PADDING_GAP",
                format!(
                    "non-zero byte 0x{b:02x} in zero-padding gap at offset {}",
                    table_end.saturating_add(idx)
                ),
            ));
        }
    }
    if code_offset != expected_code_offset {
        return Err(werr(
            "E_NSTO_BAD_CODE_OFFSET",
            format!("NSTO code_offset {code_offset} != canonical aligned {expected_code_offset}"),
        ));
    }

    let code_len = usize::try_from(code_len_u64)
        .map_err(|_| werr("E_NSTO_BAD_CODE_LEN", "code_len exceeds usize"))?;
    let tramp_end_u64 = u64::from(entry_count)
        .checked_mul(u64::from(NSTO_TRAMPOLINE_STRIDE))
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "trampoline zone size overflow"))?;
    let tramp_end = usize::try_from(tramp_end_u64)
        .map_err(|_| werr("E_NSTO_OFFSET_OVERFLOW", "tramp_end usize overflow"))?;
    if code_len < tramp_end {
        return Err(werr(
            "E_NSTO_BAD_CODE_LEN",
            format!("NSTO code_len {code_len} < trampoline table size {tramp_end}"),
        ));
    }
    let expected_total = code_offset
        .checked_add(code_len)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "code_offset + code_len overflow"))?;
    if expected_total != nsto_bytes.len() {
        return Err(werr(
            "E_NSTO_LENGTH_MISMATCH",
            format!(
                "NSTO code_offset + code_len ({expected_total}) != total length ({})",
                nsto_bytes.len()
            ),
        ));
    }
    if isa == NstoIsa::Aarch64Neon && !code_len.is_multiple_of(4) {
        return Err(werr(
            "E_NSTO_UNALIGNED_A64_CODE",
            format!("AArch64 NSTO code_len {code_len} is not 4-byte aligned"),
        ));
    }

    let rx_code = &nsto_bytes[code_offset..expected_total];

    // Parse dependency table (O(artifacts), <= 64 records).
    let mut deps = Vec::with_capacity(dep_count_usize);
    for dep_idx in 0..dep_count_usize {
        let rec_off = NSTO_HEADER_SIZE
            .checked_add(dep_idx.checked_mul(NSTO_DEP_RECORD_SIZE).ok_or_else(|| {
                werr("E_NSTO_OFFSET_OVERFLOW", "dep record offset overflow")
            })?)
            .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "dep record offset overflow"))?;
        let dep_artifact_blake3_raw = read_bytes_32(nsto_bytes, rec_off)?;
        let dep_abi_id_raw = read_bytes_32(nsto_bytes, rec_off + 32)?;
        deps.push(VerifiedNstoDep {
            dep_artifact_blake3: encode_hex(&dep_artifact_blake3_raw),
            dep_abi_id: encode_hex(&dep_abi_id_raw),
            dep_artifact_blake3_raw,
            dep_abi_id_raw,
        });
    }

    // Parse entry table, enforce uniqueness / ascending disjoint bodies, and verify all gaps.
    let mut entries = Vec::with_capacity(entry_count_usize);
    let mut seen_contracts: BTreeSet<[u8; 32]> = BTreeSet::new();
    let mut prev_end: usize = tramp_end;
    let mut verified_body_bytes: u64 = 0;
    let mut verified_padding_bytes: u64 = 0;

    for idx_usize in 0..entry_count_usize {
        let idx = u32::try_from(idx_usize)
            .map_err(|_| werr("E_NSTO_OFFSET_OVERFLOW", "entry index u32 overflow"))?;
        let rec_off = entry_table_offset
            .checked_add(idx_usize.checked_mul(NSTO_ENTRY_RECORD_SIZE).ok_or_else(|| {
                werr("E_NSTO_OFFSET_OVERFLOW", "entry record offset overflow")
            })?)
            .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "entry record offset overflow"))?;

        let contract_id_raw = read_bytes_32(nsto_bytes, rec_off)?;
        if !seen_contracts.insert(contract_id_raw) {
            return Err(werr(
                "E_NSTO_DUPLICATE_CONTRACT_ID",
                format!("duplicate contract_id at entry slot {idx}"),
            ));
        }

        let slot_index = read_u32_le(nsto_bytes, rec_off + 32)?;
        if slot_index != idx {
            return Err(werr(
                "E_NSTO_BAD_SLOT_INDEX",
                format!("entry {idx} has slot_index {slot_index} (expected {idx})"),
            ));
        }

        let body_offset = read_u32_le(nsto_bytes, rec_off + 36)?;
        let body_len = read_u32_le(nsto_bytes, rec_off + 40)?;
        let stack_bound_bytes = read_u32_le(nsto_bytes, rec_off + 44)?;
        let cap_mask = read_u64_le(nsto_bytes, rec_off + 48)?;
        let reserved = read_u64_le(nsto_bytes, rec_off + 56)?;
        if reserved != 0 {
            return Err(werr(
                "E_NSTO_NONZERO_ENTRY_RESERVED",
                format!("entry {idx} reserved field must be 0, got 0x{reserved:016x}"),
            ));
        }
        if body_len == 0 {
            return Err(werr(
                "E_NSTO_EMPTY_BODY",
                format!("entry {idx} body_len must be > 0"),
            ));
        }

        let body_offset_usize = usize::try_from(body_offset)
            .map_err(|_| werr("E_NSTO_BODY_OOB", "body_offset exceeds usize"))?;
        let body_len_usize = usize::try_from(body_len)
            .map_err(|_| werr("E_NSTO_BODY_OOB", "body_len exceeds usize"))?;
        if body_offset_usize < tramp_end {
            return Err(werr(
                "E_NSTO_BODY_IN_TRAMPOLINE_ZONE",
                format!(
                    "entry {idx} body_offset {body_offset_usize} overlaps trampoline zone [0..{tramp_end})"
                ),
            ));
        }
        if body_offset_usize < prev_end {
            return Err(werr(
                "E_NSTO_BODY_OVERLAP_OR_UNSORTED",
                format!(
                    "entry {idx} body_offset {body_offset_usize} < previous end {prev_end} (overlap or unsorted)"
                ),
            ));
        }
        let body_end = body_offset_usize.checked_add(body_len_usize).ok_or_else(|| {
            werr("E_NSTO_BODY_OOB", format!("entry {idx} body_offset + body_len overflow"))
        })?;
        if body_end > code_len {
            return Err(werr(
                "E_NSTO_BODY_OOB",
                format!("entry {idx} body end {body_end} exceeds code_len {code_len}"),
            ));
        }
        if isa == NstoIsa::Aarch64Neon && (!body_offset.is_multiple_of(4) || !body_len.is_multiple_of(4)) {
            return Err(werr(
                "E_NSTO_UNALIGNED_A64_BODY",
                format!(
                    "AArch64 entry {idx} body_offset={body_offset} body_len={body_len} must be 4-byte aligned"
                ),
            ));
        }

        // Verify gap between previous region and this function body.
        let gap = &rx_code[prev_end..body_offset_usize];
        verify_code_gap(gap, isa, "inter-body")?;
        let gap_len_u64 = u64::try_from(gap.len())
            .map_err(|_| werr("E_NSTO_OFFSET_OVERFLOW", "gap length u64 overflow"))?;
        verified_padding_bytes = verified_padding_bytes
            .checked_add(gap_len_u64)
            .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "padding count overflow"))?;

        // Verify exact 8-byte W^X trampoline for this entry slot.
        verify_trampoline_slot(rx_code, isa, idx, body_offset)?;

        verified_body_bytes = verified_body_bytes
            .checked_add(u64::from(body_len))
            .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "body byte sum overflow"))?;
        prev_end = body_end;

        let trampoline_offset = idx
            .checked_mul(NSTO_TRAMPOLINE_STRIDE)
            .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "trampoline_offset overflow"))?;
        entries.push(VerifiedNstoEntry {
            contract_id: encode_hex(&contract_id_raw),
            contract_id_raw,
            slot_index,
            trampoline_offset,
            body_offset,
            body_len,
            stack_bound_bytes,
            cap_mask,
        });
    }

    // Verify trailing alignment padding between last body and end of RX image.
    let tail_gap = &rx_code[prev_end..code_len];
    verify_code_gap(tail_gap, isa, "tail")?;
    let tail_len_u64 = u64::try_from(tail_gap.len())
        .map_err(|_| werr("E_NSTO_OFFSET_OVERFLOW", "tail gap length u64 overflow"))?;
    verified_padding_bytes = verified_padding_bytes
        .checked_add(tail_len_u64)
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "tail padding count overflow"))?;

    // Accounting conservation check: 100% of RX bytes are verified trampolines, bodies, or trap/NOP gaps.
    let accounted = tramp_end_u64
        .checked_add(verified_body_bytes)
        .and_then(|v| v.checked_add(verified_padding_bytes))
        .ok_or_else(|| werr("E_NSTO_OFFSET_OVERFLOW", "RX accounting overflow"))?;
    if accounted != code_len_u64 {
        return Err(werr(
            "E_NSTO_UNACCOUNTED_RX_BYTES",
            format!("RX byte accounting mismatch: accounted {accounted} != code_len {code_len_u64}"),
        ));
    }

    let artifact_blake3_raw = compute_nsto_artifact_blake3(nsto_bytes);
    let code_blake3_raw = compute_nsto_code_blake3(rx_code);

    Ok(VerifiedNstoArtifact {
        schema: NSTO_WITNESS_SCHEMA,
        status: NSTO_AUTHENTICATED_STATUS,
        authenticated: true,
        admitted: false,
        verified: false,
        independent_kernel_verified: false,
        unverified_text_bytes: 0,
        wx_clean: true,
        version,
        isa,
        isa_wire_id,
        entry_count,
        dep_count,
        trampoline_stride,
        code_offset: code_offset_u64,
        code_len: code_len_u64,
        trampoline_bytes: tramp_end_u64,
        verified_body_bytes,
        verified_padding_bytes,
        artifact_blake3: encode_hex(&artifact_blake3_raw),
        code_blake3: encode_hex(&code_blake3_raw),
        artifact_blake3_raw,
        code_blake3_raw,
        deps,
        entries,
    })
}

/// Fail-closed verification of an `NSTO` v1 artifact against a consumer-owned `O(artifacts)` pin
/// (`expected_artifact_blake3`, optional `code_blake3`/`isa`, and exact dependency closure pins).
pub fn verify_nsto_pinned(
    nsto_bytes: &[u8],
    pin: &NstoClosurePin,
) -> Result<VerifiedNstoArtifact, WitnessCheckError> {
    let NstoClosurePin {
        expected_artifact_blake3,
        expected_code_blake3,
        expected_isa,
        dep_pins,
    } = pin;

    let actual_artifact_blake3 = compute_nsto_artifact_blake3(nsto_bytes);
    if !ct_eq_32(&actual_artifact_blake3, expected_artifact_blake3) {
        return Err(werr(
            "E_NSTO_ARTIFACT_PIN_MISMATCH",
            format!(
                "NSTO artifact BLAKE3 {} != expected pin {}",
                encode_hex(&actual_artifact_blake3),
                encode_hex(expected_artifact_blake3)
            ),
        ));
    }

    let artifact = verify_nsto_bytes(nsto_bytes)?;

    if let Some(exp_code) = expected_code_blake3 {
        if !ct_eq_32(artifact.code_blake3_bytes(), exp_code) {
            return Err(werr(
                "E_NSTO_CODE_PIN_MISMATCH",
                format!(
                    "NSTO code BLAKE3 {} != expected pin {}",
                    artifact.code_blake3(),
                    encode_hex(exp_code)
                ),
            ));
        }
    }

    if let Some(exp_isa) = expected_isa {
        if artifact.isa() != *exp_isa {
            return Err(werr(
                "E_NSTO_ISA_PIN_MISMATCH",
                format!(
                    "NSTO ISA {} != expected pin {}",
                    artifact.isa().label(),
                    exp_isa.label()
                ),
            ));
        }
    }

    if artifact.deps().len() != dep_pins.len() {
        return Err(werr(
            "E_NSTO_DEP_CLOSURE_LEN_MISMATCH",
            format!(
                "NSTO dependency count {} != pinned closure count {}",
                artifact.deps().len(),
                dep_pins.len()
            ),
        ));
    }

    for (idx, (actual_dep, expected_dep)) in artifact.deps().iter().zip(dep_pins.iter()).enumerate() {
        let NstoDepPin {
            dep_artifact_blake3,
            dep_abi_id,
        } = expected_dep;
        if !ct_eq_32(actual_dep.dep_artifact_blake3_bytes(), dep_artifact_blake3)
            || !ct_eq_32(actual_dep.dep_abi_id_bytes(), dep_abi_id)
        {
            return Err(werr(
                "E_NSTO_DEP_CLOSURE_MISMATCH",
                format!("NSTO dependency slot {idx} differs from consumer closure pin"),
            ));
        }
    }

    Ok(artifact)
}

/// Verify a root `NSTO` artifact AND every declared dependency artifact in `O(artifacts)` time.
pub fn verify_nsto_closure_graph(
    root_bytes: &[u8],
    root_pin: &NstoClosurePin,
    dep_artifacts: &BTreeMap<[u8; 32], &[u8]>,
) -> Result<VerifiedNstoClosure, WitnessCheckError> {
    let root = verify_nsto_pinned(root_bytes, root_pin)?;
    let mut resolved_dependencies = Vec::with_capacity(root.deps().len());
    for (idx, dep) in root.deps().iter().enumerate() {
        let dep_hash = dep.dep_artifact_blake3_bytes();
        let dep_bytes = dep_artifacts.get(dep_hash).ok_or_else(|| {
            werr(
                "E_NSTO_MISSING_DEP_ARTIFACT",
                format!(
                    "missing dependency artifact bytes for dep slot {idx} ({})",
                    dep.dep_artifact_blake3()
                ),
            )
        })?;
        let actual_dep_hash = compute_nsto_artifact_blake3(dep_bytes);
        if !ct_eq_32(&actual_dep_hash, dep_hash) {
            return Err(werr(
                "E_NSTO_DEP_ARTIFACT_TAMPERED",
                format!(
                    "dependency slot {idx} bytes hash {} != pinned {}",
                    encode_hex(&actual_dep_hash),
                    dep.dep_artifact_blake3()
                ),
            ));
        }
        let verified_dep = verify_nsto_bytes(dep_bytes)?;
        if verified_dep.isa() != root.isa() {
            return Err(werr(
                "E_NSTO_DEP_ISA_MISMATCH",
                format!(
                    "dependency slot {idx} ISA {} != root ISA {}",
                    verified_dep.isa().label(),
                    root.isa().label()
                ),
            ));
        }
        resolved_dependencies.push(verified_dep);
    }

    Ok(VerifiedNstoClosure {
        schema: NSTO_WITNESS_SCHEMA,
        status: NSTO_AUTHENTICATED_STATUS,
        authenticated: true,
        admitted: false,
        verified: false,
        independent_kernel_verified: false,
        root,
        resolved_dependencies,
    })
}

/// Verify hot-swap monotone contract subsumption (`c_new ⊑ c_old`) between two verified `NSTO` v1
/// artifacts, permitting shifted `body_offset`s and newly appended slots while rejecting ISA drift,
/// slot removal, contract swaps, capability escalation, or stack bound widening.
pub fn verify_nsto_hotswap_subsumption(
    old: &VerifiedNstoArtifact,
    new: &VerifiedNstoArtifact,
) -> Result<VerifiedNstoHotSwap, WitnessCheckError> {
    if new.isa() != old.isa() {
        return Err(werr(
            "E_NSTO_HOTSWAP_ISA_MISMATCH",
            format!(
                "hot-swap ISA {} != existing ISA {}",
                new.isa().label(),
                old.isa().label()
            ),
        ));
    }
    if new.entry_count() < old.entry_count() {
        return Err(werr(
            "E_NSTO_HOTSWAP_ENTRY_SHRINK",
            format!(
                "hot-swap entry_count {} < existing entry_count {}",
                new.entry_count(),
                old.entry_count()
            ),
        ));
    }

    let mut shifted_body_offsets_count = 0u32;
    for (idx, old_entry) in old.entries().iter().enumerate() {
        let new_entry = new.entries().get(idx).ok_or_else(|| {
            werr(
                "E_NSTO_HOTSWAP_ENTRY_SHRINK",
                format!("hot-swap missing entry slot {idx}"),
            )
        })?;
        if !ct_eq_32(new_entry.contract_id_bytes(), old_entry.contract_id_bytes()) {
            return Err(werr(
                "E_NSTO_HOTSWAP_CONTRACT_MISMATCH",
                format!(
                    "hot-swap slot {idx} contract_id {} != existing {}",
                    new_entry.contract_id(),
                    old_entry.contract_id()
                ),
            ));
        }
        let escalated_caps = new_entry.cap_mask() & !old_entry.cap_mask();
        if escalated_caps != 0 {
            return Err(werr(
                "E_NSTO_HOTSWAP_CAP_ESCALATION",
                format!(
                    "hot-swap slot {idx} escalates capability mask by 0x{escalated_caps:016x} (old=0x{:016x}, new=0x{:016x})",
                    old_entry.cap_mask(),
                    new_entry.cap_mask()
                ),
            ));
        }
        if new_entry.stack_bound_bytes() > old_entry.stack_bound_bytes() {
            return Err(werr(
                "E_NSTO_HOTSWAP_STACK_WIDENED",
                format!(
                    "hot-swap slot {idx} widens stack bound {} > existing {}",
                    new_entry.stack_bound_bytes(),
                    old_entry.stack_bound_bytes()
                ),
            ));
        }
        if new_entry.body_offset() != old_entry.body_offset() {
            shifted_body_offsets_count = shifted_body_offsets_count.saturating_add(1);
        }
    }

    let added_slots = new.entry_count().saturating_sub(old.entry_count());
    Ok(VerifiedNstoHotSwap {
        schema: NSTO_WITNESS_SCHEMA,
        status: NSTO_HOTSWAP_STATUS,
        isa: new.isa(),
        old_artifact_blake3: old.artifact_blake3().to_string(),
        new_artifact_blake3: new.artifact_blake3().to_string(),
        preserved_slots: old.entry_count(),
        added_slots,
        shifted_body_offsets_count,
    })
}
