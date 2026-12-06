#![forbid(unsafe_code)]
//! Final-ELF Hardware-Bridge Control-Flow Closure & Monotonic Ratchet Gate.
//!
//! Operates directly on immutable, Verus-validated `&LoaderImage<StaticPvh>` bytes
//! (NEVER Rust source, NEVER grep, NEVER section headers, NEVER untrusted emitter flags):
//!
//! 1. Decodes every x86-64 (and optional declared 32-bit PVH boot stub) instruction inside
//!    the hardware bridge RX range on exact instruction boundaries, rejecting truncated,
//!    unclassified, or mid-instruction-targeted code.
//! 2. Enforces Astra's 4 final-ELF bridge invariants:
//!    - `bridge_to_nonroot_subsystem_edges == 0` (`E_BRIDGE_DIRECT_SUBSYSTEM_CALL`),
//!    - Single application entry point: every exit from the bridge targets ONLY exact
//!      `os_step_vaddr` (`E_BRIDGE_UNAPPROVED_EXIT_TARGET`),
//!    - Zero indirect control transfers (`0xFF /2..5`, `syscall`, `sysenter`, `int`, `retf`,
//!      far `call`) (`E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN`),
//!    - Zero unclassified executable ranges (`E_BRIDGE_UNCLASSIFIED_RX_BYTES`), plus zero
//!      fallthrough out of bridge bounds (`E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS`).
//! 3. Enforces two independent monotonic ratchets (`evaluate_bridge_and_coverage_ratchets`):
//!    - Ratchet 1: `bridge_to_nonroot_subsystem_edges == 0` (NEVER traded for fewer bytes).
//!    - Ratchet 2: `unverified_rx_bytes = |mapped executable loader-view bytes - union(exact PCC-proven body ranges)|`
//!      MUST satisfy BOTH `<= policy.frozen_ceiling` AND `<= predecessor.unverified_rx_bytes`
//!      (strict `<` when `require_strict_reduction` is set), verified strictly against an
//!      authenticated predecessor digest.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use noble_pcc_core::elf64_loader::{
    ELF64_PHENTSIZE, PAGE_SIZE, PF_X, parse_elf64_header, read_u32_le, read_u64_le,
};
use noble_pcc_core::interval_math::{
    HalfOpenInterval, ensure_ranges_disjoint, interval_contained_in_canonical,
    merge_sorted_intervals_in_place, range_end_checked, validate_canonical_intervals,
};

use crate::linkset::CertifiedRootGraph;
use crate::loader_image::{LoaderImage, RxRange, StaticPvh};

const PT_NOTE: u32 = 4;
const XEN_ELFNOTE_PHYS32_ENTRY: u32 = 18;
const XEN_NOTE_OWNER: &[u8; 4] = b"Xen\0";

const BRIDGE_WITNESS_DOMAIN: &str = "noble-pcc-bridge-audit-witness/v1";
const PREDECESSOR_BASELINE_DOMAIN: &str = "noble-pcc-ratchet-predecessor/v1";
const RATCHET_VERDICT_DOMAIN: &str = "noble-pcc-ratchet-verdict/v1";

// ---------------------------------------------------------------------------
// Exact Fail-Closed Error Codes
// ---------------------------------------------------------------------------

pub const E_BRIDGE_DIRECT_SUBSYSTEM_CALL: &str = "E_BRIDGE_DIRECT_SUBSYSTEM_CALL";
pub const E_BRIDGE_UNAPPROVED_EXIT_TARGET: &str = "E_BRIDGE_UNAPPROVED_EXIT_TARGET";
pub const E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN: &str = "E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN";
pub const E_BRIDGE_UNCLASSIFIED_RX_BYTES: &str = "E_BRIDGE_UNCLASSIFIED_RX_BYTES";
pub const E_BRIDGE_UNCLASSIFIED_INSTRUCTION: &str = "E_BRIDGE_UNCLASSIFIED_INSTRUCTION";
pub const E_BRIDGE_TRUNCATED_INSTRUCTION: &str = "E_BRIDGE_TRUNCATED_INSTRUCTION";
pub const E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS: &str = "E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS";
pub const E_BRIDGE_UNALIGNED_TARGET: &str = "E_BRIDGE_UNALIGNED_TARGET";
pub const E_BRIDGE_ROOT_UNREACHABLE: &str = "E_BRIDGE_ROOT_UNREACHABLE";
pub const E_BRIDGE_ENTRY_MISMATCH: &str = "E_BRIDGE_ENTRY_MISMATCH";
pub const E_BRIDGE_OVERLAPPING_REGIONS: &str = "E_BRIDGE_OVERLAPPING_REGIONS";
pub const E_BRIDGE_INVALID_POLICY: &str = "E_BRIDGE_INVALID_POLICY";

pub const E_RATCHET_UNVERIFIED_RX_REGRESSION: &str = "E_RATCHET_UNVERIFIED_RX_REGRESSION";
pub const E_RATCHET_STRICT_REDUCTION_REQUIRED: &str = "E_RATCHET_STRICT_REDUCTION_REQUIRED";
pub const E_RATCHET_CEILING_EXCEEDED: &str = "E_RATCHET_CEILING_EXCEEDED";
pub const E_RATCHET_PREDECESSOR_TAMPERED: &str = "E_RATCHET_PREDECESSOR_TAMPERED";
pub const E_RATCHET_UNAUTHENTICATED_PREDECESSOR: &str = "E_RATCHET_UNAUTHENTICATED_PREDECESSOR";
pub const E_RATCHET_PROFILE_MISMATCH: &str = "E_RATCHET_PROFILE_MISMATCH";
pub const E_RATCHET_SELF_BASELINE_FORBIDDEN: &str = "E_RATCHET_SELF_BASELINE_FORBIDDEN";

// ---------------------------------------------------------------------------
// Public Input & Diagnostic Types
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeAuditError {
    pub code: &'static str,
    pub message: String,
    pub offending_vaddr: Option<u64>,
    pub offending_target: Option<u64>,
}

impl BridgeAuditError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            offending_vaddr: None,
            offending_target: None,
        }
    }

    pub fn with_addrs(
        code: &'static str,
        message: impl Into<String>,
        offending_vaddr: Option<u64>,
        offending_target: Option<u64>,
    ) -> Self {
        Self {
            code,
            message: message.into(),
            offending_vaddr,
            offending_target,
        }
    }
}

impl fmt::Display for BridgeAuditError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for BridgeAuditError {}

/// Half-open virtual-address range `[start, start + len)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VaddrRange {
    pub start: u64,
    pub len: u64,
}

impl VaddrRange {
    pub const fn new(start: u64, len: u64) -> Self {
        Self { start, len }
    }

    pub fn checked_end(&self) -> Option<u64> {
        range_end_checked(self.start, self.len)
    }

    pub fn contains_addr(&self, addr: u64) -> bool {
        match self.checked_end() {
            Some(end) => self.len > 0 && self.start <= addr && addr < end,
            None => false,
        }
    }

    fn to_half_open(self) -> Result<HalfOpenInterval, BridgeAuditError> {
        if self.len == 0 {
            return Err(BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("zero-length range at 0x{:x}", self.start),
            ));
        }
        let hi = self.checked_end().ok_or_else(|| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("range [0x{:x}..+0x{:x}) overflowed u64", self.start, self.len),
            )
        })?;
        Ok(HalfOpenInterval { lo: self.start, hi })
    }
}

/// One decoded x86-64 direct near `call rel32` (`0xE8`) instruction inside an immutable ELF.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodedElfCallSite {
    pub call_insn_vaddr: u64,
    pub next_vaddr: u64,
    pub disp32: i32,
    pub target_vaddr: u64,
}

/// Independently declared hardware-bridge & RX-layout policy audited against `&LoaderImage<StaticPvh>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgePolicy {
    /// PVH boot entry virtual address (MUST match ELF `e_entry` and any Xen `PHYS32_ENTRY` note).
    pub pvh_boot_entry_vaddr: u64,
    /// Optional 32-bit protected-mode PVH boot prefix `[start, end)` at the start of `bridge_rx_range`,
    /// terminating in a direct `0xEA` far jump into 64-bit long mode inside `bridge_rx_range`.
    pub pm32_boot_range: Option<VaddrRange>,
    /// Every 64-bit IDT exception/IRQ vector entry virtual address inside `bridge_rx_range`.
    pub idt_entry_vaddrs: Vec<u64>,
    /// Contiguous hardware-bridge executable range inside a file-backed `PF_R | PF_X` segment.
    pub bridge_rx_range: VaddrRange,
    /// Single approved application root entry virtual address (`os_step`), MUST equal `root_rx_range.start`.
    pub os_step_vaddr: u64,
    /// Executable byte range of the certified root node (`os_step`).
    pub root_rx_range: VaddrRange,
    /// Exact admitted non-root subsystem RX ranges inside the certified graph.
    /// Any control transfer from the bridge into ANY byte of these ranges FAILS CLOSED with
    /// `E_BRIDGE_DIRECT_SUBSYSTEM_CALL`, even when `os_step_vaddr` sits elsewhere in the ELF.
    pub admitted_nonroot_ranges: Vec<VaddrRange>,
    /// Exact PCC-proven executable body ranges used for `unverified_rx_bytes` accounting.
    /// Every range MUST be contained in `root_rx_range ∪ admitted_nonroot_ranges` and strictly
    /// disjoint from `bridge_rx_range`.
    pub proven_body_ranges: Vec<VaddrRange>,
    /// Whether inter-slot gaps in `PF_X` segments filled strictly with `0xCC` (`int3`) trap bytes
    /// are permitted as classified non-code trap sleds (still counted in `unverified_rx_bytes`).
    pub allow_int3_trap_padding: bool,
}

/// Hardware-bridge entry parameters when auditing directly against a [`CertifiedRootGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeEntrySpec {
    pub pvh_boot_entry_vaddr: u64,
    pub pm32_boot_range: Option<VaddrRange>,
    pub idt_entry_vaddrs: Vec<u64>,
    pub bridge_rx_range: VaddrRange,
    pub allow_int3_trap_padding: bool,
}

/// Private-constructor witness certifying final-ELF hardware-bridge control-flow closure.
///
/// - ALL fields are private.
/// - Intentionally does NOT implement `Deserialize` or `Default`.
/// - Minted ONLY by [`audit_bridge_closure`] / [`audit_bridge_against_certified_graph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeAuditWitness {
    image_blake3: [u8; 32],
    image_generation: u64,
    pvh_boot_entry_vaddr: u64,
    os_step_vaddr: u64,
    bridge_rx_range: RxRange,
    decoded_bridge_insns: usize,
    reachable_bridge_insns: usize,
    bridge_to_root_edges: usize,
    bridge_to_nonroot_subsystem_edges: usize,
    total_exec_mapped_bytes: u64,
    total_exec_memsz_bytes: u64,
    total_exec_filesz_bytes: u64,
    proven_body_bytes: u64,
    unverified_rx_bytes: u64,
    witness_blake3: [u8; 32],
    _sealed: (),
}

impl BridgeAuditWitness {
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn pvh_boot_entry_vaddr(&self) -> u64 {
        self.pvh_boot_entry_vaddr
    }

    pub fn os_step_vaddr(&self) -> u64 {
        self.os_step_vaddr
    }

    pub fn bridge_rx_range(&self) -> &RxRange {
        &self.bridge_rx_range
    }

    pub fn decoded_bridge_insns(&self) -> usize {
        self.decoded_bridge_insns
    }

    pub fn reachable_bridge_insns(&self) -> usize {
        self.reachable_bridge_insns
    }

    pub fn bridge_to_root_edges(&self) -> usize {
        self.bridge_to_root_edges
    }

    pub fn bridge_to_nonroot_subsystem_edges(&self) -> usize {
        self.bridge_to_nonroot_subsystem_edges
    }

    pub fn total_exec_mapped_bytes(&self) -> u64 {
        self.total_exec_mapped_bytes
    }

    pub fn total_exec_memsz_bytes(&self) -> u64 {
        self.total_exec_memsz_bytes
    }

    pub fn total_exec_filesz_bytes(&self) -> u64 {
        self.total_exec_filesz_bytes
    }

    pub fn proven_body_bytes(&self) -> u64 {
        self.proven_body_bytes
    }

    pub fn unverified_rx_bytes(&self) -> u64 {
        self.unverified_rx_bytes
    }

    pub fn witness_blake3(&self) -> [u8; 32] {
        self.witness_blake3
    }
}

/// Historical predecessor release baseline for monotonic ratchet comparison.
///
/// MUST be authenticated against `RatchetPolicy::expected_predecessor_baseline_blake3`
/// before any comparison is trusted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PredecessorBaseline {
    pub profile_id: String,
    pub predecessor_image_blake3: [u8; 32],
    pub predecessor_witness_blake3: [u8; 32],
    pub total_exec_mapped_bytes: u64,
    pub proven_body_bytes: u64,
    pub unverified_rx_bytes: u64,
    pub bridge_to_nonroot_subsystem_edges: usize,
    pub baseline_blake3: [u8; 32],
}

impl PredecessorBaseline {
    /// Compute canonical domain-separated BLAKE3 over EVERY field (ZERO `..` wildcards).
    pub fn compute_digest(
        profile_id: &str,
        predecessor_image_blake3: &[u8; 32],
        predecessor_witness_blake3: &[u8; 32],
        total_exec_mapped_bytes: u64,
        proven_body_bytes: u64,
        unverified_rx_bytes: u64,
        bridge_to_nonroot_subsystem_edges: usize,
    ) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(PREDECESSOR_BASELINE_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&(profile_id.len() as u64).to_le_bytes());
        h.update(profile_id.as_bytes());
        h.update(&[0u8]);
        h.update(predecessor_image_blake3);
        h.update(predecessor_witness_blake3);
        h.update(&total_exec_mapped_bytes.to_le_bytes());
        h.update(&proven_body_bytes.to_le_bytes());
        h.update(&unverified_rx_bytes.to_le_bytes());
        h.update(&(bridge_to_nonroot_subsystem_edges as u64).to_le_bytes());
        *h.finalize().as_bytes()
    }

    /// Construct a `PredecessorBaseline` directly from a prior admitted [`BridgeAuditWitness`].
    pub fn from_witness(profile_id: impl Into<String>, witness: &BridgeAuditWitness) -> Self {
        let profile_id = profile_id.into();
        let predecessor_image_blake3 = witness.image_blake3();
        let predecessor_witness_blake3 = witness.witness_blake3();
        let total_exec_mapped_bytes = witness.total_exec_mapped_bytes();
        let proven_body_bytes = witness.proven_body_bytes();
        let unverified_rx_bytes = witness.unverified_rx_bytes();
        let bridge_to_nonroot_subsystem_edges = witness.bridge_to_nonroot_subsystem_edges();
        let baseline_blake3 = Self::compute_digest(
            &profile_id,
            &predecessor_image_blake3,
            &predecessor_witness_blake3,
            total_exec_mapped_bytes,
            proven_body_bytes,
            unverified_rx_bytes,
            bridge_to_nonroot_subsystem_edges,
        );
        Self {
            profile_id,
            predecessor_image_blake3,
            predecessor_witness_blake3,
            total_exec_mapped_bytes,
            proven_body_bytes,
            unverified_rx_bytes,
            bridge_to_nonroot_subsystem_edges,
            baseline_blake3,
        }
    }
}

/// Frozen ratchet policy pinned independently of the candidate branch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RatchetPolicy {
    pub profile_id: String,
    pub frozen_ceiling: u64,
    pub require_strict_reduction: bool,
    pub expected_predecessor_baseline_blake3: [u8; 32],
}

/// Private-constructor verdict certifying BOTH independent monotonic ratchets passed.
///
/// - ALL fields are private.
/// - Intentionally does NOT implement `Deserialize` or `Default`.
/// - Minted ONLY by [`evaluate_bridge_and_coverage_ratchets`] / [`evaluate_ratchets_from_witness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RatchetVerdict {
    profile_id: String,
    candidate_image_blake3: [u8; 32],
    candidate_witness_blake3: [u8; 32],
    predecessor_baseline_blake3: [u8; 32],
    bridge_to_nonroot_subsystem_edges: usize,
    total_exec_mapped_bytes: u64,
    proven_body_bytes: u64,
    unverified_rx_bytes: u64,
    predecessor_unverified_rx_bytes: u64,
    frozen_ceiling: u64,
    delta_vs_predecessor: i64,
    strict_reduction_satisfied: bool,
    verdict_blake3: [u8; 32],
    _sealed: (),
}

impl RatchetVerdict {
    pub fn profile_id(&self) -> &str {
        &self.profile_id
    }

    pub fn candidate_image_blake3(&self) -> [u8; 32] {
        self.candidate_image_blake3
    }

    pub fn candidate_witness_blake3(&self) -> [u8; 32] {
        self.candidate_witness_blake3
    }

    pub fn predecessor_baseline_blake3(&self) -> [u8; 32] {
        self.predecessor_baseline_blake3
    }

    pub fn bridge_to_nonroot_subsystem_edges(&self) -> usize {
        self.bridge_to_nonroot_subsystem_edges
    }

    pub fn total_exec_mapped_bytes(&self) -> u64 {
        self.total_exec_mapped_bytes
    }

    pub fn proven_body_bytes(&self) -> u64 {
        self.proven_body_bytes
    }

    pub fn unverified_rx_bytes(&self) -> u64 {
        self.unverified_rx_bytes
    }

    pub fn predecessor_unverified_rx_bytes(&self) -> u64 {
        self.predecessor_unverified_rx_bytes
    }

    pub fn frozen_ceiling(&self) -> u64 {
        self.frozen_ceiling
    }

    pub fn delta_vs_predecessor(&self) -> i64 {
        self.delta_vs_predecessor
    }

    pub fn strict_reduction_satisfied(&self) -> bool {
        self.strict_reduction_satisfied
    }

    pub fn verdict_blake3(&self) -> [u8; 32] {
        self.verdict_blake3
    }
}

// ---------------------------------------------------------------------------
// Restricted Exact x86-64 / Boot-Mode32 Instruction Decoder
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DecodeMode {
    Mode32Boot,
    Mode64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InsnControl {
    /// Non-branching instruction that always falls through to `vaddr + len`.
    Fallthrough,
    /// Direct near `call rel32` (`0xE8`): transfers to `target` and returns to `vaddr + len`.
    DirectCall { disp32: i32, target: u64 },
    /// Direct unconditional jump (`0xE9` / `0xEB`): transfers ONLY to `target` (no fallthrough).
    DirectJump { target: u64 },
    /// Direct conditional branch (`0x70..=0x7F`, `0x0F 0x80..=0x8F`, `0xE0..=0xE3`).
    ConditionalBranch { target: u64 },
    /// Direct 32-bit far jump (`0xEA off32 sel16`) transitioning from `Mode32Boot` -> `Mode64`.
    FarJump32To64 { target: u64, selector: u16 },
    /// Near `ret` (`0xC3`), `iretq` (`0x48 0xCF`), or `hlt` (`0xF4`) terminator.
    Terminator,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DecodedInsn {
    vaddr: u64,
    len: usize,
    mode: DecodeMode,
    control: InsnControl,
}

fn read_i8(bytes: &[u8], off: usize, vaddr: u64) -> Result<i8, BridgeAuditError> {
    bytes
        .get(off)
        .copied()
        .map(|b| b as i8)
        .ok_or_else(|| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_TRUNCATED_INSTRUCTION,
                format!("truncated rel8/imm8 operand at 0x{vaddr:x}"),
                Some(vaddr),
                None,
            )
        })
}

fn read_i32_le_checked(bytes: &[u8], off: usize, vaddr: u64) -> Result<i32, BridgeAuditError> {
    let raw = read_u32_le(bytes, off).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_TRUNCATED_INSTRUCTION,
            format!("truncated rel32/imm32 operand at 0x{vaddr:x}"),
            Some(vaddr),
            None,
        )
    })?;
    Ok(raw as i32)
}

fn ensure_len(bytes: &[u8], off: usize, need: usize, vaddr: u64) -> Result<usize, BridgeAuditError> {
    let end = off.checked_add(need).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_TRUNCATED_INSTRUCTION,
            format!("instruction length overflow at 0x{vaddr:x}"),
            Some(vaddr),
            None,
        )
    })?;
    if end > bytes.len() {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_TRUNCATED_INSTRUCTION,
            format!(
                "truncated instruction at 0x{vaddr:x}: need {need} more byte(s) at offset {off}, slice len {}",
                bytes.len()
            ),
            Some(vaddr),
            None,
        ));
    }
    Ok(end)
}

/// Exact ModRM + SIB + displacement decoder for x86-64 / 32-bit flat addressing (no `0x67` prefix).
/// Returns `(mod_bits, reg, rm, next_offset)`.
fn decode_modrm(
    bytes: &[u8],
    off: usize,
    vaddr: u64,
) -> Result<(u8, u8, u8, usize), BridgeAuditError> {
    let modrm = *bytes.get(off).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_TRUNCATED_INSTRUCTION,
            format!("truncated ModRM byte at 0x{vaddr:x}"),
            Some(vaddr),
            None,
        )
    })?;
    let mod_bits = (modrm >> 6) & 0x03;
    let reg = (modrm >> 3) & 0x07;
    let rm = modrm & 0x07;
    let mut cur = off + 1;

    match mod_bits {
        3 => {}
        0 => {
            if rm == 4 {
                let sib = *bytes.get(cur).ok_or_else(|| {
                    BridgeAuditError::with_addrs(
                        E_BRIDGE_TRUNCATED_INSTRUCTION,
                        format!("truncated SIB byte at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    )
                })?;
                cur += 1;
                if (sib & 0x07) == 5 {
                    cur = ensure_len(bytes, cur, 4, vaddr)?;
                }
            } else if rm == 5 {
                cur = ensure_len(bytes, cur, 4, vaddr)?;
            }
        }
        1 => {
            if rm == 4 {
                cur = ensure_len(bytes, cur, 1, vaddr)?;
            }
            cur = ensure_len(bytes, cur, 1, vaddr)?;
        }
        2 => {
            if rm == 4 {
                cur = ensure_len(bytes, cur, 1, vaddr)?;
            }
            cur = ensure_len(bytes, cur, 4, vaddr)?;
        }
        _ => unreachable!(),
    }

    Ok((mod_bits, reg, rm, cur))
}

fn checked_rel_target(
    insn_vaddr: u64,
    insn_len: usize,
    rel: i64,
) -> Result<u64, BridgeAuditError> {
    let next = insn_vaddr.checked_add(insn_len as u64).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_UNAPPROVED_EXIT_TARGET,
            format!("instruction next_vaddr overflow at 0x{insn_vaddr:x}"),
            Some(insn_vaddr),
            None,
        )
    })?;
    next.checked_add_signed(rel).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_UNAPPROVED_EXIT_TARGET,
            format!(
                "relative branch target wraparound at 0x{insn_vaddr:x} (next=0x{next:x}, rel={rel})"
            ),
            Some(insn_vaddr),
            None,
        )
    })
}

fn imm16_or_32_size(has_66: bool, rex_w: bool) -> usize {
    if has_66 && !rex_w {
        2
    } else {
        4
    }
}

/// Decode ONE x86-64 (or 32-bit boot) instruction at `bytes[start..]` corresponding to `vaddr`.
/// Fails closed on ANY indirect transfer, forbidden privilege transfer, duplicate prefix,
/// truncated encoding, or unclassified opcode.
fn decode_one_insn(
    bytes: &[u8],
    start: usize,
    vaddr: u64,
    mode: DecodeMode,
) -> Result<DecodedInsn, BridgeAuditError> {
    let mut cur = start;
    let mut has_66 = false;
    let mut has_f3 = false;

    // Parse legacy prefixes (at most one 0x66 and one 0xF3; reject all segment/addr-size/lock/f2).
    loop {
        let b = *bytes.get(cur).ok_or_else(|| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_TRUNCATED_INSTRUCTION,
                format!("unexpected end of buffer while decoding prefixes at 0x{vaddr:x}"),
                Some(vaddr),
                None,
            )
        })?;
        match b {
            0x66 => {
                if has_66 {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                        format!("duplicate 0x66 prefix at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    ));
                }
                has_66 = true;
                cur += 1;
            }
            0xF3 => {
                if has_f3 {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                        format!("duplicate 0xF3 prefix at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    ));
                }
                has_f3 = true;
                cur += 1;
            }
            0x26 | 0x2E | 0x36 | 0x3E | 0x64 | 0x65 | 0x67 | 0xF0 | 0xF2 => {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden legacy prefix 0x{b:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            _ => break,
        }
    }

    // Optional single REX prefix in 64-bit mode only.
    let mut rex: Option<u8> = None;
    if mode == DecodeMode::Mode64 {
        let b = *bytes.get(cur).ok_or_else(|| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_TRUNCATED_INSTRUCTION,
                format!("truncated opcode after prefix at 0x{vaddr:x}"),
                Some(vaddr),
                None,
            )
        })?;
        if (0x40..=0x4F).contains(&b) {
            rex = Some(b);
            cur += 1;
        }
    }
    let rex_w = rex.is_some_and(|r| (r & 0x08) != 0);
    if has_66 && rex_w {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
            format!("ambiguous combined 0x66 + REX.W prefix at 0x{vaddr:x}"),
            Some(vaddr),
            None,
        ));
    }

    let op = *bytes.get(cur).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_TRUNCATED_INSTRUCTION,
            format!("truncated primary opcode at 0x{vaddr:x}"),
            Some(vaddr),
            None,
        )
    })?;
    cur += 1;

    let (end, control) = match op {
        // Explicit forbidden indirect / privilege control transfers
        0x9A | 0xC2 | 0xCA | 0xCB | 0xCD | 0xCE => {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN,
                format!("forbidden indirect/far/interrupt transfer opcode 0x{op:02x} at 0x{vaddr:x}"),
                Some(vaddr),
                None,
            ));
        }

        // Direct near CALL rel32 (`0xE8`)
        0xE8 => {
            if has_66 || has_f3 || rex.is_some() {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on CALL rel32 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let disp32 = read_i32_le_checked(bytes, cur, vaddr)?;
            let end = cur + 4;
            let len = end - start;
            let target = checked_rel_target(vaddr, len, i64::from(disp32))?;
            (end, InsnControl::DirectCall { disp32, target })
        }

        // Direct near JMP rel32 (`0xE9`)
        0xE9 => {
            if has_66 || has_f3 || rex.is_some() {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on JMP rel32 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let disp32 = read_i32_le_checked(bytes, cur, vaddr)?;
            let end = cur + 4;
            let len = end - start;
            let target = checked_rel_target(vaddr, len, i64::from(disp32))?;
            (end, InsnControl::DirectJump { target })
        }

        // Direct 32-bit far JMP ptr16:32 (`0xEA`) — ONLY permitted in Mode32Boot!
        0xEA => {
            if mode != DecodeMode::Mode32Boot || has_66 || has_f3 || rex.is_some() {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN,
                    format!("far jump 0xEA forbidden outside 32-bit PVH boot prefix at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let off32 = read_u32_le(bytes, cur).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_TRUNCATED_INSTRUCTION,
                    format!("truncated 0xEA far jump offset at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            let sel_lo = *bytes.get(cur + 4).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_TRUNCATED_INSTRUCTION,
                    format!("truncated 0xEA selector at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            let sel_hi = *bytes.get(cur + 5).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_TRUNCATED_INSTRUCTION,
                    format!("truncated 0xEA selector at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            let selector = u16::from_le_bytes([sel_lo, sel_hi]);
            (
                cur + 6,
                InsnControl::FarJump32To64 {
                    target: u64::from(off32),
                    selector,
                },
            )
        }

        // Short unconditional JMP rel8 (`0xEB`)
        0xEB => {
            if has_66 || has_f3 || rex.is_some() {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on JMP rel8 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let rel8 = read_i8(bytes, cur, vaddr)?;
            let end = cur + 1;
            let len = end - start;
            let target = checked_rel_target(vaddr, len, i64::from(rel8))?;
            (end, InsnControl::DirectJump { target })
        }

        // Short conditional Jcc rel8 (`0x70..=0x7F`) and LOOP/JRCXZ rel8 (`0xE0..=0xE3`)
        0x70..=0x7F | 0xE0..=0xE3 => {
            if has_66 || has_f3 || rex.is_some() {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on short branch 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let rel8 = read_i8(bytes, cur, vaddr)?;
            let end = cur + 1;
            let len = end - start;
            let target = checked_rel_target(vaddr, len, i64::from(rel8))?;
            (end, InsnControl::ConditionalBranch { target })
        }

        // Near RET (`0xC3`)
        0xC3 => {
            if has_66 || has_f3 || rex.is_some() {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on RET at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Terminator)
        }

        // IRETQ (`0x48 0xCF`) in 64-bit mode ONLY
        0xCF => {
            if mode != DecodeMode::Mode64 || has_66 || has_f3 || rex != Some(0x48) {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("0xCF requires exact 64-bit iretq (`0x48 0xCF`) at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Terminator)
        }

        // HLT (`0xF4`)
        0xF4 => {
            if has_66 || has_f3 || rex.is_some() {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on HLT at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Terminator)
        }

        // Group 5 (`0xFF`): INC/DEC/PUSH allowed; CALL/JMP r/m (/2, /3, /4, /5) FORBIDDEN!
        0xFF => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0xFF at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_mod_bits, reg, _rm, next) = decode_modrm(bytes, cur, vaddr)?;
            match reg {
                0 | 1 | 6 => (next, InsnControl::Fallthrough),
                2..=5 => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN,
                        format!("forbidden indirect control transfer `0xFF /{reg}` at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    ));
                }
                _ => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                        format!("undefined 0xFF /{reg} opcode at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    ));
                }
            }
        }

        // Group 4 (`0xFE`): INC/DEC r/m8
        0xFE => {
            if has_66 || has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on 0xFE at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_mod_bits, reg, _rm, next) = decode_modrm(bytes, cur, vaddr)?;
            if reg > 1 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("undefined 0xFE /{reg} opcode at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (next, InsnControl::Fallthrough)
        }

        // Standard ALU r/m,r / r,r/m / AL,imm8 / rAX,imm16/32
        0x00..=0x05
        | 0x08..=0x0D
        | 0x10..=0x15
        | 0x18..=0x1D
        | 0x20..=0x25
        | 0x28..=0x2D
        | 0x30..=0x35
        | 0x38..=0x3D => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on ALU 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            match op & 0x07 {
                0..=3 => {
                    let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
                    (next, InsnControl::Fallthrough)
                }
                4 => (ensure_len(bytes, cur, 1, vaddr)?, InsnControl::Fallthrough),
                5 => (
                    ensure_len(bytes, cur, imm16_or_32_size(has_66, rex_w), vaddr)?,
                    InsnControl::Fallthrough,
                ),
                _ => unreachable!(),
            }
        }

        // PUSH/POP reg (`0x50..=0x5F`)
        0x50..=0x5F => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on push/pop 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Fallthrough)
        }

        // PUSH imm32 (`0x68`), PUSH imm8 (`0x6A`)
        0x68 => {
            if has_66 || has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on PUSH imm32 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (ensure_len(bytes, cur, 4, vaddr)?, InsnControl::Fallthrough)
        }
        0x6A => {
            if has_66 || has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on PUSH imm8 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (ensure_len(bytes, cur, 1, vaddr)?, InsnControl::Fallthrough)
        }

        // IMUL r, r/m, imm32 (`0x69`) and IMUL r, r/m, imm8 (`0x6B`)
        0x69 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on IMUL at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
            (
                ensure_len(bytes, next, imm16_or_32_size(has_66, rex_w), vaddr)?,
                InsnControl::Fallthrough,
            )
        }
        0x6B => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on IMUL imm8 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
            (ensure_len(bytes, next, 1, vaddr)?, InsnControl::Fallthrough)
        }

        // Group 1 ALU r/m, imm (`0x80`, `0x81`, `0x83`)
        0x80 | 0x83 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
            (ensure_len(bytes, next, 1, vaddr)?, InsnControl::Fallthrough)
        }
        0x81 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0x81 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
            (
                ensure_len(bytes, next, imm16_or_32_size(has_66, rex_w), vaddr)?,
                InsnControl::Fallthrough,
            )
        }

        // TEST / XCHG / MOV / LEA (`0x84..=0x8B`, `0x8D`)
        0x84..=0x8B | 0x8D => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
            (next, InsnControl::Fallthrough)
        }

        // MOV Sreg, r/m16 (`0x8E`): reject invalid Sreg encodings (`reg == 1` CS or `reg >= 6`)
        0x8E => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0x8E at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
            if reg == 1 || reg >= 6 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("invalid MOV Sreg encoding reg={reg} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (next, InsnControl::Fallthrough)
        }

        // NOP / PAUSE (`0x90`, `0xF3 0x90`), XCHG rAX, r (`0x91..=0x97`), CDQ/CQO (`0x99`)
        0x90 => (cur, InsnControl::Fallthrough),
        0x91..=0x97 | 0x99 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Fallthrough)
        }

        // String ops (`movsb/q`, `stosb/d/q`, `lodsb/d/q`) — optional REP (`0xF3`)
        0xA4 | 0xA5 | 0xAA | 0xAB | 0xAC | 0xAD => (cur, InsnControl::Fallthrough),

        // TEST AL, imm8 (`0xA8`) / TEST rAX, imm16/32 (`0xA9`)
        0xA8 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0xA8 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (ensure_len(bytes, cur, 1, vaddr)?, InsnControl::Fallthrough)
        }
        0xA9 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0xA9 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (
                ensure_len(bytes, cur, imm16_or_32_size(has_66, rex_w), vaddr)?,
                InsnControl::Fallthrough,
            )
        }

        // MOV r8, imm8 (`0xB0..=0xB7`)
        0xB0..=0xB7 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (ensure_len(bytes, cur, 1, vaddr)?, InsnControl::Fallthrough)
        }

        // MOV reg, imm16/32/64 (`0xB8..=0xBF`)
        0xB8..=0xBF => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let imm_sz = if rex_w {
                8
            } else if has_66 {
                2
            } else {
                4
            };
            (
                ensure_len(bytes, cur, imm_sz, vaddr)?,
                InsnControl::Fallthrough,
            )
        }

        // Shift Group 2 (`0xC0`, `0xC1` with imm8; `0xD0..=0xD3` without imm)
        0xC0 | 0xC1 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on shift 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
            if reg == 6 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("undefined shift 0x{op:02x} /6 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (ensure_len(bytes, next, 1, vaddr)?, InsnControl::Fallthrough)
        }
        0xD0..=0xD3 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on shift 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
            if reg == 6 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("undefined shift 0x{op:02x} /6 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (next, InsnControl::Fallthrough)
        }

        // MOV r/m8, imm8 (`0xC6 /0`) and MOV r/m, imm16/32 (`0xC7 /0`)
        0xC6 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0xC6 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
            if reg != 0 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("unsupported 0xC6 /{reg} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (ensure_len(bytes, next, 1, vaddr)?, InsnControl::Fallthrough)
        }
        0xC7 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0xC7 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
            if reg != 0 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("unsupported 0xC7 /{reg} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (
                ensure_len(bytes, next, imm16_or_32_size(has_66, rex_w), vaddr)?,
                InsnControl::Fallthrough,
            )
        }

        // Port I/O (`in`/`out` imm8 or DX)
        0xE4..=0xE7 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on port I/O 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (ensure_len(bytes, cur, 1, vaddr)?, InsnControl::Fallthrough)
        }
        0xEC..=0xEF => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on port I/O 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Fallthrough)
        }

        // Group 3 (`0xF6` / `0xF7`): TEST/NOT/NEG/MUL/IMUL/DIV/IDIV
        0xF6 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0xF6 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
            let end = if reg <= 1 {
                ensure_len(bytes, next, 1, vaddr)?
            } else {
                next
            };
            (end, InsnControl::Fallthrough)
        }
        0xF7 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on 0xF7 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
            let end = if reg <= 1 {
                ensure_len(bytes, next, imm16_or_32_size(has_66, rex_w), vaddr)?
            } else {
                next
            };
            (end, InsnControl::Fallthrough)
        }

        // Interrupt/direction flag ops (`cli`, `sti`, `cld`, `std`)
        0xFA..=0xFD => {
            if has_66 || has_f3 || rex.is_some() {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden prefix on flag op 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Fallthrough)
        }

        // Two-byte `0x0F` opcode map
        0x0F => {
            let op2 = *bytes.get(cur).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_TRUNCATED_INSTRUCTION,
                    format!("truncated 0x0F second opcode byte at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            cur += 1;
            match op2 {
                // Forbidden syscall/sysret/sysenter/sysexit
                0x05 | 0x07 | 0x34 | 0x35 => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN,
                        format!(
                            "forbidden syscall/sysenter transfer `0x0F 0x{op2:02x}` at 0x{vaddr:x}"
                        ),
                        Some(vaddr),
                        None,
                    ));
                }

                // Near conditional Jcc rel32 (`0x0F 0x80..=0x8F`)
                0x80..=0x8F => {
                    if has_66 || has_f3 || rex.is_some() {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden prefix on Jcc rel32 at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    let disp32 = read_i32_le_checked(bytes, cur, vaddr)?;
                    let end = cur + 4;
                    let len = end - start;
                    let target = checked_rel_target(vaddr, len, i64::from(disp32))?;
                    (end, InsnControl::ConditionalBranch { target })
                }

                // Group 7 (`0x0F 0x01`): strictly `lgdt` (/2), `lidt` (/3), `invlpg` (/7) with mem operand
                0x01 => {
                    if has_66 || has_f3 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden prefix on 0x0F 0x01 at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    let (mod_bits, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
                    if mod_bits == 3 || !matches!(reg, 2 | 3 | 7) {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!(
                                "forbidden 0x0F 0x01 variant (mod={mod_bits}, reg={reg}) at 0x{vaddr:x}"
                            ),
                            Some(vaddr),
                            None,
                        ));
                    }
                    (next, InsnControl::Fallthrough)
                }

                // Multi-byte NOP (`0x0F 0x1F`)
                0x1F => {
                    let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
                    (next, InsnControl::Fallthrough)
                }

                // Control-register moves (`mov r, CRn` `0x0F 0x20`, `mov CRn, r` `0x0F 0x22`)
                0x20 | 0x22 => {
                    if has_66 || has_f3 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden prefix on CR move 0x0F 0x{op2:02x} at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    let (mod_bits, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
                    if mod_bits != 3 || !matches!(reg, 0 | 2 | 3 | 4) {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!(
                                "invalid CR move (mod={mod_bits}, cr={reg}) at 0x{vaddr:x}"
                            ),
                            Some(vaddr),
                            None,
                        ));
                    }
                    (next, InsnControl::Fallthrough)
                }

                // WRMSR (`0x0F 0x30`), RDTSC (`0x0F 0x31`), RDMSR (`0x0F 0x32`)
                0x30..=0x32 => {
                    if has_66 || has_f3 || rex.is_some() {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden prefix on 0x0F 0x{op2:02x} at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    (cur, InsnControl::Fallthrough)
                }

                // CMOVcc (`0x0F 0x40..=0x4F`), SETcc (`0x0F 0x90..=0x9F`), IMUL (`0x0F 0xAF`),
                // MOVZX/MOVSX (`0x0F 0xB6`, `0x0F 0xB7`, `0x0F 0xBE`, `0x0F 0xBF`)
                0x40..=0x4F | 0x90..=0x9F | 0xAF | 0xB6 | 0xB7 | 0xBE | 0xBF => {
                    if has_f3 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden 0xF3 prefix on 0x0F 0x{op2:02x} at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
                    (next, InsnControl::Fallthrough)
                }

                // Memory fences (`0x0F 0xAE` mod=3 reg in {5=lfence, 6=mfence, 7=sfence})
                0xAE => {
                    if has_66 || has_f3 || rex.is_some() {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden prefix on fence 0x0F 0xAE at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    let (mod_bits, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
                    if mod_bits != 3 || !matches!(reg, 5..=7) {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!(
                                "forbidden 0x0F 0xAE variant (mod={mod_bits}, reg={reg}) at 0x{vaddr:x}"
                            ),
                            Some(vaddr),
                            None,
                        ));
                    }
                    (next, InsnControl::Fallthrough)
                }

                // Bit test/set/reset/complement with imm8 (`0x0F 0xBA`, reg in 4..=7)
                0xBA => {
                    if has_f3 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden 0xF3 prefix on 0x0F 0xBA at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    let (_, reg, _, next) = decode_modrm(bytes, cur, vaddr)?;
                    if reg < 4 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("undefined 0x0F 0xBA /{reg} at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    (ensure_len(bytes, next, 1, vaddr)?, InsnControl::Fallthrough)
                }

                // BSWAP r32/r64 (`0x0F 0xC8..=0xCF`)
                0xC8..=0xCF => {
                    if has_66 || has_f3 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden prefix on BSWAP 0x0F 0x{op2:02x} at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    (cur, InsnControl::Fallthrough)
                }

                other => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                        format!("unclassified two-byte opcode `0x0F 0x{other:02x}` at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    ));
                }
            }
        }

        other => {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                format!("unclassified opcode `0x{other:02x}` at 0x{vaddr:x}"),
                Some(vaddr),
                None,
            ));
        }
    };

    Ok(DecodedInsn {
        vaddr,
        len: end - start,
        mode,
        control,
    })
}

fn slice_for_rx_range<'a>(
    image: &'a LoaderImage<StaticPvh>,
    range: &RxRange,
) -> Result<&'a [u8], BridgeAuditError> {
    if range.image_blake3() != image.image_blake3()
        || range.image_generation() != image.image_generation()
    {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "RxRange does not belong to the supplied LoaderImage<StaticPvh>",
        ));
    }
    let start = usize::try_from(range.file_offset()).map_err(|_| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "RxRange file_offset exceeds usize")
    })?;
    let len = usize::try_from(range.len()).map_err(|_| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "RxRange len exceeds usize")
    })?;
    let end = start.checked_add(len).ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "RxRange file slice end overflow")
    })?;
    let slice = image.bytes().get(start..end).ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "RxRange out of ELF file bounds")
    })?;
    if *blake3::hash(slice).as_bytes() != range.range_blake3() {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "RxRange BLAKE3 digest disagrees with LoaderImage bytes",
        ));
    }
    Ok(slice)
}

/// Decode all x86-64 instructions inside `range` of `image` on exact instruction boundaries and
/// return every direct near `call rel32` (`0xE8`) instruction in exact PC order.
///
/// Fails closed if `range` is detached from `image`, contains any indirect transfer, or contains
/// any truncated/unclassified instruction.
pub fn decode_direct_call_rel32_sites(
    image: &LoaderImage<StaticPvh>,
    range: &RxRange,
) -> Result<Vec<DecodedElfCallSite>, BridgeAuditError> {
    let slice = slice_for_rx_range(image, range)?;
    let base = range.vaddr();
    let mut off = 0usize;
    let mut sites = Vec::new();

    while off < slice.len() {
        let vaddr = base.checked_add(off as u64).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "decoded vaddr overflowed u64")
        })?;
        let insn = decode_one_insn(slice, off, vaddr, DecodeMode::Mode64)?;
        if let InsnControl::DirectCall { disp32, target } = insn.control {
            let next_vaddr = vaddr.checked_add(insn.len as u64).ok_or_else(|| {
                BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "call next_vaddr overflowed u64")
            })?;
            sites.push(DecodedElfCallSite {
                call_insn_vaddr: vaddr,
                next_vaddr,
                disp32,
                target_vaddr: target,
            });
        }
        off += insn.len;
    }

    Ok(sites)
}

// ---------------------------------------------------------------------------
// ELF PT_NOTE Inspection + Page-Mapped Loader-View Accounting
// ---------------------------------------------------------------------------

struct VerifiedElfNoteSpan {
    vaddr_start: u64,
    vaddr_end: u64,
    xen_phys32_entries: Vec<u64>,
}

fn parse_elf_notes_and_entry(
    image: &LoaderImage<StaticPvh>,
) -> Result<(u64, Vec<VerifiedElfNoteSpan>), BridgeAuditError> {
    let bytes = image.bytes();
    let hdr = parse_elf64_header(bytes).map_err(|e| {
        BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            format!("failed parsing ELF64 header from LoaderImage: {e:?}"),
        )
    })?;

    let mut notes = Vec::new();
    for i in 0..usize::from(hdr.e_phnum) {
        let ph_off = (hdr.e_phoff as usize)
            .checked_add(i * usize::from(ELF64_PHENTSIZE))
            .ok_or_else(|| {
                BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "PHDR offset overflow")
            })?;
        let p_type = read_u32_le(bytes, ph_off).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "truncated PHDR p_type")
        })?;
        if p_type != PT_NOTE {
            continue;
        }
        let p_offset = read_u64_le(bytes, ph_off + 8).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "truncated PT_NOTE p_offset")
        })?;
        let p_vaddr = read_u64_le(bytes, ph_off + 16).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "truncated PT_NOTE p_vaddr")
        })?;
        let p_paddr = read_u64_le(bytes, ph_off + 24).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "truncated PT_NOTE p_paddr")
        })?;
        let p_filesz = read_u64_le(bytes, ph_off + 32).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "truncated PT_NOTE p_filesz")
        })?;
        let p_memsz = read_u64_le(bytes, ph_off + 40).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "truncated PT_NOTE p_memsz")
        })?;

        if p_filesz == 0 || p_memsz != p_filesz || p_paddr != p_vaddr {
            continue;
        }
        let Some(vaddr_end) = range_end_checked(p_vaddr, p_filesz) else {
            continue;
        };
        let Ok(file_start) = usize::try_from(p_offset) else {
            continue;
        };
        let Ok(file_len) = usize::try_from(p_filesz) else {
            continue;
        };
        let Some(file_end) = file_start.checked_add(file_len) else {
            continue;
        };
        let Some(note_bytes) = bytes.get(file_start..file_end) else {
            continue;
        };

        // Ensure PT_NOTE file bytes match any covering PF_X PT_LOAD file backing before accepting
        // it as a non-code note span inside PF_X.
        let mut matches_exec_seg = false;
        for seg in image.pt_loads() {
            if (seg.p_flags & PF_X) == 0 || seg.p_filesz == 0 {
                continue;
            }
            let Some(seg_file_vend) = range_end_checked(seg.p_vaddr, seg.p_filesz) else {
                continue;
            };
            if p_vaddr >= seg.p_vaddr && vaddr_end <= seg_file_vend {
                let delta = p_vaddr - seg.p_vaddr;
                if seg.p_offset.checked_add(delta) == Some(p_offset) {
                    matches_exec_seg = true;
                }
                break;
            }
        }
        if !matches_exec_seg {
            continue;
        }

        // Parse ELF note entries inside this PT_NOTE for any Xen PHYS32_ENTRY record.
        let mut xen_entries = Vec::new();
        let mut cur = 0usize;
        while cur + 12 <= note_bytes.len() {
            let namesz = read_u32_le(note_bytes, cur).unwrap_or(0) as usize;
            let descsz = read_u32_le(note_bytes, cur + 4).unwrap_or(0) as usize;
            let ntype = read_u32_le(note_bytes, cur + 8).unwrap_or(0);
            let name_aligned = namesz.checked_add(3).map(|v| v & !3);
            let desc_aligned = descsz.checked_add(3).map(|v| v & !3);
            let Some((na, da)) = name_aligned.zip(desc_aligned) else {
                break;
            };
            let Some(name_start) = cur.checked_add(12) else {
                break;
            };
            let Some(desc_start) = name_start.checked_add(na) else {
                break;
            };
            let Some(next_cur) = desc_start.checked_add(da) else {
                break;
            };
            if next_cur > note_bytes.len() {
                break;
            }
            if ntype == XEN_ELFNOTE_PHYS32_ENTRY
                && namesz == 4
                && descsz == 4
                && &note_bytes[name_start..name_start + 4] == XEN_NOTE_OWNER
            {
                if let Some(entry32) = read_u32_le(note_bytes, desc_start) {
                    xen_entries.push(u64::from(entry32));
                }
            }
            cur = next_cur;
        }

        notes.push(VerifiedElfNoteSpan {
            vaddr_start: p_vaddr,
            vaddr_end,
            xen_phys32_entries: xen_entries,
        });
    }

    Ok((hdr.e_entry, notes))
}

fn page_mapped_span(p_vaddr: u64, p_memsz: u64) -> Result<(u64, u64), BridgeAuditError> {
    if p_memsz == 0 {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "cannot compute page-mapped span of empty segment",
        ));
    }
    let vend = range_end_checked(p_vaddr, p_memsz).ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "PT_LOAD p_vaddr + p_memsz overflow")
    })?;
    let page_start = (p_vaddr / PAGE_SIZE) * PAGE_SIZE;
    let last_page = (vend - 1) / PAGE_SIZE;
    let page_end = last_page
        .checked_add(1)
        .and_then(|p| p.checked_mul(PAGE_SIZE))
        .ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "PT_LOAD page_end overflowed u64")
        })?;
    Ok((page_start, page_end))
}

fn compute_canonical_union(
    mut intervals: Vec<HalfOpenInterval>,
) -> Result<(Vec<HalfOpenInterval>, u64), BridgeAuditError> {
    if intervals.is_empty() {
        return Ok((Vec::new(), 0));
    }
    intervals.sort_by_key(|iv| (iv.lo, iv.hi));
    let out_len = merge_sorted_intervals_in_place(&mut intervals).map_err(|e| {
        BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            format!("interval merge failed: {e:?}"),
        )
    })?;
    intervals.truncate(out_len);
    let total = validate_canonical_intervals(&intervals).map_err(|e| {
        BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            format!("canonical interval validation failed: {e:?}"),
        )
    })?;
    Ok((intervals, total))
}

// ---------------------------------------------------------------------------
// Core Final-ELF Hardware-Bridge Closure Auditor
// ---------------------------------------------------------------------------

struct WitnessDigestInput<'a> {
    image_blake3: &'a [u8; 32],
    image_generation: u64,
    pvh_boot_entry_vaddr: u64,
    os_step_vaddr: u64,
    bridge_rx_range: &'a RxRange,
    decoded_bridge_insns: usize,
    reachable_bridge_insns: usize,
    bridge_to_root_edges: usize,
    bridge_to_nonroot_subsystem_edges: usize,
    total_exec_mapped_bytes: u64,
    total_exec_memsz_bytes: u64,
    total_exec_filesz_bytes: u64,
    proven_body_bytes: u64,
    unverified_rx_bytes: u64,
}

fn compute_witness_blake3(input: WitnessDigestInput<'_>) -> [u8; 32] {
    let WitnessDigestInput {
        image_blake3,
        image_generation,
        pvh_boot_entry_vaddr,
        os_step_vaddr,
        bridge_rx_range,
        decoded_bridge_insns,
        reachable_bridge_insns,
        bridge_to_root_edges,
        bridge_to_nonroot_subsystem_edges,
        total_exec_mapped_bytes,
        total_exec_memsz_bytes,
        total_exec_filesz_bytes,
        proven_body_bytes,
        unverified_rx_bytes,
    } = input;
    let mut h = blake3::Hasher::new();
    h.update(BRIDGE_WITNESS_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(image_blake3);
    h.update(&image_generation.to_le_bytes());
    h.update(&pvh_boot_entry_vaddr.to_le_bytes());
    h.update(&os_step_vaddr.to_le_bytes());
    h.update(&bridge_rx_range.vaddr().to_le_bytes());
    h.update(&bridge_rx_range.len().to_le_bytes());
    h.update(&bridge_rx_range.range_blake3());
    h.update(&(decoded_bridge_insns as u64).to_le_bytes());
    h.update(&(reachable_bridge_insns as u64).to_le_bytes());
    h.update(&(bridge_to_root_edges as u64).to_le_bytes());
    h.update(&(bridge_to_nonroot_subsystem_edges as u64).to_le_bytes());
    h.update(&total_exec_mapped_bytes.to_le_bytes());
    h.update(&total_exec_memsz_bytes.to_le_bytes());
    h.update(&total_exec_filesz_bytes.to_le_bytes());
    h.update(&proven_body_bytes.to_le_bytes());
    h.update(&unverified_rx_bytes.to_le_bytes());
    *h.finalize().as_bytes()
}

/// Audit final-ELF hardware-bridge control-flow closure and RX-byte classification directly
/// against immutable `&LoaderImage<StaticPvh>`.
pub fn audit_bridge_closure(
    image: &LoaderImage<StaticPvh>,
    policy: &BridgePolicy,
) -> Result<BridgeAuditWitness, BridgeAuditError> {
    // Exhaustive destructuring of BridgePolicy (ZERO `..` wildcards!).
    let BridgePolicy {
        pvh_boot_entry_vaddr,
        pm32_boot_range,
        ref idt_entry_vaddrs,
        bridge_rx_range,
        os_step_vaddr,
        root_rx_range,
        ref admitted_nonroot_ranges,
        ref proven_body_ranges,
        allow_int3_trap_padding,
    } = *policy;

    // 1. Verify ELF entry and optional Xen PHYS32_ENTRY PT_NOTE match policy.pvh_boot_entry_vaddr.
    let (elf_e_entry, elf_notes) = parse_elf_notes_and_entry(image)?;
    if elf_e_entry != pvh_boot_entry_vaddr {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_ENTRY_MISMATCH,
            format!(
                "ELF e_entry 0x{elf_e_entry:x} disagrees with policy.pvh_boot_entry_vaddr 0x{pvh_boot_entry_vaddr:x}"
            ),
            Some(elf_e_entry),
            Some(pvh_boot_entry_vaddr),
        ));
    }
    for note in &elf_notes {
        for &xen_entry in &note.xen_phys32_entries {
            if xen_entry != pvh_boot_entry_vaddr {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_ENTRY_MISMATCH,
                    format!(
                        "Xen PHYS32_ENTRY 0x{xen_entry:x} disagrees with policy.pvh_boot_entry_vaddr 0x{pvh_boot_entry_vaddr:x}"
                    ),
                    Some(xen_entry),
                    Some(pvh_boot_entry_vaddr),
                ));
            }
        }
    }

    // 2. Bind bridge, root, admitted non-root subsystems, and proven body ranges against LoaderImage.
    let bridge_rx = image
        .rx_range(bridge_rx_range.start, bridge_rx_range.len)
        .map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("bridge_rx_range invalid in LoaderImage: {e}"),
            )
        })?;
    let root_rx = image
        .rx_range(root_rx_range.start, root_rx_range.len)
        .map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("root_rx_range invalid in LoaderImage: {e}"),
            )
        })?;
    if os_step_vaddr != root_rx.vaddr() {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_INVALID_POLICY,
            format!(
                "os_step_vaddr 0x{os_step_vaddr:x} must equal exact root_rx_range.start 0x{:x}",
                root_rx.vaddr()
            ),
            Some(os_step_vaddr),
            Some(root_rx.vaddr()),
        ));
    }

    // Bridge MUST be strictly disjoint from root.
    ensure_ranges_disjoint(
        bridge_rx.vaddr(),
        bridge_rx.len(),
        root_rx.vaddr(),
        root_rx.len(),
    )
    .map_err(|e| {
        BridgeAuditError::new(
            E_BRIDGE_OVERLAPPING_REGIONS,
            format!("bridge_rx_range overlaps root_rx_range: {e:?}"),
        )
    })?;

    let root_end = root_rx_range.checked_end().ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "root_rx_range end overflow")
    })?;

    let mut nonroot_rx_list: Vec<RxRange> = Vec::with_capacity(admitted_nonroot_ranges.len());
    for (idx, sub) in admitted_nonroot_ranges.iter().enumerate() {
        let sub_rx = image.rx_range(sub.start, sub.len).map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("admitted_nonroot_ranges[{idx}] invalid in LoaderImage: {e}"),
            )
        })?;
        // Bridge MUST be strictly disjoint from every non-root subsystem.
        ensure_ranges_disjoint(
            bridge_rx.vaddr(),
            bridge_rx.len(),
            sub_rx.vaddr(),
            sub_rx.len(),
        )
        .map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_OVERLAPPING_REGIONS,
                format!("bridge_rx_range overlaps admitted_nonroot_ranges[{idx}]: {e:?}"),
            )
        })?;
        // A non-root subsystem MUST NOT contain os_step_vaddr, and must be either completely
        // disjoint from root_rx_range (separate RX slot) or strictly contained inside
        // (os_step_vaddr + 1 .. root_end) (contiguous embedded child inside linked root blob).
        let sub_end = sub.checked_end().ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "nonroot range end overflow")
        })?;
        let disjoint_from_root = ensure_ranges_disjoint(
            root_rx.vaddr(),
            root_rx.len(),
            sub_rx.vaddr(),
            sub_rx.len(),
        )
        .is_ok();
        let strictly_embedded_in_root = sub.start > os_step_vaddr && sub_end <= root_end;
        if !disjoint_from_root && !strictly_embedded_in_root {
            return Err(BridgeAuditError::new(
                E_BRIDGE_OVERLAPPING_REGIONS,
                format!(
                    "admitted_nonroot_ranges[{idx}] [0x{:x}..0x{sub_end:x}) improperly overlaps root_rx_range [0x{:x}..0x{root_end:x})",
                    sub.start, root_rx.vaddr()
                ),
            ));
        }
        // Pairwise disjoint across all admitted non-root subsystems.
        for (prev_idx, prev_rx) in nonroot_rx_list.iter().enumerate() {
            ensure_ranges_disjoint(
                prev_rx.vaddr(),
                prev_rx.len(),
                sub_rx.vaddr(),
                sub_rx.len(),
            )
            .map_err(|e| {
                BridgeAuditError::new(
                    E_BRIDGE_OVERLAPPING_REGIONS,
                    format!(
                        "admitted_nonroot_ranges[{prev_idx}] overlaps admitted_nonroot_ranges[{idx}]: {e:?}"
                    ),
                )
            })?;
        }
        nonroot_rx_list.push(sub_rx);
    }

    // Build canonical union of admitted graph regions (`root ∪ nonroot`) to validate proven_body_ranges.
    let mut graph_intervals = Vec::with_capacity(1 + admitted_nonroot_ranges.len());
    graph_intervals.push(root_rx_range.to_half_open()?);
    for sub in admitted_nonroot_ranges {
        graph_intervals.push(sub.to_half_open()?);
    }
    let (canonical_graph_union, _) = compute_canonical_union(graph_intervals)?;

    // Validate every proven_body_range: must be file-backed RX, strictly disjoint from bridge,
    // and strictly contained inside `root_rx_range ∪ admitted_nonroot_ranges`.
    if proven_body_ranges.is_empty() {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "proven_body_ranges must include at least the certified root body",
        ));
    }
    let mut proven_intervals = Vec::with_capacity(proven_body_ranges.len());
    for (idx, pr) in proven_body_ranges.iter().enumerate() {
        let pr_rx = image.rx_range(pr.start, pr.len).map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("proven_body_ranges[{idx}] invalid in LoaderImage: {e}"),
            )
        })?;
        ensure_ranges_disjoint(
            bridge_rx.vaddr(),
            bridge_rx.len(),
            pr_rx.vaddr(),
            pr_rx.len(),
        )
        .map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_OVERLAPPING_REGIONS,
                format!("proven_body_ranges[{idx}] overlaps unverified bridge_rx_range: {e:?}"),
            )
        })?;
        let iv = pr.to_half_open()?;
        if !interval_contained_in_canonical(iv.lo, iv.hi, &canonical_graph_union) {
            return Err(BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!(
                    "proven_body_ranges[{idx}] [0x{:x}..0x{:x}) lies outside root_rx_range U admitted_nonroot_ranges",
                    iv.lo, iv.hi
                ),
            ));
        }
        proven_intervals.push(iv);
    }
    let (_, proven_body_bytes) = compute_canonical_union(proven_intervals)?;

    // 3. Enforce ZERO unclassified executable ranges across EVERY `PF_X` `PT_LOAD` segment, and
    //    compute exact loader-view executable byte totals (including mapped page tails!).
    let mut classified_code_intervals = Vec::with_capacity(2 + admitted_nonroot_ranges.len());
    classified_code_intervals.push(bridge_rx_range.to_half_open()?);
    classified_code_intervals.push(root_rx_range.to_half_open()?);
    for sub in admitted_nonroot_ranges {
        classified_code_intervals.push(sub.to_half_open()?);
    }
    let (canonical_code_union, _) = compute_canonical_union(classified_code_intervals)?;

    let mut classified_with_notes = canonical_code_union.clone();
    for note in &elf_notes {
        // PT_NOTE MUST NOT overlap classified code (bridge/root/subsystems).
        for iv in &canonical_code_union {
            ensure_ranges_disjoint(
                iv.lo,
                iv.hi - iv.lo,
                note.vaddr_start,
                note.vaddr_end - note.vaddr_start,
            )
            .map_err(|e| {
                BridgeAuditError::new(
                    E_BRIDGE_OVERLAPPING_REGIONS,
                    format!(
                        "PT_NOTE [0x{:x}..0x{:x}) overlaps classified RX code [0x{:x}..0x{:x}): {e:?}",
                        note.vaddr_start, note.vaddr_end, iv.lo, iv.hi
                    ),
                )
            })?;
        }
        classified_with_notes.push(HalfOpenInterval {
            lo: note.vaddr_start,
            hi: note.vaddr_end,
        });
    }
    let (canonical_classified_union, _) = compute_canonical_union(classified_with_notes)?;

    let mut total_exec_filesz_bytes = 0u64;
    let mut total_exec_memsz_bytes = 0u64;
    let mut total_exec_mapped_bytes = 0u64;
    let elf_bytes = image.bytes();

    for seg in image.pt_loads() {
        if (seg.p_flags & PF_X) == 0 || seg.p_memsz == 0 {
            continue;
        }
        // Any non-file-backed zero-filled executable BSS tail (`p_memsz > p_filesz`) is unclassified!
        if seg.p_memsz > seg.p_filesz {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNCLASSIFIED_RX_BYTES,
                format!(
                    "PF_X PT_LOAD at 0x{:x} has non-file-backed executable tail (p_memsz=0x{:x} > p_filesz=0x{:x})",
                    seg.p_vaddr, seg.p_memsz, seg.p_filesz
                ),
                Some(seg.p_vaddr + seg.p_filesz),
                None,
            ));
        }

        let (page_lo, page_hi) = page_mapped_span(seg.p_vaddr, seg.p_memsz)?;
        let mapped_len = page_hi - page_lo;
        total_exec_filesz_bytes = total_exec_filesz_bytes
            .checked_add(seg.p_filesz)
            .ok_or_else(|| {
                BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec filesz sum overflow")
            })?;
        total_exec_memsz_bytes = total_exec_memsz_bytes
            .checked_add(seg.p_memsz)
            .ok_or_else(|| {
                BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec memsz sum overflow")
            })?;
        total_exec_mapped_bytes = total_exec_mapped_bytes
            .checked_add(mapped_len)
            .ok_or_else(|| {
                BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec mapped bytes sum overflow")
            })?;

        let seg_start = seg.p_vaddr;
        let seg_end = range_end_checked(seg.p_vaddr, seg.p_filesz).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec seg end overflow")
        })?;

        // Collect all classified spans inside this PF_X segment and audit every single gap byte!
        let seg_classified: Vec<HalfOpenInterval> = canonical_classified_union
            .iter()
            .copied()
            .filter(|iv| iv.lo >= seg_start && iv.hi <= seg_end)
            .collect();
        if seg_classified.is_empty() {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNCLASSIFIED_RX_BYTES,
                format!(
                    "PF_X PT_LOAD segment [0x{seg_start:x}..0x{seg_end:x}) contains zero classified ranges"
                ),
                Some(seg_start),
                None,
            ));
        }

        let mut cursor = seg_start;
        for iv in &seg_classified {
            if iv.lo > cursor {
                check_rx_gap(
                    elf_bytes,
                    seg.p_offset,
                    seg.p_vaddr,
                    cursor,
                    iv.lo,
                    allow_int3_trap_padding,
                )?;
            }
            cursor = iv.hi;
        }
        if cursor < seg_end {
            check_rx_gap(
                elf_bytes,
                seg.p_offset,
                seg.p_vaddr,
                cursor,
                seg_end,
                allow_int3_trap_padding,
            )?;
        }
    }

    if total_exec_mapped_bytes == 0 {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "LoaderImage contains zero executable PF_X PT_LOAD segments",
        ));
    }
    let unverified_rx_bytes = total_exec_mapped_bytes
        .checked_sub(proven_body_bytes)
        .ok_or_else(|| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                "proven_body_bytes exceeds total executable mapped bytes",
            )
        })?;

    // 4. Decode EVERY byte of `bridge_rx_range` on exact instruction boundaries (handling optional
    //    32-bit PVH boot stub transitioning via `0xEA` into 64-bit long mode!).
    let bridge_bytes = slice_for_rx_range(image, &bridge_rx)?;
    let bridge_start = bridge_rx.vaddr();
    let bridge_end = bridge_rx_range.checked_end().ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "bridge_rx_range end overflow")
    })?;

    let mode64_start_off: usize = if let Some(pm32) = pm32_boot_range {
        let pm32_end = pm32.checked_end().ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "pm32_boot_range end overflow")
        })?;
        if pm32.len == 0 || pm32.start != bridge_start || pm32_end >= bridge_end {
            return Err(BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!(
                    "pm32_boot_range [0x{:x}..0x{pm32_end:x}) must be a non-empty strict prefix of bridge_rx_range [0x{bridge_start:x}..0x{bridge_end:x})",
                    pm32.start
                ),
            ));
        }
        if pvh_boot_entry_vaddr != pm32.start {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_ENTRY_MISMATCH,
                format!(
                    "pvh_boot_entry_vaddr 0x{pvh_boot_entry_vaddr:x} must equal pm32_boot_range.start 0x{:x}",
                    pm32.start
                ),
                Some(pvh_boot_entry_vaddr),
                Some(pm32.start),
            ));
        }
        usize::try_from(pm32.len).map_err(|_| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "pm32_boot_range len exceeds usize")
        })?
    } else {
        0
    };

    let mut insns: BTreeMap<u64, DecodedInsn> = BTreeMap::new();

    // 4a. Decode optional 32-bit boot prefix strictly inside `[0..mode64_start_off)`.
    if mode64_start_off > 0 {
        let pm32_slice = &bridge_bytes[..mode64_start_off];
        let mut off = 0usize;
        let mut last_ctrl: Option<InsnControl> = None;
        while off < pm32_slice.len() {
            let vaddr = bridge_start + off as u64;
            let insn = decode_one_insn(pm32_slice, off, vaddr, DecodeMode::Mode32Boot)?;
            last_ctrl = Some(insn.control);
            insns.insert(vaddr, insn);
            off += insn.len;
        }
        match last_ctrl {
            Some(InsnControl::FarJump32To64 { target, selector }) => {
                let mode64_start_vaddr = bridge_start + mode64_start_off as u64;
                if selector != 0x0008 || target != mode64_start_vaddr {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNAPPROVED_EXIT_TARGET,
                        format!(
                            "32-bit PVH far jump targets 0x{selector:04x}:0x{target:x}, expected 0x0008:0x{mode64_start_vaddr:x}"
                        ),
                        Some(bridge_start),
                        Some(target),
                    ));
                }
            }
            _ => {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS,
                    "pm32_boot_range must terminate with a direct 0xEA far jump into 64-bit bridge code",
                    Some(bridge_start + mode64_start_off as u64),
                    None,
                ));
            }
        }
    }

    // 4b. Decode 64-bit bridge body strictly across `[mode64_start_off..bridge_bytes.len())`.
    {
        let mut off = mode64_start_off;
        while off < bridge_bytes.len() {
            let vaddr = bridge_start + off as u64;
            let insn = decode_one_insn(bridge_bytes, off, vaddr, DecodeMode::Mode64)?;
            insns.insert(vaddr, insn);
            off += insn.len;
        }
    }

    let mode64_start_vaddr = bridge_start + mode64_start_off as u64;

    // 5. Validate entry points land on exact decoded instruction boundaries.
    if !insns.contains_key(&pvh_boot_entry_vaddr) {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_ENTRY_MISMATCH,
            format!(
                "pvh_boot_entry_vaddr 0x{pvh_boot_entry_vaddr:x} is not a decoded instruction boundary in bridge_rx_range"
            ),
            Some(pvh_boot_entry_vaddr),
            None,
        ));
    }
    for &idt_vaddr in idt_entry_vaddrs {
        if idt_vaddr < mode64_start_vaddr || !insns.contains_key(&idt_vaddr) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNALIGNED_TARGET,
                format!(
                    "IDT entry 0x{idt_vaddr:x} is not a decoded 64-bit instruction boundary in bridge_rx_range"
                ),
                Some(idt_vaddr),
                None,
            ));
        }
    }

    // 6. Validate EVERY decoded instruction in `bridge_rx_range` (linearly — ZERO dead/unreachable
    //    bypass calls or fallthroughs can hide anywhere in bridge bytes!).
    let mut cfg_edges: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let mut root_exit_insns: BTreeSet<u64> = BTreeSet::new();

    for (&vaddr, insn) in &insns {
        let next_vaddr = vaddr.checked_add(insn.len as u64).ok_or_else(|| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS,
                format!("next_vaddr overflow at 0x{vaddr:x}"),
                Some(vaddr),
                None,
            )
        })?;
        let mode_hi = if insn.mode == DecodeMode::Mode32Boot {
            mode64_start_vaddr
        } else {
            bridge_end
        };
        let mode_lo = if insn.mode == DecodeMode::Mode32Boot {
            bridge_start
        } else {
            mode64_start_vaddr
        };

        let check_fallthrough = |succs: &mut Vec<u64>| -> Result<(), BridgeAuditError> {
            if next_vaddr >= mode_hi || !insns.contains_key(&next_vaddr) {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS,
                    format!(
                        "instruction at 0x{vaddr:x} falls through to 0x{next_vaddr:x} outside bridge bounds [0x{mode_lo:x}..0x{mode_hi:x})"
                    ),
                    Some(vaddr),
                    Some(next_vaddr),
                ));
            }
            succs.push(next_vaddr);
            Ok(())
        };

        let mut check_branch_target = |target: u64,
                                       succs: &mut Vec<u64>|
         -> Result<(), BridgeAuditError> {
            if target >= bridge_start && target < bridge_end {
                // Internal bridge transfer: must stay within same decode mode and hit exact insn boundary.
                if target < mode_lo || target >= mode_hi || !insns.contains_key(&target) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNALIGNED_TARGET,
                        format!(
                            "internal bridge branch at 0x{vaddr:x} targets unaligned/wrong-mode address 0x{target:x}"
                        ),
                        Some(vaddr),
                        Some(target),
                    ));
                }
                succs.push(target);
                return Ok(());
            }

            // Outgoing transfer leaving bridge_rx_range:
            // Mode32Boot may NEVER exit bridge_rx_range directly.
            if insn.mode == DecodeMode::Mode32Boot {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNAPPROVED_EXIT_TARGET,
                    format!(
                        "32-bit boot instruction at 0x{vaddr:x} transfers outside bridge to 0x{target:x}"
                    ),
                    Some(vaddr),
                    Some(target),
                ));
            }

            // Rule 1: Exact approved application root entry (`os_step_vaddr`) ONLY!
            if target == os_step_vaddr {
                root_exit_insns.insert(vaddr);
                return Ok(());
            }

            // Rule 2: ANY transfer into ANY admitted non-root subsystem range FAILS CLOSED with
            // `E_BRIDGE_DIRECT_SUBSYSTEM_CALL` (even if `os_step_vaddr` is present elsewhere!).
            for sub in admitted_nonroot_ranges {
                if sub.contains_addr(target) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
                        format!(
                            "bridge instruction at 0x{vaddr:x} directly targets non-root subsystem address 0x{target:x} inside [0x{:x}..+0x{:x}); all subsystem dispatch MUST go through os_step at 0x{os_step_vaddr:x}",
                            sub.start, sub.len
                        ),
                        Some(vaddr),
                        Some(target),
                    ));
                }
            }

            // Rule 3: Any other external target (including mid-root e.g. `os_step_vaddr + 4`,
            // padding, RW memory, unmapped space) FAILS CLOSED with `E_BRIDGE_UNAPPROVED_EXIT_TARGET`!
            Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNAPPROVED_EXIT_TARGET,
                format!(
                    "bridge instruction at 0x{vaddr:x} transfers to unapproved target 0x{target:x} (ONLY exact os_step_vaddr 0x{os_step_vaddr:x} is permitted)"
                ),
                Some(vaddr),
                Some(target),
            ))
        };

        let mut succs = Vec::new();
        match insn.control {
            InsnControl::Fallthrough => {
                check_fallthrough(&mut succs)?;
            }
            InsnControl::DirectCall { disp32: _, target } => {
                check_branch_target(target, &mut succs)?;
                // `call` returns to `next_vaddr`, so `next_vaddr` must also stay inside bridge.
                check_fallthrough(&mut succs)?;
            }
            InsnControl::DirectJump { target } => {
                check_branch_target(target, &mut succs)?;
            }
            InsnControl::ConditionalBranch { target } => {
                check_branch_target(target, &mut succs)?;
                check_fallthrough(&mut succs)?;
            }
            InsnControl::FarJump32To64 { target, selector } => {
                if selector != 0x0008 || target != mode64_start_vaddr || !insns.contains_key(&target)
                {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNAPPROVED_EXIT_TARGET,
                        format!(
                            "unexpected 32-to-64 far jump at 0x{vaddr:x} -> 0x{selector:04x}:0x{target:x}"
                        ),
                        Some(vaddr),
                        Some(target),
                    ));
                }
                succs.push(target);
            }
            InsnControl::Terminator => {}
        }
        cfg_edges.insert(vaddr, succs);
    }

    // 7. Reachability BFS:
    //    First verify `os_step_vaddr` is directly reachable from `pvh_boot_entry_vaddr` itself
    //    (not merely from an uninvoked IDT stub!), then extend reachability across all IDT entries.
    let mut visited: BTreeSet<u64> = BTreeSet::new();
    let mut queue: VecDeque<u64> = VecDeque::new();
    visited.insert(pvh_boot_entry_vaddr);
    queue.push_back(pvh_boot_entry_vaddr);
    while let Some(u) = queue.pop_front() {
        if let Some(succs) = cfg_edges.get(&u) {
            for &v in succs {
                if visited.insert(v) {
                    queue.push_back(v);
                }
            }
        }
    }

    let boot_reachable_root_exits = root_exit_insns
        .iter()
        .filter(|addr| visited.contains(addr))
        .count();
    if boot_reachable_root_exits == 0 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_ROOT_UNREACHABLE,
            format!(
                "no reachable path from PVH boot entry 0x{pvh_boot_entry_vaddr:x} enters certified root os_step_vaddr 0x{os_step_vaddr:x}"
            ),
            Some(pvh_boot_entry_vaddr),
            Some(os_step_vaddr),
        ));
    }

    for &idt_vaddr in idt_entry_vaddrs {
        if visited.insert(idt_vaddr) {
            queue.push_back(idt_vaddr);
        }
    }
    while let Some(u) = queue.pop_front() {
        if let Some(succs) = cfg_edges.get(&u) {
            for &v in succs {
                if visited.insert(v) {
                    queue.push_back(v);
                }
            }
        }
    }

    let reachable_root_exits = root_exit_insns
        .iter()
        .filter(|addr| visited.contains(addr))
        .count();

    let decoded_bridge_insns = insns.len();
    let reachable_bridge_insns = visited.len();
    let bridge_to_root_edges = reachable_root_exits;
    let bridge_to_nonroot_subsystem_edges = 0usize;
    let image_blake3 = image.image_blake3();
    let image_generation = image.image_generation();

    let witness_blake3 = compute_witness_blake3(WitnessDigestInput {
        image_blake3: &image_blake3,
        image_generation,
        pvh_boot_entry_vaddr,
        os_step_vaddr,
        bridge_rx_range: &bridge_rx,
        decoded_bridge_insns,
        reachable_bridge_insns,
        bridge_to_root_edges,
        bridge_to_nonroot_subsystem_edges,
        total_exec_mapped_bytes,
        total_exec_memsz_bytes,
        total_exec_filesz_bytes,
        proven_body_bytes,
        unverified_rx_bytes,
    });

    Ok(BridgeAuditWitness {
        image_blake3,
        image_generation,
        pvh_boot_entry_vaddr,
        os_step_vaddr,
        bridge_rx_range: bridge_rx,
        decoded_bridge_insns,
        reachable_bridge_insns,
        bridge_to_root_edges,
        bridge_to_nonroot_subsystem_edges,
        total_exec_mapped_bytes,
        total_exec_memsz_bytes,
        total_exec_filesz_bytes,
        proven_body_bytes,
        unverified_rx_bytes,
        witness_blake3,
        _sealed: (),
    })
}

fn check_rx_gap(
    elf_bytes: &[u8],
    seg_p_offset: u64,
    seg_p_vaddr: u64,
    gap_lo: u64,
    gap_hi: u64,
    allow_int3_trap_padding: bool,
) -> Result<(), BridgeAuditError> {
    if !allow_int3_trap_padding {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_UNCLASSIFIED_RX_BYTES,
            format!(
                "unclassified executable RX gap [0x{gap_lo:x}..0x{gap_hi:x}) ({} bytes)",
                gap_hi - gap_lo
            ),
            Some(gap_lo),
            None,
        ));
    }
    let delta = gap_lo - seg_p_vaddr;
    let fstart = usize::try_from(seg_p_offset.checked_add(delta).ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap file offset overflow")
    })?)
    .map_err(|_| {
        BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap file offset exceeds usize")
    })?;
    let flen = usize::try_from(gap_hi - gap_lo).map_err(|_| {
        BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap len exceeds usize")
    })?;
    let fend = fstart.checked_add(flen).ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap file end overflow")
    })?;
    let gap_slice = elf_bytes.get(fstart..fend).ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap exceeds ELF file bounds")
    })?;
    for (idx, &b) in gap_slice.iter().enumerate() {
        if b != 0xCC {
            let bad_vaddr = gap_lo + idx as u64;
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNCLASSIFIED_RX_BYTES,
                format!(
                    "unclassified non-int3 executable byte 0x{b:02x} at 0x{bad_vaddr:x} inside RX gap [0x{gap_lo:x}..0x{gap_hi:x})"
                ),
                Some(bad_vaddr),
                None,
            ));
        }
    }
    Ok(())
}

/// Audit final-ELF hardware-bridge control-flow closure directly against an already-validated
/// [`CertifiedRootGraph`], deriving `os_step_vaddr`, `root_rx_range`, `admitted_nonroot_ranges`,
/// and `proven_body_ranges` solely from the graph's verified image bindings.
pub fn audit_bridge_against_certified_graph(
    image: &LoaderImage<StaticPvh>,
    graph: &CertifiedRootGraph,
    entry: &BridgeEntrySpec,
) -> Result<BridgeAuditWitness, BridgeAuditError> {
    let BridgeEntrySpec {
        pvh_boot_entry_vaddr,
        pm32_boot_range,
        ref idt_entry_vaddrs,
        bridge_rx_range,
        allow_int3_trap_padding,
    } = *entry;

    if graph.image_blake3() != image.image_blake3()
        || graph.image_generation() != image.image_generation()
    {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "CertifiedRootGraph does not belong to the supplied LoaderImage<StaticPvh>",
        ));
    }

    let root_rx = graph.root_rx_range();
    let root_range = VaddrRange::new(root_rx.vaddr(), root_rx.len());
    let nonroot_ranges: Vec<VaddrRange> = graph
        .nonroot_rx_ranges()
        .iter()
        .map(|r| VaddrRange::new(r.vaddr(), r.len()))
        .collect();
    let mut proven_body_ranges = Vec::with_capacity(1 + nonroot_ranges.len());
    proven_body_ranges.push(root_range);
    proven_body_ranges.extend(nonroot_ranges.iter().copied());

    let policy = BridgePolicy {
        pvh_boot_entry_vaddr,
        pm32_boot_range,
        idt_entry_vaddrs: idt_entry_vaddrs.clone(),
        bridge_rx_range,
        os_step_vaddr: graph.root_entry_vaddr(),
        root_rx_range: root_range,
        admitted_nonroot_ranges: nonroot_ranges,
        proven_body_ranges,
        allow_int3_trap_padding,
    };

    audit_bridge_closure(image, &policy)
}

// ---------------------------------------------------------------------------
// Two Independent Monotonic Ratchets
// ---------------------------------------------------------------------------

struct VerdictDigestInput<'a> {
    profile_id: &'a str,
    candidate_image_blake3: &'a [u8; 32],
    candidate_witness_blake3: &'a [u8; 32],
    predecessor_baseline_blake3: &'a [u8; 32],
    bridge_to_nonroot_subsystem_edges: usize,
    total_exec_mapped_bytes: u64,
    proven_body_bytes: u64,
    unverified_rx_bytes: u64,
    predecessor_unverified_rx_bytes: u64,
    frozen_ceiling: u64,
    delta_vs_predecessor: i64,
    strict_reduction_satisfied: bool,
}

fn compute_verdict_blake3(input: VerdictDigestInput<'_>) -> [u8; 32] {
    let VerdictDigestInput {
        profile_id,
        candidate_image_blake3,
        candidate_witness_blake3,
        predecessor_baseline_blake3,
        bridge_to_nonroot_subsystem_edges,
        total_exec_mapped_bytes,
        proven_body_bytes,
        unverified_rx_bytes,
        predecessor_unverified_rx_bytes,
        frozen_ceiling,
        delta_vs_predecessor,
        strict_reduction_satisfied,
    } = input;
    let mut h = blake3::Hasher::new();
    h.update(RATCHET_VERDICT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(&(profile_id.len() as u64).to_le_bytes());
    h.update(profile_id.as_bytes());
    h.update(&[0u8]);
    h.update(candidate_image_blake3);
    h.update(candidate_witness_blake3);
    h.update(predecessor_baseline_blake3);
    h.update(&(bridge_to_nonroot_subsystem_edges as u64).to_le_bytes());
    h.update(&total_exec_mapped_bytes.to_le_bytes());
    h.update(&proven_body_bytes.to_le_bytes());
    h.update(&unverified_rx_bytes.to_le_bytes());
    h.update(&predecessor_unverified_rx_bytes.to_le_bytes());
    h.update(&frozen_ceiling.to_le_bytes());
    h.update(&delta_vs_predecessor.to_le_bytes());
    h.update(&[u8::from(strict_reduction_satisfied)]);
    *h.finalize().as_bytes()
}

/// Evaluate BOTH independent monotonic ratchets against an immutable ELF:
/// 1. Final-ELF bridge closure (`bridge_to_nonroot_subsystem_edges == 0`, NEVER traded for fewer bytes),
/// 2. `unverified_rx_bytes <= frozen_ceiling` AND `<= predecessor.unverified_rx_bytes`
///    (strict `<` when `require_strict_reduction` is set), verified strictly against the
///    authenticated predecessor digest pinned in `ratchet_policy`.
pub fn evaluate_bridge_and_coverage_ratchets(
    image: &LoaderImage<StaticPvh>,
    bridge_policy: &BridgePolicy,
    predecessor: &PredecessorBaseline,
    ratchet_policy: &RatchetPolicy,
) -> Result<RatchetVerdict, BridgeAuditError> {
    // Ratchet 1 ALWAYS runs first: an unauthorized bypass edge can NEVER be traded for fewer bytes!
    let witness = audit_bridge_closure(image, bridge_policy)?;
    evaluate_ratchets_from_witness(&witness, predecessor, ratchet_policy)
}

/// Evaluate BOTH independent monotonic ratchets from an already-minted [`BridgeAuditWitness`].
pub fn evaluate_ratchets_from_witness(
    witness: &BridgeAuditWitness,
    predecessor: &PredecessorBaseline,
    ratchet_policy: &RatchetPolicy,
) -> Result<RatchetVerdict, BridgeAuditError> {
    // Exhaustive destructuring with ZERO `..` wildcards!
    let PredecessorBaseline {
        ref profile_id,
        predecessor_image_blake3,
        predecessor_witness_blake3,
        total_exec_mapped_bytes: pred_mapped,
        proven_body_bytes: pred_proven,
        unverified_rx_bytes: pred_unverified,
        bridge_to_nonroot_subsystem_edges: pred_nonroot_edges,
        baseline_blake3: pred_digest,
    } = *predecessor;

    let RatchetPolicy {
        profile_id: ref expected_profile_id,
        frozen_ceiling,
        require_strict_reduction,
        expected_predecessor_baseline_blake3,
    } = *ratchet_policy;

    // 1. Authenticate predecessor baseline integrity and policy pin (NEVER trust self-baseline!).
    let recomputed_pred = PredecessorBaseline::compute_digest(
        profile_id,
        &predecessor_image_blake3,
        &predecessor_witness_blake3,
        pred_mapped,
        pred_proven,
        pred_unverified,
        pred_nonroot_edges,
    );
    if recomputed_pred != pred_digest {
        return Err(BridgeAuditError::new(
            E_RATCHET_PREDECESSOR_TAMPERED,
            "predecessor baseline_blake3 disagrees with recomputed digest over predecessor fields",
        ));
    }
    if pred_digest != expected_predecessor_baseline_blake3 {
        return Err(BridgeAuditError::new(
            E_RATCHET_UNAUTHENTICATED_PREDECESSOR,
            "predecessor baseline_blake3 does not match policy.expected_predecessor_baseline_blake3",
        ));
    }
    if profile_id != expected_profile_id {
        return Err(BridgeAuditError::new(
            E_RATCHET_PROFILE_MISMATCH,
            format!(
                "predecessor profile_id `{profile_id}` disagrees with policy profile_id `{expected_profile_id}`"
            ),
        ));
    }
    if require_strict_reduction && predecessor_image_blake3 == witness.image_blake3() {
        return Err(BridgeAuditError::new(
            E_RATCHET_SELF_BASELINE_FORBIDDEN,
            "cannot claim strict reduction against candidate's own image_blake3",
        ));
    }

    // 2. Ratchet 1 defense-in-depth: bridge_to_nonroot_subsystem_edges MUST be 0.
    let cand_nonroot_edges = witness.bridge_to_nonroot_subsystem_edges();
    if cand_nonroot_edges != 0 {
        return Err(BridgeAuditError::new(
            E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
            format!("bridge_to_nonroot_subsystem_edges={cand_nonroot_edges} != 0"),
        ));
    }

    // 3. Ratchet 2: frozen absolute ceiling AND monotonic non-regression vs predecessor.
    let cand_unverified = witness.unverified_rx_bytes();
    if cand_unverified > frozen_ceiling {
        return Err(BridgeAuditError::new(
            E_RATCHET_CEILING_EXCEEDED,
            format!(
                "candidate unverified_rx_bytes={cand_unverified} exceeds frozen_ceiling={frozen_ceiling}"
            ),
        ));
    }
    if cand_unverified > pred_unverified {
        return Err(BridgeAuditError::new(
            E_RATCHET_UNVERIFIED_RX_REGRESSION,
            format!(
                "candidate unverified_rx_bytes={cand_unverified} regressed above predecessor {pred_unverified}"
            ),
        ));
    }
    if require_strict_reduction && cand_unverified >= pred_unverified {
        return Err(BridgeAuditError::new(
            E_RATCHET_STRICT_REDUCTION_REQUIRED,
            format!(
                "strict reduction required: candidate unverified_rx_bytes={cand_unverified} is not strictly < predecessor {pred_unverified}"
            ),
        ));
    }

    let delta_vs_predecessor = (cand_unverified as i128 - pred_unverified as i128) as i64;
    let strict_reduction_satisfied = cand_unverified < pred_unverified;
    let candidate_image_blake3 = witness.image_blake3();
    let candidate_witness_blake3 = witness.witness_blake3();
    let total_exec_mapped_bytes = witness.total_exec_mapped_bytes();
    let proven_body_bytes = witness.proven_body_bytes();

    let verdict_blake3 = compute_verdict_blake3(VerdictDigestInput {
        profile_id: expected_profile_id,
        candidate_image_blake3: &candidate_image_blake3,
        candidate_witness_blake3: &candidate_witness_blake3,
        predecessor_baseline_blake3: &pred_digest,
        bridge_to_nonroot_subsystem_edges: cand_nonroot_edges,
        total_exec_mapped_bytes,
        proven_body_bytes,
        unverified_rx_bytes: cand_unverified,
        predecessor_unverified_rx_bytes: pred_unverified,
        frozen_ceiling,
        delta_vs_predecessor,
        strict_reduction_satisfied,
    });

    Ok(RatchetVerdict {
        profile_id: expected_profile_id.clone(),
        candidate_image_blake3,
        candidate_witness_blake3,
        predecessor_baseline_blake3: pred_digest,
        bridge_to_nonroot_subsystem_edges: cand_nonroot_edges,
        total_exec_mapped_bytes,
        proven_body_bytes,
        unverified_rx_bytes: cand_unverified,
        predecessor_unverified_rx_bytes: pred_unverified,
        frozen_ceiling,
        delta_vs_predecessor,
        strict_reduction_satisfied,
        verdict_blake3,
        _sealed: (),
    })
}

// ---------------------------------------------------------------------------
// Unit Tests (Positive Controls + All Mandatory Kill Criteria + Real R5-HW Pattern)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc_core::elf64_loader::{
        ELF_MAGIC, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, EM_X86_64, ET_EXEC, EV_CURRENT, PF_R,
        PF_W,
    };

    const PT_LOAD: u32 = 1;
    const BASE_VADDR: u64 = 0x0020_0000;
    const OS_STEP_VADDR: u64 = 0x0020_1000;
    const CAP_AUTH_VADDR: u64 = 0x0020_2000;
    const GPU_SUB_VADDR: u64 = 0x0020_3000;
    const NVME_SUB_VADDR: u64 = 0x0020_4000;

    fn emit_call_rel32(out: &mut Vec<u8>, insn_vaddr: u64, target_vaddr: u64) {
        let rel = (target_vaddr as i64) - ((insn_vaddr + 5) as i64);
        let disp = i32::try_from(rel).expect("call rel32 fits i32");
        out.push(0xE8);
        out.extend_from_slice(&disp.to_le_bytes());
    }

    fn emit_jmp_rel32(out: &mut Vec<u8>, insn_vaddr: u64, target_vaddr: u64) {
        let rel = (target_vaddr as i64) - ((insn_vaddr + 5) as i64);
        let disp = i32::try_from(rel).expect("jmp rel32 fits i32");
        out.push(0xE9);
        out.extend_from_slice(&disp.to_le_bytes());
    }

    struct SyntheticPvhBuilder {
        rx_pages: usize,
        rx_bytes: Vec<u8>,
        e_entry: u64,
        pt_note: Option<(u64, u32)>,
        rx_memsz_extra: u64,
    }

    impl SyntheticPvhBuilder {
        fn new(rx_pages: usize) -> Self {
            Self {
                rx_pages,
                rx_bytes: vec![0xCCu8; rx_pages * (PAGE_SIZE as usize)],
                e_entry: BASE_VADDR,
                pt_note: None,
                rx_memsz_extra: 0,
            }
        }

        fn write_rx(&mut self, vaddr: u64, code: &[u8]) {
            let off = (vaddr - BASE_VADDR) as usize;
            self.rx_bytes[off..off + code.len()].copy_from_slice(code);
        }

        fn with_xen_note(mut self, note_vaddr: u64, phys32_entry: u32) -> Self {
            let mut note = [0u8; 20];
            note[0..4].copy_from_slice(&4u32.to_le_bytes());
            note[4..8].copy_from_slice(&4u32.to_le_bytes());
            note[8..12].copy_from_slice(&XEN_ELFNOTE_PHYS32_ENTRY.to_le_bytes());
            note[12..16].copy_from_slice(XEN_NOTE_OWNER);
            note[16..20].copy_from_slice(&phys32_entry.to_le_bytes());
            self.write_rx(note_vaddr, &note);
            self.pt_note = Some((note_vaddr, phys32_entry));
            self
        }

        fn build(self) -> LoaderImage<StaticPvh> {
            let rx_file_off: u64 = PAGE_SIZE;
            let rx_filesz = self.rx_bytes.len() as u64;
            let rx_memsz = rx_filesz + self.rx_memsz_extra;
            let rw_file_off = rx_file_off + rx_filesz;
            let rw_vaddr = BASE_VADDR + ((self.rx_pages as u64 + 1) * PAGE_SIZE);
            let total_len = (rw_file_off + PAGE_SIZE) as usize;
            let phnum: u16 = if self.pt_note.is_some() { 3 } else { 2 };

            let mut elf = vec![0u8; total_len];
            elf[0..4].copy_from_slice(&ELF_MAGIC);
            elf[4] = ELFCLASS64;
            elf[5] = ELFDATA2LSB;
            elf[6] = EV_CURRENT;
            elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
            elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
            elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
            elf[24..32].copy_from_slice(&self.e_entry.to_le_bytes());
            elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
            elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
            elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
            elf[56..58].copy_from_slice(&phnum.to_le_bytes());

            // PHDR 0: PF_R | PF_X
            let ph0 = ELF64_EHDR_SIZE;
            elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
            elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
            elf[ph0 + 8..ph0 + 16].copy_from_slice(&rx_file_off.to_le_bytes());
            elf[ph0 + 16..ph0 + 24].copy_from_slice(&BASE_VADDR.to_le_bytes());
            elf[ph0 + 24..ph0 + 32].copy_from_slice(&BASE_VADDR.to_le_bytes());
            elf[ph0 + 32..ph0 + 40].copy_from_slice(&rx_filesz.to_le_bytes());
            elf[ph0 + 40..ph0 + 48].copy_from_slice(&rx_memsz.to_le_bytes());
            elf[ph0 + 48..ph0 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

            // PHDR 1: PF_R | PF_W
            let ph1 = ph0 + usize::from(ELF64_PHENTSIZE);
            elf[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
            elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
            elf[ph1 + 8..ph1 + 16].copy_from_slice(&rw_file_off.to_le_bytes());
            elf[ph1 + 16..ph1 + 24].copy_from_slice(&rw_vaddr.to_le_bytes());
            elf[ph1 + 24..ph1 + 32].copy_from_slice(&rw_vaddr.to_le_bytes());
            elf[ph1 + 32..ph1 + 40].copy_from_slice(&PAGE_SIZE.to_le_bytes());
            elf[ph1 + 40..ph1 + 48].copy_from_slice(&PAGE_SIZE.to_le_bytes());
            elf[ph1 + 48..ph1 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

            if let Some((note_vaddr, _)) = self.pt_note {
                let ph2 = ph1 + usize::from(ELF64_PHENTSIZE);
                let note_off = rx_file_off + (note_vaddr - BASE_VADDR);
                elf[ph2..ph2 + 4].copy_from_slice(&PT_NOTE.to_le_bytes());
                elf[ph2 + 4..ph2 + 8].copy_from_slice(&PF_R.to_le_bytes());
                elf[ph2 + 8..ph2 + 16].copy_from_slice(&note_off.to_le_bytes());
                elf[ph2 + 16..ph2 + 24].copy_from_slice(&note_vaddr.to_le_bytes());
                elf[ph2 + 24..ph2 + 32].copy_from_slice(&note_vaddr.to_le_bytes());
                elf[ph2 + 32..ph2 + 40].copy_from_slice(&20u64.to_le_bytes());
                elf[ph2 + 40..ph2 + 48].copy_from_slice(&20u64.to_le_bytes());
                elf[ph2 + 48..ph2 + 56].copy_from_slice(&4u64.to_le_bytes());
            }

            let rx_start = rx_file_off as usize;
            elf[rx_start..rx_start + self.rx_bytes.len()].copy_from_slice(&self.rx_bytes);
            LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid synthetic StaticPvh")
        }
    }

    fn build_clean_bridge_and_3node_elf() -> (LoaderImage<StaticPvh>, BridgePolicy) {
        let mut b = SyntheticPvhBuilder::new(4).with_xen_note(BASE_VADDR + 0xF00, BASE_VADDR as u32);

        // Bridge at BASE_VADDR:
        //   +0:  cli; xor eax, eax; call os_step; hlt
        //   +9:  IDT IRQ stub: push rax; mov al, 0x20; out 0x20, al; pop rax; iretq
        let mut bridge = Vec::new();
        bridge.push(0xFA); // cli (+0)
        bridge.extend_from_slice(&[0x31, 0xC0]); // xor eax, eax (+1..+3)
        let call_vaddr = BASE_VADDR + bridge.len() as u64;
        emit_call_rel32(&mut bridge, call_vaddr, OS_STEP_VADDR); // +3..+8
        bridge.push(0xF4); // hlt (+8)
        let irq_stub_vaddr = BASE_VADDR + bridge.len() as u64;
        bridge.extend_from_slice(&[0x50, 0xB0, 0x20, 0xE6, 0x20, 0x58, 0x48, 0xCF]); // push rax; mov al,0x20; out 0x20,al; pop rax; iretq
        let bridge_len = bridge.len() as u64;
        b.write_rx(BASE_VADDR, &bridge);

        // Certified root `os_step` at OS_STEP_VADDR: calls cap_auth + gpu_sub, then ret
        let mut root_code = Vec::new();
        root_code.extend_from_slice(&[0x48, 0xD3, 0xE8]); // shr rax, cl (contains 0xE8 ModRM byte — NOT a call!)
        let c0_vaddr = OS_STEP_VADDR + root_code.len() as u64;
        emit_call_rel32(&mut root_code, c0_vaddr, CAP_AUTH_VADDR);
        let c1_vaddr = OS_STEP_VADDR + root_code.len() as u64;
        emit_call_rel32(&mut root_code, c1_vaddr, GPU_SUB_VADDR);
        root_code.push(0xC3); // ret
        let root_len = root_code.len() as u64;
        b.write_rx(OS_STEP_VADDR, &root_code);

        // Certified non-root subsystems
        let cap_code = [0x48u8, 0x31, 0xC0, 0xC3]; // xor rax, rax; ret
        let gpu_code = [0xB8u8, 0x01, 0x00, 0x00, 0x00, 0xC3]; // mov eax, 1; ret
        b.write_rx(CAP_AUTH_VADDR, &cap_code);
        b.write_rx(GPU_SUB_VADDR, &gpu_code);

        let img = b.build();
        let root_range = VaddrRange::new(OS_STEP_VADDR, root_len);
        let cap_range = VaddrRange::new(CAP_AUTH_VADDR, cap_code.len() as u64);
        let gpu_range = VaddrRange::new(GPU_SUB_VADDR, gpu_code.len() as u64);
        let policy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![irq_stub_vaddr],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bridge_len),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: root_range,
            admitted_nonroot_ranges: vec![cap_range, gpu_range],
            proven_body_ranges: vec![root_range, cap_range, gpu_range],
            allow_int3_trap_padding: true,
        };
        (img, policy)
    }

    #[test]
    fn positive_clean_bridge_calling_only_os_step_passes_and_computes_exact_unverified_rx() {
        let (img, policy) = build_clean_bridge_and_3node_elf();
        let witness = audit_bridge_closure(&img, &policy).expect("clean bridge must pass");

        assert_eq!(witness.bridge_to_nonroot_subsystem_edges(), 0);
        assert_eq!(witness.bridge_to_root_edges(), 1);
        assert_eq!(witness.os_step_vaddr(), OS_STEP_VADDR);
        assert_eq!(witness.total_exec_mapped_bytes(), 4 * PAGE_SIZE);
        let expected_proven = policy.root_rx_range.len + 4 + 6;
        assert_eq!(witness.proven_body_bytes(), expected_proven);
        assert_eq!(witness.unverified_rx_bytes(), 4 * PAGE_SIZE - expected_proven);

        // Verify direct call decoder ignores ModRM 0xE8 inside `shr rax, cl` (`48 d3 e8`)!
        let root_rx = img
            .rx_range(OS_STEP_VADDR, policy.root_rx_range.len)
            .expect("root rx");
        let calls = decode_direct_call_rel32_sites(&img, &root_rx).expect("decode root calls");
        assert_eq!(calls.len(), 2);
        assert_eq!(calls[0].target_vaddr, CAP_AUTH_VADDR);
        assert_eq!(calls[1].target_vaddr, GPU_SUB_VADDR);
    }

    /// Mandatory Kill Test #1:
    /// Bridge emits `call rel32` directly to a byte-valid GPU subsystem address even though
    /// `os_step_vaddr` is present in the ELF -> FAILS CLOSED with `E_BRIDGE_DIRECT_SUBSYSTEM_CALL`!
    #[test]
    fn kill1_bridge_direct_gpu_subsystem_call_fails_closed_even_with_os_step_present() {
        let mut b = SyntheticPvhBuilder::new(4);

        // Bridge calls BOTH `os_step_vaddr` AND directly calls `GPU_SUB_VADDR` (exact R5-HW bug!).
        let mut bridge = Vec::new();
        let step_call_vaddr = BASE_VADDR + bridge.len() as u64;
        emit_call_rel32(&mut bridge, step_call_vaddr, OS_STEP_VADDR);
        let bad_call_vaddr = BASE_VADDR + bridge.len() as u64;
        emit_call_rel32(&mut bridge, bad_call_vaddr, GPU_SUB_VADDR);
        bridge.push(0xF4); // hlt
        let bridge_len = bridge.len() as u64;
        b.write_rx(BASE_VADDR, &bridge);

        let root_code = [0x48u8, 0x31, 0xC0, 0xC3];
        let gpu_code = [0xB8u8, 0x01, 0x00, 0x00, 0x00, 0xC3];
        b.write_rx(OS_STEP_VADDR, &root_code);
        b.write_rx(GPU_SUB_VADDR, &gpu_code);

        let img = b.build();
        let root_range = VaddrRange::new(OS_STEP_VADDR, root_code.len() as u64);
        let gpu_range = VaddrRange::new(GPU_SUB_VADDR, gpu_code.len() as u64);
        let policy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bridge_len),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: root_range,
            admitted_nonroot_ranges: vec![gpu_range],
            proven_body_ranges: vec![root_range, gpu_range],
            allow_int3_trap_padding: true,
        };

        let err = audit_bridge_closure(&img, &policy)
            .expect_err("direct GPU subsystem call must fail closed");
        assert_eq!(err.code, E_BRIDGE_DIRECT_SUBSYSTEM_CALL);
        assert_eq!(err.offending_vaddr, Some(bad_call_vaddr));
        assert_eq!(err.offending_target, Some(GPU_SUB_VADDR));
    }

    /// Mandatory Kill Test #2:
    /// Bridge jumps into the *middle* of `os_step` (offset +4) -> FAILS CLOSED with
    /// `E_BRIDGE_UNAPPROVED_EXIT_TARGET`!
    #[test]
    fn kill2_bridge_jump_into_middle_of_os_step_fails_closed() {
        let mut b = SyntheticPvhBuilder::new(3);

        let mut bridge = Vec::new();
        let bad_jmp_vaddr = BASE_VADDR;
        emit_jmp_rel32(&mut bridge, bad_jmp_vaddr, OS_STEP_VADDR + 4);
        let bridge_len = bridge.len() as u64;
        b.write_rx(BASE_VADDR, &bridge);

        // 8-byte root function; offset +4 is inside root_rx_range but NOT os_step_vaddr!
        let root_code = [0x90u8, 0x90, 0x90, 0x90, 0x48, 0x31, 0xC0, 0xC3];
        b.write_rx(OS_STEP_VADDR, &root_code);

        let img = b.build();
        let root_range = VaddrRange::new(OS_STEP_VADDR, root_code.len() as u64);
        let policy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bridge_len),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: root_range,
            admitted_nonroot_ranges: vec![],
            proven_body_ranges: vec![root_range],
            allow_int3_trap_padding: true,
        };

        let err = audit_bridge_closure(&img, &policy)
            .expect_err("jump into middle of os_step (+4) must fail closed");
        assert_eq!(err.code, E_BRIDGE_UNAPPROVED_EXIT_TARGET);
        assert_eq!(err.offending_vaddr, Some(bad_jmp_vaddr));
        assert_eq!(err.offending_target, Some(OS_STEP_VADDR + 4));
    }

    /// Mandatory Kill Test #3:
    /// Bridge contains `call rax` (`0xFF 0xD0`) -> FAILS CLOSED with
    /// `E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN`!
    #[test]
    fn kill3_bridge_indirect_call_rax_fails_closed() {
        let mut b = SyntheticPvhBuilder::new(3);

        let mut bridge = Vec::new();
        emit_call_rel32(&mut bridge, BASE_VADDR, OS_STEP_VADDR);
        let indirect_vaddr = BASE_VADDR + bridge.len() as u64;
        bridge.extend_from_slice(&[0xFF, 0xD0]); // call rax!
        bridge.push(0xF4); // hlt
        let bridge_len = bridge.len() as u64;
        b.write_rx(BASE_VADDR, &bridge);

        let root_code = [0x48u8, 0x31, 0xC0, 0xC3];
        b.write_rx(OS_STEP_VADDR, &root_code);

        let img = b.build();
        let root_range = VaddrRange::new(OS_STEP_VADDR, root_code.len() as u64);
        let policy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bridge_len),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: root_range,
            admitted_nonroot_ranges: vec![],
            proven_body_ranges: vec![root_range],
            allow_int3_trap_padding: true,
        };

        let err = audit_bridge_closure(&img, &policy)
            .expect_err("indirect `call rax` must fail closed");
        assert_eq!(err.code, E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN);
        assert_eq!(err.offending_vaddr, Some(indirect_vaddr));
    }

    /// Mandatory Kill Test #6:
    /// `unverified_rx_bytes` regression against authenticated predecessor -> FAILS CLOSED with
    /// `E_RATCHET_UNVERIFIED_RX_REGRESSION`! Also verifies ceiling, strict reduction, tampered
    /// predecessor, candidate self-baseline, and non-tradability of Ratchet 1 vs Ratchet 2.
    #[test]
    fn kill6_unverified_rx_regression_and_ratchet_invariants_fail_closed() {
        // Predecessor: 4 RX pages, 40 B proven -> unverified = 16,384 - 40 = 16,344 B
        let (pred_img, pred_policy) = build_clean_bridge_and_3node_elf();
        let pred_witness =
            audit_bridge_closure(&pred_img, &pred_policy).expect("predecessor passes");
        let predecessor = PredecessorBaseline::from_witness("noble-r5-pvh", &pred_witness);

        // Candidate A (REGRESSION): adds a 5th RX page (5 pages = 20,480 B) with same proven bytes!
        let mut reg_builder = SyntheticPvhBuilder::new(5);
        let mut bridge = Vec::new();
        emit_call_rel32(&mut bridge, BASE_VADDR, OS_STEP_VADDR);
        bridge.push(0xF4);
        let bridge_len = bridge.len() as u64;
        reg_builder.write_rx(BASE_VADDR, &bridge);
        let root_code = [0x48u8, 0x31, 0xC0, 0xC3];
        reg_builder.write_rx(OS_STEP_VADDR, &root_code);
        let reg_img = reg_builder.build();
        let reg_root = VaddrRange::new(OS_STEP_VADDR, root_code.len() as u64);
        let reg_policy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bridge_len),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: reg_root,
            admitted_nonroot_ranges: vec![],
            proven_body_ranges: vec![reg_root],
            allow_int3_trap_padding: true,
        };

        let ratchet_policy = RatchetPolicy {
            profile_id: "noble-r5-pvh".to_string(),
            frozen_ceiling: 32_768,
            require_strict_reduction: false,
            expected_predecessor_baseline_blake3: predecessor.baseline_blake3,
        };
        let err = evaluate_bridge_and_coverage_ratchets(
            &reg_img,
            &reg_policy,
            &predecessor,
            &ratchet_policy,
        )
        .expect_err("unverified_rx_bytes regression must fail closed");
        assert_eq!(err.code, E_RATCHET_UNVERIFIED_RX_REGRESSION);

        // Candidate B (STRICT IMPROVEMENT): shrinks ELF to 3 RX pages (12,288 B)!
        let mut imp_builder = SyntheticPvhBuilder::new(3);
        imp_builder.write_rx(BASE_VADDR, &bridge);
        imp_builder.write_rx(OS_STEP_VADDR, &root_code);
        let imp_img = imp_builder.build();
        let strict_policy = RatchetPolicy {
            profile_id: "noble-r5-pvh".to_string(),
            frozen_ceiling: 16_384,
            require_strict_reduction: true,
            expected_predecessor_baseline_blake3: predecessor.baseline_blake3,
        };
        let verdict = evaluate_bridge_and_coverage_ratchets(
            &imp_img,
            &reg_policy,
            &predecessor,
            &strict_policy,
        )
        .expect("strictly smaller clean candidate passes");
        assert_eq!(verdict.bridge_to_nonroot_subsystem_edges(), 0);
        assert!(verdict.strict_reduction_satisfied());
        assert!(verdict.delta_vs_predecessor() < 0);

        // Candidate self-baseline attack: constructing baseline from candidate fails pin check!
        let imp_witness = audit_bridge_closure(&imp_img, &reg_policy).expect("imp witness");
        let forged_self = PredecessorBaseline::from_witness("noble-r5-pvh", &imp_witness);
        let err_self = evaluate_bridge_and_coverage_ratchets(
            &imp_img,
            &reg_policy,
            &forged_self,
            &strict_policy,
        )
        .expect_err("candidate self-baseline must fail closed");
        assert_eq!(err_self.code, E_RATCHET_UNAUTHENTICATED_PREDECESSOR);

        // Tampered predecessor (inflated predecessor unverified_rx_bytes) fails closed!
        let mut tampered_pred = predecessor.clone();
        tampered_pred.unverified_rx_bytes = 999_999;
        let err_tamper = evaluate_bridge_and_coverage_ratchets(
            &reg_img,
            &reg_policy,
            &tampered_pred,
            &ratchet_policy,
        )
        .expect_err("tampered predecessor must fail closed");
        assert_eq!(err_tamper.code, E_RATCHET_PREDECESSOR_TAMPERED);

        // Trading Ratchet 1 for Ratchet 2: smaller ELF (3 pages!) BUT with direct GPU bypass call
        // MUST STILL fail closed with E_BRIDGE_DIRECT_SUBSYSTEM_CALL!
        let mut trade_builder = SyntheticPvhBuilder::new(3);
        let mut bad_bridge = Vec::new();
        emit_call_rel32(&mut bad_bridge, BASE_VADDR, OS_STEP_VADDR);
        let bad_cap_vaddr = BASE_VADDR + bad_bridge.len() as u64;
        emit_call_rel32(&mut bad_bridge, bad_cap_vaddr, CAP_AUTH_VADDR);
        bad_bridge.push(0xF4);
        trade_builder.write_rx(BASE_VADDR, &bad_bridge);
        trade_builder.write_rx(OS_STEP_VADDR, &root_code);
        let cap_code = [0x48u8, 0x31, 0xC0, 0xC3];
        trade_builder.write_rx(CAP_AUTH_VADDR, &cap_code);
        let trade_img = trade_builder.build();
        let cap_range = VaddrRange::new(CAP_AUTH_VADDR, cap_code.len() as u64);
        let trade_policy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bad_bridge.len() as u64),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: reg_root,
            admitted_nonroot_ranges: vec![cap_range],
            proven_body_ranges: vec![reg_root, cap_range],
            allow_int3_trap_padding: true,
        };
        let err_trade = evaluate_bridge_and_coverage_ratchets(
            &trade_img,
            &trade_policy,
            &predecessor,
            &strict_policy,
        )
        .expect_err("cannot trade direct subsystem call for fewer unverified RX bytes");
        assert_eq!(err_trade.code, E_BRIDGE_DIRECT_SUBSYSTEM_CALL);
    }

    #[test]
    fn r5_hw_style_pm32_to_64_trampoline_catches_nvme_and_gpu_bypass_edges() {
        // Authentic 57-byte 32-bit protected mode PVH boot stub from `pure_noble_os.rs:5880-5893`
        let mut pm32 = Vec::new();
        pm32.extend_from_slice(&[
            0xFA, 0xFC, 0x0F, 0x20, 0xE0, 0x83, 0xC8, 0x20, 0x0F, 0x22, 0xE0, 0xB8,
        ]);
        pm32.extend_from_slice(&0x0020_F000u32.to_le_bytes());
        pm32.extend_from_slice(&[0x0F, 0x22, 0xD8, 0xB9]);
        pm32.extend_from_slice(&0xC000_0080u32.to_le_bytes());
        pm32.extend_from_slice(&[0x0F, 0x32, 0x0D]);
        pm32.extend_from_slice(&0x0000_0900u32.to_le_bytes());
        pm32.extend_from_slice(&[0x0F, 0x30, 0x0F, 0x20, 0xC0, 0x83, 0xE0, 0xFB, 0x0D]);
        pm32.extend_from_slice(&0x8001_0002u32.to_le_bytes());
        pm32.extend_from_slice(&[0x0F, 0x22, 0xC0, 0x0F, 0x01, 0x15]);
        pm32.extend_from_slice(&0x0021_3000u32.to_le_bytes());
        let start64_vaddr = BASE_VADDR + (pm32.len() as u64) + 7;
        pm32.push(0xEA);
        pm32.extend_from_slice(&(start64_vaddr as u32).to_le_bytes());
        pm32.extend_from_slice(&0x0008u16.to_le_bytes());
        let pm32_len = pm32.len() as u64;

        // 64-bit bridge body: sets rsp, calls os_step, AND (in buggy variant) calls NVME_SUB_VADDR!
        let mut body64_buggy = Vec::new();
        body64_buggy.push(0xBC); // mov esp, 0x0023_4000
        body64_buggy.extend_from_slice(&0x0023_4000u32.to_le_bytes());
        let step_call_vaddr = start64_vaddr + body64_buggy.len() as u64;
        emit_call_rel32(&mut body64_buggy, step_call_vaddr, OS_STEP_VADDR);
        let nvme_bypass_vaddr = start64_vaddr + body64_buggy.len() as u64;
        emit_call_rel32(&mut body64_buggy, nvme_bypass_vaddr, NVME_SUB_VADDR);
        body64_buggy.extend_from_slice(&[0xFA, 0xF4, 0xEB, 0xFC]); // cli; hlt; jmp -4

        let mut bridge_buggy = pm32.clone();
        bridge_buggy.extend_from_slice(&body64_buggy);

        let mut b = SyntheticPvhBuilder::new(5).with_xen_note(BASE_VADDR + 0xF00, BASE_VADDR as u32);
        b.write_rx(BASE_VADDR, &bridge_buggy);
        let root_code = [0x48u8, 0x31, 0xC0, 0xC3];
        let nvme_code = [0x48u8, 0x31, 0xC0, 0xC3];
        let gpu_code = [0xB8u8, 0x01, 0x00, 0x00, 0x00, 0xC3];
        b.write_rx(OS_STEP_VADDR, &root_code);
        b.write_rx(GPU_SUB_VADDR, &gpu_code);
        b.write_rx(NVME_SUB_VADDR, &nvme_code);

        let img_buggy = b.build();
        let root_r = VaddrRange::new(OS_STEP_VADDR, root_code.len() as u64);
        let gpu_r = VaddrRange::new(GPU_SUB_VADDR, gpu_code.len() as u64);
        let nvme_r = VaddrRange::new(NVME_SUB_VADDR, nvme_code.len() as u64);
        let policy_buggy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: Some(VaddrRange::new(BASE_VADDR, pm32_len)),
            idt_entry_vaddrs: vec![],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bridge_buggy.len() as u64),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: root_r,
            admitted_nonroot_ranges: vec![gpu_r, nvme_r],
            proven_body_ranges: vec![root_r, gpu_r, nvme_r],
            allow_int3_trap_padding: true,
        };
        let err = audit_bridge_closure(&img_buggy, &policy_buggy)
            .expect_err("R5-HW NVMe direct call bypass must fail closed");
        assert_eq!(err.code, E_BRIDGE_DIRECT_SUBSYSTEM_CALL);
        assert_eq!(err.offending_vaddr, Some(nvme_bypass_vaddr));
        assert_eq!(err.offending_target, Some(NVME_SUB_VADDR));

        // Now remove the direct NVMe bypass so bridge calls ONLY os_step -> MUST PASS!
        let mut body64_clean = Vec::new();
        body64_clean.push(0xBC);
        body64_clean.extend_from_slice(&0x0023_4000u32.to_le_bytes());
        let clean_step_vaddr = start64_vaddr + body64_clean.len() as u64;
        emit_call_rel32(&mut body64_clean, clean_step_vaddr, OS_STEP_VADDR);
        body64_clean.extend_from_slice(&[0xFA, 0xF4, 0xEB, 0xFC]);
        let mut bridge_clean = pm32;
        bridge_clean.extend_from_slice(&body64_clean);

        let mut b2 =
            SyntheticPvhBuilder::new(5).with_xen_note(BASE_VADDR + 0xF00, BASE_VADDR as u32);
        b2.write_rx(BASE_VADDR, &bridge_clean);
        b2.write_rx(OS_STEP_VADDR, &root_code);
        b2.write_rx(GPU_SUB_VADDR, &gpu_code);
        b2.write_rx(NVME_SUB_VADDR, &nvme_code);
        let img_clean = b2.build();
        let mut policy_clean = policy_buggy;
        policy_clean.bridge_rx_range = VaddrRange::new(BASE_VADDR, bridge_clean.len() as u64);
        let w = audit_bridge_closure(&img_clean, &policy_clean)
            .expect("clean PM32->64 bridge passes");
        assert_eq!(w.bridge_to_nonroot_subsystem_edges(), 0);
        assert_eq!(w.bridge_to_root_edges(), 1);
    }

    #[test]
    fn unclassified_rx_bytes_and_fallthrough_out_of_bounds_fail_closed() {
        // 1. Rogue non-0xCC executable bytes hidden in RX gap -> E_BRIDGE_UNCLASSIFIED_RX_BYTES
        let mut b = SyntheticPvhBuilder::new(3);
        let mut bridge = Vec::new();
        emit_call_rel32(&mut bridge, BASE_VADDR, OS_STEP_VADDR);
        bridge.push(0xF4);
        let bridge_len = bridge.len() as u64;
        b.write_rx(BASE_VADDR, &bridge);
        let root_code = [0x48u8, 0x31, 0xC0, 0xC3];
        b.write_rx(OS_STEP_VADDR, &root_code);
        // Smuggle a hidden `ret` (`0xC3`) inside the RX gap at BASE_VADDR + 0x200!
        b.write_rx(BASE_VADDR + 0x200, &[0x90, 0xC3]);
        let img_rogue = b.build();
        let root_r = VaddrRange::new(OS_STEP_VADDR, root_code.len() as u64);
        let policy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bridge_len),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: root_r,
            admitted_nonroot_ranges: vec![],
            proven_body_ranges: vec![root_r],
            allow_int3_trap_padding: true,
        };
        let err = audit_bridge_closure(&img_rogue, &policy)
            .expect_err("rogue unclassified RX bytes must fail closed");
        assert_eq!(err.code, E_BRIDGE_UNCLASSIFIED_RX_BYTES);
        assert_eq!(err.offending_vaddr, Some(BASE_VADDR + 0x200));

        // 2. Non-file-backed executable BSS tail (p_memsz > p_filesz) -> E_BRIDGE_UNCLASSIFIED_RX_BYTES
        let mut b_tail = SyntheticPvhBuilder::new(3);
        b_tail.rx_memsz_extra = 0x100;
        b_tail.write_rx(BASE_VADDR, &bridge);
        b_tail.write_rx(OS_STEP_VADDR, &root_code);
        let img_tail = b_tail.build();
        let err_tail = audit_bridge_closure(&img_tail, &policy)
            .expect_err("non-file-backed PF_X tail must fail closed");
        assert_eq!(err_tail.code, E_BRIDGE_UNCLASSIFIED_RX_BYTES);

        // 3. Fallthrough off end of bridge_rx_range (missing hlt/ret/jmp) -> E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS
        let mut b_fall = SyntheticPvhBuilder::new(3);
        let mut bad_bridge = Vec::new();
        emit_call_rel32(&mut bad_bridge, BASE_VADDR, OS_STEP_VADDR);
        bad_bridge.push(0x90); // nop at exact end -> falls out of bridge!
        b_fall.write_rx(BASE_VADDR, &bad_bridge);
        b_fall.write_rx(OS_STEP_VADDR, &root_code);
        let img_fall = b_fall.build();
        let mut policy_fall = policy;
        policy_fall.bridge_rx_range = VaddrRange::new(BASE_VADDR, bad_bridge.len() as u64);
        let err_fall = audit_bridge_closure(&img_fall, &policy_fall)
            .expect_err("fallthrough out of bridge bounds must fail closed");
        assert_eq!(err_fall.code, E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS);
    }

    #[test]
    fn mid_instruction_jump_gadget_smuggling_fails_closed() {
        let mut b = SyntheticPvhBuilder::new(4);
        // Smuggle a 5-byte `call GPU_SUB_VADDR` inside `mov rax, imm64` (`0x48 0xB8 <8 bytes>`),
        // then jump +2 bytes into the middle of that `mov` instruction!
        let mut bridge = Vec::new();
        emit_call_rel32(&mut bridge, BASE_VADDR, OS_STEP_VADDR); // +0..+5
        let jmp_vaddr = BASE_VADDR + bridge.len() as u64; // +5..+7
        bridge.extend_from_slice(&[0xEB, 0x02]); // jmp +2 -> lands at +9 (inside mov imm64!)
        let mov_vaddr = BASE_VADDR + bridge.len() as u64; // +7..+17
        bridge.extend_from_slice(&[0x48, 0xB8]); // +7..+9
        let mut hidden_call = Vec::new();
        emit_call_rel32(&mut hidden_call, mov_vaddr + 2, GPU_SUB_VADDR);
        bridge.extend_from_slice(&hidden_call); // +9..+14
        bridge.extend_from_slice(&[0xF4, 0x90, 0x90]); // +14..+17
        bridge.push(0xF4); // +17
        b.write_rx(BASE_VADDR, &bridge);

        let root_code = [0x48u8, 0x31, 0xC0, 0xC3];
        let gpu_code = [0xB8u8, 0x01, 0x00, 0x00, 0x00, 0xC3];
        b.write_rx(OS_STEP_VADDR, &root_code);
        b.write_rx(GPU_SUB_VADDR, &gpu_code);
        let img = b.build();

        let root_r = VaddrRange::new(OS_STEP_VADDR, root_code.len() as u64);
        let gpu_r = VaddrRange::new(GPU_SUB_VADDR, gpu_code.len() as u64);
        let policy = BridgePolicy {
            pvh_boot_entry_vaddr: BASE_VADDR,
            pm32_boot_range: None,
            idt_entry_vaddrs: vec![],
            bridge_rx_range: VaddrRange::new(BASE_VADDR, bridge.len() as u64),
            os_step_vaddr: OS_STEP_VADDR,
            root_rx_range: root_r,
            admitted_nonroot_ranges: vec![gpu_r],
            proven_body_ranges: vec![root_r, gpu_r],
            allow_int3_trap_padding: true,
        };
        let err = audit_bridge_closure(&img, &policy)
            .expect_err("mid-instruction jump smuggling must fail closed");
        assert_eq!(err.code, E_BRIDGE_UNALIGNED_TARGET);
        assert_eq!(err.offending_vaddr, Some(jmp_vaddr));
        assert_eq!(err.offending_target, Some(mov_vaddr + 2));
    }
}
