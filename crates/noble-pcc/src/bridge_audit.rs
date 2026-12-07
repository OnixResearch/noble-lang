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
    ELF64_PHENTSIZE, PAGE_SIZE, PF_X, parse_elf64_header, read_u16_le, read_u32_le, read_u64_le,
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
const COMPOSED_NVME_BRIDGE_RECEIPT_DOMAIN: &str = "noble-pcc-composed-nvme-bridge-receipt/v1";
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
pub const E_BRIDGE_UNAUTHORIZED_MMIO: &str = "E_BRIDGE_UNAUTHORIZED_MMIO";
pub const E_BRIDGE_BOOT_INVARIANT_VIOLATION: &str = "E_BRIDGE_BOOT_INVARIANT_VIOLATION";
pub const E_BRIDGE_FORBIDDEN_RUNTIME_WRITE: &str = "E_BRIDGE_FORBIDDEN_RUNTIME_WRITE";
pub const E_BRIDGE_UNSAFE_HELPER_RET: &str = "E_BRIDGE_UNSAFE_HELPER_RET";
pub const E_BRIDGE_SUBMIT_TX_VIOLATION: &str = "E_BRIDGE_SUBMIT_TX_VIOLATION";
pub const E_BRIDGE_POLL_TX_VIOLATION: &str = "E_BRIDGE_POLL_TX_VIOLATION";
pub const E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME: &str = "E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME";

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
    image_generation: u64,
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

    pub fn image_generation(&self) -> u64 {
        self.image_generation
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
                0 | 1 => (next, InsnControl::Fallthrough),
                6 => {
                    if has_66 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("forbidden 0x66 16-bit prefix on 0xFF /6 push at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        ));
                    }
                    (next, InsnControl::Fallthrough)
                }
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

        // PUSH/POP reg (`0x50..=0x5F`) — forbid 0x66 (16-bit 2-byte push/pop) and 0xF3!
        0x50..=0x5F => {
            if has_66 || has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0x66/0xF3 prefix on push/pop 0x{op:02x} at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Fallthrough)
        }

        // MOVSXD r16/32/64, r/m32 (`0x63`, Mode64 only)
        0x63 if mode == DecodeMode::Mode64 => {
            if has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on MOVSXD at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            let (_, _, _, next) = decode_modrm(bytes, cur, vaddr)?;
            (next, InsnControl::Fallthrough)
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

        // NOP / PAUSE (`0x90`, `0xF3 0x90`), XCHG rAX, r8 (`REX.B 0x90`), XCHG rAX, r (`0x91..=0x97`), CDQ/CQO (`0x99`)
        0x90 => {
            let rex_b = rex.map(|r| r & 0x01).unwrap_or(0);
            if rex_b != 0 && has_f3 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("forbidden 0xF3 prefix on REX.B XCHG 0x90 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                ));
            }
            (cur, InsnControl::Fallthrough)
        }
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

    let root_rx = graph.root_linked_range();
    let root_range = VaddrRange::new(root_rx.vaddr(), root_rx.len());
    let nonroot_ranges: Vec<VaddrRange> = graph
        .nonroot_rx_ranges()
        .iter()
        .map(|r| VaddrRange::new(r.vaddr(), r.len()))
        .collect();
    // Strictly use the consumer-derived non-padding body union (`caller_body ∪ child_bodies`)
    // so inter-function `0xCC` alignment padding inside `root_linked_range` is NEVER credited!
    let proven_body_ranges: Vec<VaddrRange> = graph
        .proven_body_ranges()
        .iter()
        .map(|r| VaddrRange::new(r.vaddr(), r.len()))
        .collect();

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
    image_generation: u64,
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
        image_generation,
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
    h.update(&image_generation.to_le_bytes());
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
    let image_generation = witness.image_generation();
    let candidate_image_blake3 = witness.image_blake3();
    let candidate_witness_blake3 = witness.witness_blake3();
    let total_exec_mapped_bytes = witness.total_exec_mapped_bytes();
    let proven_body_bytes = witness.proven_body_bytes();

    let verdict_blake3 = compute_verdict_blake3(VerdictDigestInput {
        profile_id: expected_profile_id,
        image_generation,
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
        image_generation,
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

// ===========================================================================
// Step 2 Strict Composed NVMe Hardware-Bridge Auditor
// (`audit_composed_nvme_bridge`) — ZERO Caller Hints for PM32/GDT/IDT/CR3!
// ===========================================================================

/// Independently frozen memory-map & RX-layout specification for [`audit_composed_nvme_bridge`].
///
/// **Zero Caller Hints Invariant:**
/// Callers NEVER supply `pm32_boot_range`, `gdtr_vaddr`, `idtr_vaddr`, or `idt_entry_vaddrs`.
/// The auditor derives ALL of them strictly from the ELF bytes:
/// - PM32 boot prefix from `e_entry` through the first `0xEA` far jump,
/// - `CR3`, `CR0.PG|WP`, `CR4.PAE`, `EFER.LME|NXE`, `GDTR` + GDT selector `0x0008` + `0x0010`,
/// - `IDTR` + all 32 IDT descriptors & instruction-boundary terminal fault handlers!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComposedNvmeBridgeSpec {
    /// Contiguous hardware-bridge executable range `[start, start + len)` inside `PF_X`.
    /// ELF `e_entry` (and any Xen `PHYS32_ENTRY` PT_NOTE) MUST equal `bridge_rx_range.start`.
    pub bridge_rx_range: VaddrRange,
    /// Single approved application root entrypoint (`os_step_root_nvme_auth_exec`).
    /// MUST equal `root_rx_range.start`.
    pub os_step_vaddr: u64,
    /// Full linked root executable range (`root_linked_range`) inside `PF_X`.
    pub root_rx_range: VaddrRange,
    /// Exact admitted non-root subsystem RX ranges (any bridge branch/call into any byte fails
    /// closed with `E_BRIDGE_DIRECT_SUBSYSTEM_CALL`).
    pub admitted_nonroot_ranges: Vec<VaddrRange>,
    /// Exact consumer-derived non-padding PCC-proven body ranges (`caller_body ∪ child_bodies`,
    /// strictly excluding inter-function `0xCC` padding) for `unverified_rx_bytes` accounting.
    pub proven_body_ranges: Vec<VaddrRange>,
    /// Whether `0xCC` (`int3`) trap padding in inter-region gaps inside `PF_X` is allowed.
    pub allow_int3_trap_padding: bool,
    /// Expected 4-level PML4 address installed into `CR3` by the PM32 boot prefix.
    pub pml4_vaddr: u64,
    /// Complete static page-table region `[start, start + len)` (PML4/PDPT/PD/PT), forbidden from
    /// all runtime writes.
    pub page_tables_range: VaddrRange,
    /// Architectural GDT/GDTR/IDTR/IDT region `[start, start + len)`, forbidden from all runtime
    /// writes.
    pub gdt_idt_range: VaddrRange,
    /// Bounded dynamic MMIO page-table pool `[start, start + len)` used ONLY during one-shot boot
    /// BAR0 mapping; MUST be disjoint from RAM/guard/protected ranges and unreachable from runtime.
    pub mmio_pt_pool_range: VaddrRange,
    /// Unmapped `P=0` stack guard page `[start, start + len)` immediately below `stack_range`.
    pub stack_guard_range: VaddrRange,
    /// Ring-0 stack range `[start, start + len)` (`stack_top = stack_range.checked_end()`).
    pub stack_range: VaddrRange,
    /// Base virtual address of the 16 KiB `os_world` buffer (`cap_arena` `[+0..+2048)`,
    /// `gpu_disp` `[+4096..+8192)`, `nvme_state` `[+8192..+12288)`).
    pub os_world_vaddr: u64,
    /// Base virtual address of the writable `io_buf` mailbox (`io_buf_len >= 128`).
    pub io_buf_vaddr: u64,
    /// Length of the writable `io_buf` mailbox in bytes (`>= 128`).
    pub io_buf_len: u64,
    /// Bridge-private state page/range `[start, start + len)` (e.g. `rbp`-indexed bridge state
    /// holding boot-initialized `bar0` & `db_stride`, which are strictly immutable in runtime!).
    pub bridge_state_range: VaddrRange,
    /// Optional additional allowed runtime scratch/DMA data ranges (strictly disjoint from
    /// `os_world`, page tables, GDT/IDT, guard, stack, and MMIO PT pool).
    pub runtime_dma_ranges: Vec<VaddrRange>,
    /// NVMe I/O Submission Queue 1 (`IOSQ`) base virtual/physical address (4 KiB page).
    pub nvme_iosq_vaddr: u64,
    /// NVMe I/O Completion Queue 1 (`IOCQ`) base virtual/physical address (4 KiB page).
    pub nvme_iocq_vaddr: u64,
    /// NVMe Admin SQ0 / Admin CQ0 range used ONLY during one-shot boot init (forbidden in runtime).
    pub nvme_admin_queues_range: VaddrRange,
    /// Exact entry virtual address of the runtime loop inside `bridge_rx_range` (strict one-way
    /// barrier: boot setup & boot-only MMIO mapper MUST be unreachable from this address!).
    pub runtime_loop_entry_vaddr: u64,
    /// Byte offset inside `bridge_state_range` holding boot-initialized NVMe `bar0` (`u64`,
    /// strictly read-only in runtime).
    pub state_off_nvme_bar0: u64,
    /// Byte offset inside `bridge_state_range` holding boot-initialized NVMe `db_stride` (`u64`,
    /// strictly read-only in runtime).
    pub state_off_nvme_db_stride: u64,
}

/// One explicitly disclosed hardware/VMM assumption remaining outside the audited ELF bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HardwareAssumptionEntry {
    pub id: String,
    pub category: String,
    pub statement: String,
}

/// Private-constructor strict audit receipt minted exclusively by [`audit_composed_nvme_bridge`].
///
/// - ALL fields are private (accessed strictly through read-only getters).
/// - Intentionally does NOT implement `Deserialize` or `Default`.
/// - Includes an explicit, digest-bound hardware assumptions ledger.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComposedNvmeBridgeReceipt {
    image_blake3: [u8; 32],
    image_generation: u64,
    elf_e_entry: u64,
    derived_pm32_boot_range: VaddrRange,
    derived_mode64_entry_vaddr: u64,
    derived_cr3_pml4_vaddr: u64,
    derived_gdtr_vaddr: u64,
    derived_gdt_base_vaddr: u64,
    derived_idtr_vaddr: u64,
    derived_idt_base_vaddr: u64,
    derived_idt_vector_count: usize,
    derived_idt_handler_vaddrs: Vec<u64>,
    boot_mmio_mapper_audited: bool,
    boot_region_unreachable_from_runtime: bool,
    runtime_loop_entry_vaddr: u64,
    os_step_vaddr: u64,
    bridge_rx_range: RxRange,
    decoded_bridge_insns: usize,
    boot_insns: usize,
    runtime_insns: usize,
    idt_handler_insns: usize,
    verified_helper_count: usize,
    verified_submit_tx_count: usize,
    verified_poll_tx_count: usize,
    bridge_to_root_edges: usize,
    bridge_to_nonroot_subsystem_edges: usize,
    total_exec_mapped_bytes: u64,
    total_exec_memsz_bytes: u64,
    total_exec_filesz_bytes: u64,
    proven_body_bytes: u64,
    unverified_rx_bytes: u64,
    hardware_assumptions: Vec<HardwareAssumptionEntry>,
    receipt_blake3: [u8; 32],
    _sealed: (),
}

impl ComposedNvmeBridgeReceipt {
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn elf_e_entry(&self) -> u64 {
        self.elf_e_entry
    }

    pub fn derived_pm32_boot_range(&self) -> VaddrRange {
        self.derived_pm32_boot_range
    }

    pub fn derived_mode64_entry_vaddr(&self) -> u64 {
        self.derived_mode64_entry_vaddr
    }

    pub fn derived_cr3_pml4_vaddr(&self) -> u64 {
        self.derived_cr3_pml4_vaddr
    }

    pub fn derived_gdtr_vaddr(&self) -> u64 {
        self.derived_gdtr_vaddr
    }

    pub fn derived_gdt_base_vaddr(&self) -> u64 {
        self.derived_gdt_base_vaddr
    }

    pub fn derived_idtr_vaddr(&self) -> u64 {
        self.derived_idtr_vaddr
    }

    pub fn derived_idt_base_vaddr(&self) -> u64 {
        self.derived_idt_base_vaddr
    }

    pub fn derived_idt_vector_count(&self) -> usize {
        self.derived_idt_vector_count
    }

    pub fn derived_idt_handler_vaddrs(&self) -> &[u64] {
        &self.derived_idt_handler_vaddrs
    }

    pub fn boot_mmio_mapper_audited(&self) -> bool {
        self.boot_mmio_mapper_audited
    }

    pub fn boot_region_unreachable_from_runtime(&self) -> bool {
        self.boot_region_unreachable_from_runtime
    }

    pub fn runtime_loop_entry_vaddr(&self) -> u64 {
        self.runtime_loop_entry_vaddr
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

    pub fn boot_insns(&self) -> usize {
        self.boot_insns
    }

    pub fn runtime_insns(&self) -> usize {
        self.runtime_insns
    }

    pub fn idt_handler_insns(&self) -> usize {
        self.idt_handler_insns
    }

    pub fn verified_helper_count(&self) -> usize {
        self.verified_helper_count
    }

    pub fn verified_submit_tx_count(&self) -> usize {
        self.verified_submit_tx_count
    }

    pub fn verified_poll_tx_count(&self) -> usize {
        self.verified_poll_tx_count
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

    pub fn hardware_assumptions(&self) -> &[HardwareAssumptionEntry] {
        &self.hardware_assumptions
    }

    pub fn receipt_blake3(&self) -> [u8; 32] {
        self.receipt_blake3
    }
}

impl PredecessorBaseline {
    /// Construct an authenticated [`PredecessorBaseline`] directly from a prior
    /// [`ComposedNvmeBridgeReceipt`].
    pub fn from_composed_nvme_receipt(
        profile_id: impl Into<String>,
        receipt: &ComposedNvmeBridgeReceipt,
    ) -> Self {
        let profile_id = profile_id.into();
        let predecessor_image_blake3 = receipt.image_blake3();
        let predecessor_witness_blake3 = receipt.receipt_blake3();
        let total_exec_mapped_bytes = receipt.total_exec_mapped_bytes();
        let proven_body_bytes = receipt.proven_body_bytes();
        let unverified_rx_bytes = receipt.unverified_rx_bytes();
        let bridge_to_nonroot_subsystem_edges = receipt.bridge_to_nonroot_subsystem_edges();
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

/// Evaluate BOTH independent monotonic ratchets against a strict [`ComposedNvmeBridgeReceipt`],
/// preserving distinct fail-closed ratchet error codes (`E_RATCHET_CEILING_EXCEEDED`,
/// `E_RATCHET_UNVERIFIED_RX_REGRESSION`, `E_RATCHET_STRICT_REDUCTION_REQUIRED`).
pub fn evaluate_composed_nvme_ratchets(
    receipt: &ComposedNvmeBridgeReceipt,
    predecessor: &PredecessorBaseline,
    ratchet_policy: &RatchetPolicy,
) -> Result<RatchetVerdict, BridgeAuditError> {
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
    if require_strict_reduction && predecessor_image_blake3 == receipt.image_blake3() {
        return Err(BridgeAuditError::new(
            E_RATCHET_SELF_BASELINE_FORBIDDEN,
            "cannot claim strict reduction against candidate's own image_blake3",
        ));
    }

    let cand_nonroot_edges = receipt.bridge_to_nonroot_subsystem_edges();
    if cand_nonroot_edges != 0 {
        return Err(BridgeAuditError::new(
            E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
            format!("bridge_to_nonroot_subsystem_edges={cand_nonroot_edges} != 0"),
        ));
    }

    let cand_unverified = receipt.unverified_rx_bytes();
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
    let image_generation = receipt.image_generation();
    let candidate_image_blake3 = receipt.image_blake3();
    let candidate_witness_blake3 = receipt.receipt_blake3();
    let total_exec_mapped_bytes = receipt.total_exec_mapped_bytes();
    let proven_body_bytes = receipt.proven_body_bytes();

    let verdict_blake3 = compute_verdict_blake3(VerdictDigestInput {
        profile_id: expected_profile_id,
        image_generation,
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
        image_generation,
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

fn canonical_composed_nvme_hardware_assumptions() -> Vec<HardwareAssumptionEntry> {
    vec![
        HardwareAssumptionEntry {
            id: "HW_PVH_LOADER_INTEGRITY".to_string(),
            category: "vmm_boot".to_string(),
            statement: "PVH ELF64 loader (Cloud Hypervisor / QEMU KVM) maps every PT_LOAD verbatim at p_paddr == p_vaddr with zero unverified overlay and begins execution at e_entry.".to_string(),
        },
        HardwareAssumptionEntry {
            id: "HW_X86_MMU_WX_ENFORCEMENT".to_string(),
            category: "cpu_mmu".to_string(),
            statement: "x86-64 CPU/VMM faithfully enforces CR0.PG|WP, EFER.LME|NXE, 4 KiB W^X PTEs, unmapped P=0 stack guard page, and 2 MiB RW+NX MMIO mappings.".to_string(),
        },
        HardwareAssumptionEntry {
            id: "HW_SINGLE_CORE_IF0_POLL_MODE".to_string(),
            category: "concurrency".to_string(),
            statement: "Single-core Ring-0 poll-mode execution with IF=0 (cli) across bridge and os_step transactions; all 32 IDT exception vectors are terminal.".to_string(),
        },
        HardwareAssumptionEntry {
            id: "HW_NVME_PCI_DMA_BOUNDARY".to_string(),
            category: "device_dma".to_string(),
            statement: "PCIe NVMe controller honors submitted IOSQ/IOCQ/PRP1 DMA descriptors and BAR0 MMIO doorbell semantics without rogue DMA outside approved DMA buffers.".to_string(),
        },
    ]
}

// ---------------------------------------------------------------------------
// Detailed x86-64 / Mode32 Instruction Decoder for Strict Semantic Auditing
// ---------------------------------------------------------------------------

const REG_RAX: u8 = 0;
const REG_RCX: u8 = 1;
const REG_RDX: u8 = 2;
const REG_RSP: u8 = 4;
const REG_RBP: u8 = 5;
const REG_RSI: u8 = 6;
const REG_RDI: u8 = 7;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MemAddr {
    rip_relative: bool,
    base: Option<u8>,
    index: Option<u8>,
    scale: u8,
    disp: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum JccCond {
    O,
    No,
    B,
    Ae,
    E,
    Ne,
    Be,
    A,
    S,
    Ns,
    P,
    Np,
    L,
    Ge,
    Le,
    G,
}

impl JccCond {
    fn from_low_nibble(n: u8) -> Self {
        match n & 0x0F {
            0x0 => Self::O,
            0x1 => Self::No,
            0x2 => Self::B,
            0x3 => Self::Ae,
            0x4 => Self::E,
            0x5 => Self::Ne,
            0x6 => Self::Be,
            0x7 => Self::A,
            0x8 => Self::S,
            0x9 => Self::Ns,
            0xA => Self::P,
            0xB => Self::Np,
            0xC => Self::L,
            0xD => Self::Ge,
            0xE => Self::Le,
            _ => Self::G,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AluOp {
    Add,
    Or,
    Adc,
    Sbb,
    And,
    Sub,
    Xor,
    Shl,
    Shr,
    Sar,
    Rol,
    Ror,
    Imul,
    Bts,
    Btr,
    Btc,
    Bt,
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExtendKind {
    ZeroExtend,
    SignExtend,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DetailedOp {
    Nop,
    Cli,
    Sti,
    Cld,
    Std,
    Hlt,
    Ret,
    Iretq,
    CallRel32 { target: u64 },
    JmpRel { target: u64 },
    Jcc { cond: JccCond, target: u64 },
    FarJmp32To64 { target: u64, selector: u16 },
    MovFromCr { cr: u8, dst: u8 },
    MovToCr { cr: u8, src: u8 },
    Rdmsr,
    Wrmsr,
    Rdtsc,
    Lgdt { mem: MemAddr },
    Lidt { mem: MemAddr },
    Invlpg { mem: MemAddr },
    MovSreg { src: u8 },
    Fence,
    PortIn { port_imm: Option<u8>, width: u8 },
    PortOut { port_imm: Option<u8>, width: u8 },
    MovRegImm { dst: u8, imm: u64, width: u8, high8: bool },
    MovRegReg { dst: u8, src: u8, width: u8 },
    MovExtendRegReg {
        dst: u8,
        src: u8,
        dst_width: u8,
        src_width: u8,
        extend: ExtendKind,
        src_high8: bool,
    },
    LoadMem { dst: u8, mem: MemAddr, width: u8, sign_extend: bool },
    StoreMemReg { mem: MemAddr, src: u8, width: u8 },
    StoreMemImm { mem: MemAddr, imm: i64, width: u8 },
    Lea { dst: u8, mem: MemAddr, width: u8 },
    PushReg { src: u8 },
    PushImm { imm: i64 },
    PushMem { mem: MemAddr },
    PopReg { dst: u8 },
    RepMovs { width: u8, rep: bool },
    RepStos { width: u8, rep: bool },
    Lods { width: u8, rep: bool },
    AluRegImm { op: AluOp, dst: u8, imm: i64, width: u8, high8: bool },
    AluRegReg { op: AluOp, dst: u8, src: u8, width: u8 },
    AluRegMem { op: AluOp, dst: u8, mem: MemAddr, width: u8 },
    AluMemImm { op: AluOp, mem: MemAddr, imm: i64, width: u8 },
    AluMemReg { op: AluOp, mem: MemAddr, src: u8, width: u8 },
    IncDecReg { dst: u8, delta: i64, width: u8 },
    IncDecMem { mem: MemAddr, width: u8 },
    UnaryReg { dst: u8 },
    UnaryMem { mem: MemAddr, width: u8 },
    MulDiv,
    CmpTestRegReg { is_test: bool, a: u8, b: u8, width: u8 },
    CmpTestRegImm { is_test: bool, a: u8, imm: i64, width: u8, high8: bool },
    CmpTestMem { mem: MemAddr },
    CmovReg { dst: u8 },
    SetccReg { dst: u8 },
    SetccMem { mem: MemAddr },
    XchgRegReg {
        a: u8,
        b: u8,
        width: u8,
        a_high8: bool,
        b_high8: bool,
    },
    XchgMemReg { mem: MemAddr, reg: u8, width: u8 },
    LoopRel8 { target: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DetailedInsn {
    vaddr: u64,
    len: usize,
    mode: DecodeMode,
    op: DetailedOp,
}

impl DetailedInsn {
    fn next_vaddr(self) -> u64 {
        self.vaddr.wrapping_add(self.len as u64)
    }

    fn control(self) -> InsnControl {
        match self.op {
            DetailedOp::CallRel32 { target } => InsnControl::DirectCall {
                disp32: (target as i64 - self.next_vaddr() as i64) as i32,
                target,
            },
            DetailedOp::JmpRel { target } => InsnControl::DirectJump { target },
            DetailedOp::Jcc { cond: _, target } | DetailedOp::LoopRel8 { target } => {
                InsnControl::ConditionalBranch { target }
            }
            DetailedOp::FarJmp32To64 { target, selector } => {
                InsnControl::FarJump32To64 { target, selector }
            }
            DetailedOp::Ret | DetailedOp::Iretq | DetailedOp::Hlt => InsnControl::Terminator,
            _ => InsnControl::Fallthrough,
        }
    }
}

struct ModRmDetailed {
    reg_raw: u8,
    reg_full: u8,
    rm_reg: Option<u8>,
    mem: Option<MemAddr>,
    next_off: usize,
}

fn decode_modrm_detailed(
    bytes: &[u8],
    off: usize,
    vaddr: u64,
    mode: DecodeMode,
    rex: Option<u8>,
) -> Result<ModRmDetailed, BridgeAuditError> {
    let modrm = *bytes.get(off).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_TRUNCATED_INSTRUCTION,
            format!("truncated ModRM byte at 0x{vaddr:x}"),
            Some(vaddr),
            None,
        )
    })?;
    let rex_r = rex.map_or(0u8, |r| (r >> 2) & 1);
    let rex_x = rex.map_or(0u8, |r| (r >> 1) & 1);
    let rex_b = rex.map_or(0u8, |r| r & 1);
    let mod_bits = (modrm >> 6) & 0x03;
    let reg_raw = (modrm >> 3) & 0x07;
    let rm_raw = modrm & 0x07;
    let reg_full = (rex_r << 3) | reg_raw;
    let mut cur = off + 1;

    if mod_bits == 3 {
        return Ok(ModRmDetailed {
            reg_raw,
            reg_full,
            rm_reg: Some((rex_b << 3) | rm_raw),
            mem: None,
            next_off: cur,
        });
    }

    let mut rip_relative = false;
    let base: Option<u8>;
    let index: Option<u8>;
    let scale: u8;
    let disp: i64;

    if rm_raw == 4 {
        let sib = *bytes.get(cur).ok_or_else(|| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_TRUNCATED_INSTRUCTION,
                format!("truncated SIB byte at 0x{vaddr:x}"),
                Some(vaddr),
                None,
            )
        })?;
        cur += 1;
        scale = 1u8 << ((sib >> 6) & 0x03);
        let idx_full = (rex_x << 3) | ((sib >> 3) & 0x07);
        index = if idx_full == 4 { None } else { Some(idx_full) };
        let base_raw = sib & 0x07;
        if mod_bits == 0 && base_raw == 5 {
            base = None;
            let raw = read_u32_le(bytes, cur).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_TRUNCATED_INSTRUCTION,
                    format!("truncated SIB disp32 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            cur += 4;
            disp = if mode == DecodeMode::Mode32Boot {
                i64::from(raw)
            } else {
                i64::from(raw as i32)
            };
        } else {
            base = Some((rex_b << 3) | base_raw);
            disp = match mod_bits {
                0 => 0,
                1 => {
                    let d = i64::from(read_i8(bytes, cur, vaddr)?);
                    cur += 1;
                    d
                }
                2 => {
                    let d = i64::from(read_i32_le_checked(bytes, cur, vaddr)?);
                    cur += 4;
                    d
                }
                _ => unreachable!(),
            };
        }
    } else if mod_bits == 0 && rm_raw == 5 {
        base = None;
        index = None;
        scale = 1;
        if mode == DecodeMode::Mode32Boot {
            let raw = read_u32_le(bytes, cur).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_TRUNCATED_INSTRUCTION,
                    format!("truncated Mode32 disp32 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            cur += 4;
            disp = i64::from(raw);
        } else {
            rip_relative = true;
            let d = i64::from(read_i32_le_checked(bytes, cur, vaddr)?);
            cur += 4;
            disp = d;
        }
    } else {
        base = Some((rex_b << 3) | rm_raw);
        index = None;
        scale = 1;
        disp = match mod_bits {
            0 => 0,
            1 => {
                let d = i64::from(read_i8(bytes, cur, vaddr)?);
                cur += 1;
                d
            }
            2 => {
                let d = i64::from(read_i32_le_checked(bytes, cur, vaddr)?);
                cur += 4;
                d
            }
            _ => unreachable!(),
        };
    }

    Ok(ModRmDetailed {
        reg_raw,
        reg_full,
        rm_reg: None,
        mem: Some(MemAddr {
            rip_relative,
            base,
            index,
            scale,
            disp,
        }),
        next_off: cur,
    })
}

fn alu_op_from_ext(ext: u8) -> Option<AluOp> {
    match ext {
        0 => Some(AluOp::Add),
        1 => Some(AluOp::Or),
        2 => Some(AluOp::Adc),
        3 => Some(AluOp::Sbb),
        4 => Some(AluOp::And),
        5 => Some(AluOp::Sub),
        6 => Some(AluOp::Xor),
        _ => None,
    }
}

fn shift_op_from_ext(ext: u8) -> Option<AluOp> {
    match ext {
        0 => Some(AluOp::Rol),
        1 => Some(AluOp::Ror),
        4 => Some(AluOp::Shl),
        5 => Some(AluOp::Shr),
        7 => Some(AluOp::Sar),
        _ => None,
    }
}

fn read_signed_imm(
    bytes: &[u8],
    off: usize,
    sz: usize,
    vaddr: u64,
) -> Result<(i64, usize), BridgeAuditError> {
    match sz {
        1 => Ok((i64::from(read_i8(bytes, off, vaddr)?), off + 1)),
        2 => {
            let v = read_u16_le(bytes, off).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_TRUNCATED_INSTRUCTION,
                    format!("truncated imm16 at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            Ok((i64::from(v as i16), off + 2))
        }
        4 => Ok((i64::from(read_i32_le_checked(bytes, off, vaddr)?), off + 4)),
        _ => Err(BridgeAuditError::with_addrs(
            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
            format!("unsupported imm width {sz} at 0x{vaddr:x}"),
            Some(vaddr),
            None,
        )),
    }
}

fn normalize_reg_for_width(reg: u8, width: u8, rex: Option<u8>) -> (u8, bool) {
    if width == 1 && rex.is_none() && (4..=7).contains(&reg) {
        (reg - 4, true)
    } else {
        (reg, false)
    }
}

fn decode_detailed_insn(
    bytes: &[u8],
    start: usize,
    vaddr: u64,
    mode: DecodeMode,
) -> Result<DetailedInsn, BridgeAuditError> {
    // Run the legacy decoder first so prefix, truncation, indirect-transfer, and instruction
    // length boundaries are guaranteed 100% consistent!
    let base_insn = decode_one_insn(bytes, start, vaddr, mode)?;

    let mut cur = start;
    let mut has_66 = false;
    let mut has_f3 = false;
    loop {
        match bytes[cur] {
            0x66 => {
                has_66 = true;
                cur += 1;
            }
            0xF3 => {
                has_f3 = true;
                cur += 1;
            }
            _ => break,
        }
    }
    let mut rex: Option<u8> = None;
    if mode == DecodeMode::Mode64 && (0x40..=0x4F).contains(&bytes[cur]) {
        rex = Some(bytes[cur]);
        cur += 1;
    }
    let rex_w = rex.is_some_and(|r| (r & 0x08) != 0);
    let rex_b = rex.map_or(0u8, |r| r & 1);
    let op_width: u8 = if rex_w {
        8
    } else if has_66 {
        2
    } else {
        4
    };
    let imm_sz = imm16_or_32_size(has_66, rex_w);

    let opcode = bytes[cur];
    cur += 1;

    let op = match opcode {
        0xE8 => match base_insn.control {
            InsnControl::DirectCall { disp32: _, target } => DetailedOp::CallRel32 { target },
            _ => unreachable!(),
        },
        0xE9 | 0xEB => match base_insn.control {
            InsnControl::DirectJump { target } => DetailedOp::JmpRel { target },
            _ => unreachable!(),
        },
        0xEA => match base_insn.control {
            InsnControl::FarJump32To64 { target, selector } => {
                DetailedOp::FarJmp32To64 { target, selector }
            }
            _ => unreachable!(),
        },
        0x70..=0x7F => match base_insn.control {
            InsnControl::ConditionalBranch { target } => DetailedOp::Jcc {
                cond: JccCond::from_low_nibble(opcode),
                target,
            },
            _ => unreachable!(),
        },
        0xE0..=0xE3 => match base_insn.control {
            InsnControl::ConditionalBranch { target } => DetailedOp::LoopRel8 { target },
            _ => unreachable!(),
        },
        0xC3 => DetailedOp::Ret,
        0xCF => DetailedOp::Iretq,
        0xF4 => DetailedOp::Hlt,
        0x90 if rex_b == 0 => DetailedOp::Nop,
        0x90 => DetailedOp::XchgRegReg {
            a: REG_RAX,
            b: (rex_b << 3),
            width: op_width,
            a_high8: false,
            b_high8: false,
        },
        0xFA => DetailedOp::Cli,
        0xFB => DetailedOp::Sti,
        0xFC => DetailedOp::Cld,
        0xFD => DetailedOp::Std,
        0x50..=0x57 => DetailedOp::PushReg {
            src: (rex_b << 3) | (opcode - 0x50),
        },
        0x58..=0x5F => DetailedOp::PopReg {
            dst: (rex_b << 3) | (opcode - 0x58),
        },
        0x63 if mode == DecodeMode::Mode64 => {
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            match (m.rm_reg, m.mem) {
                (Some(r), None) => DetailedOp::MovExtendRegReg {
                    dst: m.reg_full,
                    src: r,
                    dst_width: op_width,
                    src_width: 4,
                    extend: ExtendKind::SignExtend,
                    src_high8: false,
                },
                (None, Some(mem)) => DetailedOp::LoadMem {
                    dst: m.reg_full,
                    mem,
                    width: 4,
                    sign_extend: true,
                },
                _ => unreachable!(),
            }
        }
        0x68 | 0x6A => {
            let (imm, _) = read_signed_imm(bytes, cur, if opcode == 0x6A { 1 } else { 4 }, vaddr)?;
            DetailedOp::PushImm { imm }
        }
        0x91..=0x97 => DetailedOp::XchgRegReg {
            a: REG_RAX,
            b: (rex_b << 3) | (opcode - 0x90),
            width: op_width,
            a_high8: false,
            b_high8: false,
        },
        0x99 => DetailedOp::UnaryReg { dst: REG_RDX },
        0xA4 => DetailedOp::RepMovs {
            width: 1,
            rep: has_f3,
        },
        0xA5 => DetailedOp::RepMovs {
            width: op_width,
            rep: has_f3,
        },
        0xAA => DetailedOp::RepStos {
            width: 1,
            rep: has_f3,
        },
        0xAB => DetailedOp::RepStos {
            width: op_width,
            rep: has_f3,
        },
        0xAC => DetailedOp::Lods {
            width: 1,
            rep: has_f3,
        },
        0xAD => DetailedOp::Lods {
            width: op_width,
            rep: has_f3,
        },
        0xB0..=0xB7 => {
            let raw = (rex_b << 3) | (opcode - 0xB0);
            let (dst, high8) = normalize_reg_for_width(raw, 1, rex);
            DetailedOp::MovRegImm {
                dst,
                imm: u64::from(bytes[cur]),
                width: 1,
                high8,
            }
        }
        0xB8..=0xBF => {
            let dst = (rex_b << 3) | (opcode - 0xB8);
            let imm = if rex_w {
                read_u64_le(bytes, cur).ok_or_else(|| {
                    BridgeAuditError::with_addrs(
                        E_BRIDGE_TRUNCATED_INSTRUCTION,
                        format!("truncated mov imm64 at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    )
                })?
            } else if has_66 {
                u64::from(read_u16_le(bytes, cur).ok_or_else(|| {
                    BridgeAuditError::with_addrs(
                        E_BRIDGE_TRUNCATED_INSTRUCTION,
                        format!("truncated mov imm16 at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    )
                })?)
            } else {
                u64::from(read_u32_le(bytes, cur).ok_or_else(|| {
                    BridgeAuditError::with_addrs(
                        E_BRIDGE_TRUNCATED_INSTRUCTION,
                        format!("truncated mov imm32 at 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    )
                })?)
            };
            DetailedOp::MovRegImm {
                dst,
                imm,
                width: op_width,
                high8: false,
            }
        }
        0xE4 => DetailedOp::PortIn {
            port_imm: Some(bytes[cur]),
            width: 1,
        },
        0xE5 => DetailedOp::PortIn {
            port_imm: Some(bytes[cur]),
            width: if has_66 { 2 } else { 4 },
        },
        0xE6 => DetailedOp::PortOut {
            port_imm: Some(bytes[cur]),
            width: 1,
        },
        0xE7 => DetailedOp::PortOut {
            port_imm: Some(bytes[cur]),
            width: if has_66 { 2 } else { 4 },
        },
        0xEC => DetailedOp::PortIn {
            port_imm: None,
            width: 1,
        },
        0xED => DetailedOp::PortIn {
            port_imm: None,
            width: if has_66 { 2 } else { 4 },
        },
        0xEE => DetailedOp::PortOut {
            port_imm: None,
            width: 1,
        },
        0xEF => DetailedOp::PortOut {
            port_imm: None,
            width: if has_66 { 2 } else { 4 },
        },
        // Standard ALU r/m, r / r, r/m / AL, imm8 / rAX, imm16/32
        0x00..=0x05
        | 0x08..=0x0D
        | 0x10..=0x15
        | 0x18..=0x1D
        | 0x20..=0x25
        | 0x28..=0x2D
        | 0x30..=0x35
        | 0x38..=0x3D => {
            let group = opcode >> 3;
            let sub = opcode & 0x07;
            let w = if matches!(sub, 0 | 2 | 4) { 1 } else { op_width };
            match sub {
                0 | 1 => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let (reg_norm, _) = normalize_reg_for_width(m.reg_full, w, rex);
                    if group == 7 {
                        match (m.rm_reg, m.mem) {
                            (Some(r), None) => {
                                let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                                DetailedOp::CmpTestRegReg {
                                    is_test: false,
                                    a: r_norm,
                                    b: reg_norm,
                                    width: w,
                                }
                            }
                            (None, Some(mem)) => DetailedOp::CmpTestMem { mem },
                            _ => unreachable!(),
                        }
                    } else {
                        let aop = alu_op_from_ext(group).unwrap_or(AluOp::Add);
                        match (m.rm_reg, m.mem) {
                            (Some(r), None) => {
                                let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                                DetailedOp::AluRegReg {
                                    op: aop,
                                    dst: r_norm,
                                    src: reg_norm,
                                    width: w,
                                }
                            }
                            (None, Some(mem)) => DetailedOp::AluMemReg {
                                op: aop,
                                mem,
                                src: reg_norm,
                                width: w,
                            },
                            _ => unreachable!(),
                        }
                    }
                }
                2 | 3 => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let (reg_norm, _) = normalize_reg_for_width(m.reg_full, w, rex);
                    if group == 7 {
                        match (m.rm_reg, m.mem) {
                            (Some(r), None) => {
                                let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                                DetailedOp::CmpTestRegReg {
                                    is_test: false,
                                    a: reg_norm,
                                    b: r_norm,
                                    width: w,
                                }
                            }
                            (None, Some(mem)) => DetailedOp::CmpTestMem { mem },
                            _ => unreachable!(),
                        }
                    } else {
                        let aop = alu_op_from_ext(group).unwrap_or(AluOp::Add);
                        match (m.rm_reg, m.mem) {
                            (Some(r), None) => {
                                let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                                DetailedOp::AluRegReg {
                                    op: aop,
                                    dst: reg_norm,
                                    src: r_norm,
                                    width: w,
                                }
                            }
                            (None, Some(mem)) => DetailedOp::AluRegMem {
                                op: aop,
                                dst: reg_norm,
                                mem,
                                width: w,
                            },
                            _ => unreachable!(),
                        }
                    }
                }
                4 | 5 => {
                    let (imm, _) = read_signed_imm(bytes, cur, if sub == 4 { 1 } else { imm_sz }, vaddr)?;
                    if group == 7 {
                        DetailedOp::CmpTestRegImm {
                            is_test: false,
                            a: REG_RAX,
                            imm,
                            width: w,
                            high8: false,
                        }
                    } else {
                        let aop = alu_op_from_ext(group).unwrap_or(AluOp::Add);
                        DetailedOp::AluRegImm {
                            op: aop,
                            dst: REG_RAX,
                            imm,
                            width: w,
                            high8: false,
                        }
                    }
                }
                _ => unreachable!(),
            }
        }
        0x69 | 0x6B => {
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let sz = if opcode == 0x6B { 1 } else { imm_sz };
            let (imm, _) = read_signed_imm(bytes, m.next_off, sz, vaddr)?;
            match (m.rm_reg, m.mem) {
                (Some(r), None) if r == m.reg_full => DetailedOp::AluRegImm {
                    op: AluOp::Imul,
                    dst: m.reg_full,
                    imm,
                    width: op_width,
                    high8: false,
                },
                (Some(_), None) => DetailedOp::UnaryReg { dst: m.reg_full },
                (None, Some(mem)) => DetailedOp::AluRegMem {
                    op: AluOp::Imul,
                    dst: m.reg_full,
                    mem,
                    width: op_width,
                },
                _ => unreachable!(),
            }
        }
        0x80 | 0x81 | 0x83 => {
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let w = if opcode == 0x80 { 1 } else { op_width };
            let sz = if opcode == 0x81 { imm_sz } else { 1 };
            let (imm, _) = read_signed_imm(bytes, m.next_off, sz, vaddr)?;
            if m.reg_raw == 7 {
                match (m.rm_reg, m.mem) {
                    (Some(r), None) => {
                        let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                        DetailedOp::CmpTestRegImm {
                            is_test: false,
                            a: r_norm,
                            imm,
                            width: w,
                            high8,
                        }
                    }
                    (None, Some(mem)) => DetailedOp::CmpTestMem { mem },
                    _ => unreachable!(),
                }
            } else {
                let aop = alu_op_from_ext(m.reg_raw).unwrap_or(AluOp::Add);
                match (m.rm_reg, m.mem) {
                    (Some(r), None) => {
                        let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                        DetailedOp::AluRegImm {
                            op: aop,
                            dst: r_norm,
                            imm,
                            width: w,
                            high8,
                        }
                    }
                    (None, Some(mem)) => DetailedOp::AluMemImm {
                        op: aop,
                        mem,
                        imm,
                        width: w,
                    },
                    _ => unreachable!(),
                }
            }
        }
        0x84 | 0x85 => {
            let w = if opcode == 0x84 { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let (reg_norm, _) = normalize_reg_for_width(m.reg_full, w, rex);
            match (m.rm_reg, m.mem) {
                (Some(r), None) => {
                    let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::CmpTestRegReg {
                        is_test: true,
                        a: r_norm,
                        b: reg_norm,
                        width: w,
                    }
                }
                (None, Some(mem)) => DetailedOp::CmpTestMem { mem },
                _ => unreachable!(),
            }
        }
        0x86 | 0x87 => {
            let w = if opcode == 0x86 { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let (reg_norm, reg_high8) = normalize_reg_for_width(m.reg_full, w, rex);
            match (m.rm_reg, m.mem) {
                (Some(r), None) => {
                    let (r_norm, r_high8) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::XchgRegReg {
                        a: r_norm,
                        b: reg_norm,
                        width: w,
                        a_high8: r_high8,
                        b_high8: reg_high8,
                    }
                }
                (None, Some(mem)) => DetailedOp::XchgMemReg {
                    mem,
                    reg: reg_norm,
                    width: w,
                },
                _ => unreachable!(),
            }
        }
        0x88 | 0x89 => {
            let w = if opcode == 0x88 { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let (reg_norm, _) = normalize_reg_for_width(m.reg_full, w, rex);
            match (m.rm_reg, m.mem) {
                (Some(r), None) => {
                    let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::MovRegReg {
                        dst: r_norm,
                        src: reg_norm,
                        width: w,
                    }
                }
                (None, Some(mem)) => DetailedOp::StoreMemReg {
                    mem,
                    src: reg_norm,
                    width: w,
                },
                _ => unreachable!(),
            }
        }
        0x8A | 0x8B => {
            let w = if opcode == 0x8A { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let (reg_norm, _) = normalize_reg_for_width(m.reg_full, w, rex);
            match (m.rm_reg, m.mem) {
                (Some(r), None) => {
                    let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::MovRegReg {
                        dst: reg_norm,
                        src: r_norm,
                        width: w,
                    }
                }
                (None, Some(mem)) => DetailedOp::LoadMem {
                    dst: reg_norm,
                    mem,
                    width: w,
                    sign_extend: false,
                },
                _ => unreachable!(),
            }
        }
        0x8D => {
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let mem = m.mem.ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    format!("LEA requires memory operand at 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            DetailedOp::Lea {
                dst: m.reg_full,
                mem,
                width: op_width,
            }
        }
        0x8E => {
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            DetailedOp::MovSreg {
                src: m.rm_reg.unwrap_or(REG_RAX),
            }
        }
        0xA8 | 0xA9 => {
            let w = if opcode == 0xA8 { 1 } else { op_width };
            let (imm, _) = read_signed_imm(bytes, cur, if opcode == 0xA8 { 1 } else { imm_sz }, vaddr)?;
            DetailedOp::CmpTestRegImm {
                is_test: true,
                a: REG_RAX,
                imm,
                width: w,
                high8: false,
            }
        }
        0xC0 | 0xC1 => {
            let w = if opcode == 0xC0 { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let imm = i64::from(bytes[m.next_off]);
            let aop = shift_op_from_ext(m.reg_raw).unwrap_or(AluOp::Other);
            match (m.rm_reg, m.mem) {
                (Some(r), None) => {
                    let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::AluRegImm {
                        op: aop,
                        dst: r_norm,
                        imm,
                        width: w,
                        high8,
                    }
                }
                (None, Some(mem)) => DetailedOp::AluMemImm {
                    op: aop,
                    mem,
                    imm,
                    width: w,
                },
                _ => unreachable!(),
            }
        }
        0xD0..=0xD3 => {
            let w = if matches!(opcode, 0xD0 | 0xD2) { 1 } else { op_width };
            let by_cl = matches!(opcode, 0xD2 | 0xD3);
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let aop = shift_op_from_ext(m.reg_raw).unwrap_or(AluOp::Other);
            match (m.rm_reg, m.mem) {
                (Some(r), None) if !by_cl => {
                    let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::AluRegImm {
                        op: aop,
                        dst: r_norm,
                        imm: 1,
                        width: w,
                        high8,
                    }
                }
                (Some(r), None) => {
                    let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::AluRegReg {
                        op: aop,
                        dst: r_norm,
                        src: REG_RCX,
                        width: w,
                    }
                }
                (None, Some(mem)) if !by_cl => DetailedOp::AluMemImm {
                    op: aop,
                    mem,
                    imm: 1,
                    width: w,
                },
                (None, Some(mem)) => DetailedOp::AluMemReg {
                    op: aop,
                    mem,
                    src: REG_RCX,
                    width: w,
                },
                _ => unreachable!(),
            }
        }
        0xC6 | 0xC7 => {
            let w = if opcode == 0xC6 { 1 } else { op_width };
            let sz = if opcode == 0xC6 { 1 } else { imm_sz };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let (imm, _) = read_signed_imm(bytes, m.next_off, sz, vaddr)?;
            match (m.rm_reg, m.mem) {
                (Some(r), None) => {
                    let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::MovRegImm {
                        dst: r_norm,
                        imm: imm as u64,
                        width: w,
                        high8,
                    }
                }
                (None, Some(mem)) => DetailedOp::StoreMemImm { mem, imm, width: w },
                _ => unreachable!(),
            }
        }
        0xF6 | 0xF7 => {
            let w = if opcode == 0xF6 { 1 } else { op_width };
            let sz = if opcode == 0xF6 { 1 } else { imm_sz };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            if m.reg_raw <= 1 {
                let (imm, _) = read_signed_imm(bytes, m.next_off, sz, vaddr)?;
                match (m.rm_reg, m.mem) {
                    (Some(r), None) => {
                        let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                        DetailedOp::CmpTestRegImm {
                            is_test: true,
                            a: r_norm,
                            imm,
                            width: w,
                            high8,
                        }
                    }
                    (None, Some(mem)) => DetailedOp::CmpTestMem { mem },
                    _ => unreachable!(),
                }
            } else if matches!(m.reg_raw, 2 | 3) {
                match (m.rm_reg, m.mem) {
                    (Some(r), None) => {
                        let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                        DetailedOp::UnaryReg { dst: r_norm }
                    }
                    (None, Some(mem)) => DetailedOp::UnaryMem { mem, width: w },
                    _ => unreachable!(),
                }
            } else {
                // MUL/IMUL/DIV/IDIV clobbers RAX and RDX, read-only on mem
                DetailedOp::MulDiv
            }
        }
        0xFE | 0xFF => {
            let w = if opcode == 0xFE { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            match m.reg_raw {
                0 | 1 => {
                    let delta = if m.reg_raw == 0 { 1 } else { -1 };
                    match (m.rm_reg, m.mem) {
                        (Some(r), None) => {
                            let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                            DetailedOp::IncDecReg {
                                dst: r_norm,
                                delta,
                                width: w,
                            }
                        }
                        (None, Some(mem)) => DetailedOp::IncDecMem { mem, width: w },
                        _ => unreachable!(),
                    }
                }
                6 => match (m.rm_reg, m.mem) {
                    (Some(r), None) => DetailedOp::PushReg { src: r },
                    (None, Some(mem)) => DetailedOp::PushMem { mem },
                    _ => unreachable!(),
                },
                _ => unreachable!(),
            }
        }
        0x0F => {
            let op2 = bytes[cur];
            cur += 1;
            match op2 {
                0x80..=0x8F => match base_insn.control {
                    InsnControl::ConditionalBranch { target } => DetailedOp::Jcc {
                        cond: JccCond::from_low_nibble(op2),
                        target,
                    },
                    _ => unreachable!(),
                },
                0x01 => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let mem = m.mem.ok_or_else(|| {
                        BridgeAuditError::with_addrs(
                            E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                            format!("0x0F 0x01 requires mem operand at 0x{vaddr:x}"),
                            Some(vaddr),
                            None,
                        )
                    })?;
                    match m.reg_raw {
                        2 => DetailedOp::Lgdt { mem },
                        3 => DetailedOp::Lidt { mem },
                        7 => DetailedOp::Invlpg { mem },
                        _ => unreachable!(),
                    }
                }
                0x1F => DetailedOp::Nop,
                0x20 => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    DetailedOp::MovFromCr {
                        cr: m.reg_raw,
                        dst: m.rm_reg.unwrap_or(REG_RAX),
                    }
                }
                0x22 => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    DetailedOp::MovToCr {
                        cr: m.reg_raw,
                        src: m.rm_reg.unwrap_or(REG_RAX),
                    }
                }
                0x30 => DetailedOp::Wrmsr,
                0x31 => DetailedOp::Rdtsc,
                0x32 => DetailedOp::Rdmsr,
                0xAE => DetailedOp::Fence,
                0x40..=0x4F => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    DetailedOp::CmovReg { dst: m.reg_full }
                }
                0x90..=0x9F => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    match (m.rm_reg, m.mem) {
                        (Some(r), None) => DetailedOp::SetccReg { dst: r },
                        (None, Some(mem)) => DetailedOp::SetccMem { mem },
                        _ => unreachable!(),
                    }
                }
                0xAF => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    match (m.rm_reg, m.mem) {
                        (Some(r), None) => DetailedOp::AluRegReg {
                            op: AluOp::Imul,
                            dst: m.reg_full,
                            src: r,
                            width: op_width,
                        },
                        (None, Some(mem)) => DetailedOp::AluRegMem {
                            op: AluOp::Imul,
                            dst: m.reg_full,
                            mem,
                            width: op_width,
                        },
                        _ => unreachable!(),
                    }
                }
                0xB6 | 0xB7 | 0xBE | 0xBF => {
                    let src_w = if matches!(op2, 0xB6 | 0xBE) { 1 } else { 2 };
                    let sign_extend = matches!(op2, 0xBE | 0xBF);
                    let extend = if sign_extend {
                        ExtendKind::SignExtend
                    } else {
                        ExtendKind::ZeroExtend
                    };
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    match (m.rm_reg, m.mem) {
                        (Some(r), None) => {
                            let (src_norm, src_high8) = normalize_reg_for_width(r, src_w, rex);
                            DetailedOp::MovExtendRegReg {
                                dst: m.reg_full,
                                src: src_norm,
                                dst_width: op_width,
                                src_width: src_w,
                                extend,
                                src_high8,
                            }
                        }
                        (None, Some(mem)) => DetailedOp::LoadMem {
                            dst: m.reg_full,
                            mem,
                            width: src_w,
                            sign_extend,
                        },
                        _ => unreachable!(),
                    }
                }
                0xBA => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let bit = i64::from(bytes[m.next_off]);
                    let aop = match m.reg_raw {
                        4 => AluOp::Bt,
                        5 => AluOp::Bts,
                        6 => AluOp::Btr,
                        7 => AluOp::Btc,
                        _ => unreachable!(),
                    };
                    match (m.rm_reg, m.mem) {
                        (Some(r), None) => DetailedOp::AluRegImm {
                            op: aop,
                            dst: r,
                            imm: bit,
                            width: op_width,
                            high8: false,
                        },
                        (None, Some(mem)) if aop == AluOp::Bt => DetailedOp::CmpTestMem { mem },
                        (None, Some(mem)) => DetailedOp::AluMemImm {
                            op: aop,
                            mem,
                            imm: bit,
                            width: op_width,
                        },
                        _ => unreachable!(),
                    }
                }
                0xC8..=0xCF => DetailedOp::UnaryReg {
                    dst: (rex_b << 3) | (op2 - 0xC8),
                },
                _ => unreachable!(),
            }
        }
        _ => unreachable!(),
    };

    Ok(DetailedInsn {
        vaddr,
        len: base_insn.len,
        mode,
        op,
    })
}

// ---------------------------------------------------------------------------
// Strict Composed NVMe Bridge Auditor Implementation (`audit_composed_nvme_bridge`)
// ---------------------------------------------------------------------------

const OS_WORLD_LEN: u64 = 16_384;
const NVME_STATE_OFFSET: u64 = 8_192;
const NVME_CQ_HEAD_OFFSET: u64 = NVME_STATE_OFFSET + 16;
const NVME_SQE_RING_OFFSET: u64 = NVME_STATE_OFFSET + 64;
const NVME_CQE_RING_OFFSET: u64 = NVME_STATE_OFFSET + 1_088;
const NVME_QUEUE_PAGE_LEN: u64 = 4_096;
const MIN_IO_BUF_LEN: u64 = 128;
const IO_BUF_SUB_OP_OFFSET: u64 = 24;
const IO_BUF_OPCODE_OFFSET: u64 = 32;
const IO_BUF_NLB_OFFSET: u64 = 56;
const IO_BUF_PRP1_OFFSET: u64 = 64;
const IO_BUF_POLL_NEW_HEAD_OFFSET: u64 = 104;
const IO_BUF_SUBMIT_NEW_TAIL_OFFSET: u64 = 112;
const NVME_DOORBELL_BASE_OFFSET: i64 = 0x1000;
const IDT_ARCH_VECTOR_COUNT: usize = 32;
/// Minimum required stack headroom below `rsp` at EVERY `call os_step` (strictly covering the
/// 8-byte call return address + `raStaticStackBound = 1,112` bytes of the composed root!).
const ROOT_PEAK_STACK_BYTES: u64 = 1_536;

const CR0_PG: u32 = 0x8000_0000;
const CR0_WP: u32 = 0x0001_0000;
const CR4_PAE: u32 = 0x0000_0020;
const MSR_IA32_EFER: u32 = 0xC000_0080;
const EFER_LME: u32 = 0x0000_0100;
const EFER_NXE: u32 = 0x0000_0800;

const PTE_PRESENT_BIT: u64 = 1 << 0;
const PTE_WRITABLE_BIT: u64 = 1 << 1;
const PTE_USER_BIT: u64 = 1 << 2;
const PTE_PS_BIT: u64 = 1 << 7;
const PTE_NX_BIT: u64 = 1 << 63;
const PTE_ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;

fn read_elf_vaddr_bytes(
    image: &LoaderImage<StaticPvh>,
    vaddr: u64,
    len: usize,
) -> Result<&[u8], BridgeAuditError> {
    let end = range_end_checked(vaddr, len as u64).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!("ELF memory read [0x{vaddr:x}..+0x{len:x}) overflowed u64"),
            Some(vaddr),
            None,
        )
    })?;
    for seg in image.pt_loads() {
        if seg.p_filesz == 0 {
            continue;
        }
        let Some(seg_end) = range_end_checked(seg.p_vaddr, seg.p_filesz) else {
            continue;
        };
        if vaddr >= seg.p_vaddr && end <= seg_end {
            if seg.p_paddr != seg.p_vaddr {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!(
                        "PT_LOAD covering [0x{vaddr:x}..0x{end:x}) has non-identity p_paddr=0x{:x} != p_vaddr=0x{:x}",
                        seg.p_paddr, seg.p_vaddr
                    ),
                    Some(vaddr),
                    Some(seg.p_paddr),
                ));
            }
            let delta = vaddr - seg.p_vaddr;
            let file_off = seg
                .p_offset
                .checked_add(delta)
                .and_then(|o| usize::try_from(o).ok())
                .ok_or_else(|| {
                    BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!("ELF file offset overflow for 0x{vaddr:x}"),
                        Some(vaddr),
                        None,
                    )
                })?;
            let file_end = file_off.checked_add(len).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!("ELF slice end overflow for 0x{vaddr:x}"),
                    Some(vaddr),
                    None,
                )
            })?;
            return image.bytes().get(file_off..file_end).ok_or_else(|| {
                BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!("ELF file truncated for virtual range [0x{vaddr:x}..0x{end:x})"),
                    Some(vaddr),
                    None,
                )
            });
        }
    }
    Err(BridgeAuditError::with_addrs(
        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
        format!("virtual range [0x{vaddr:x}..0x{end:x}) is not file-backed in any PT_LOAD"),
        Some(vaddr),
        None,
    ))
}

fn read_elf_u16(image: &LoaderImage<StaticPvh>, vaddr: u64) -> Result<u16, BridgeAuditError> {
    let b = read_elf_vaddr_bytes(image, vaddr, 2)?;
    Ok(u16::from_le_bytes([b[0], b[1]]))
}

fn read_elf_u32(image: &LoaderImage<StaticPvh>, vaddr: u64) -> Result<u32, BridgeAuditError> {
    let b = read_elf_vaddr_bytes(image, vaddr, 4)?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

fn read_elf_u64(image: &LoaderImage<StaticPvh>, vaddr: u64) -> Result<u64, BridgeAuditError> {
    let b = read_elf_vaddr_bytes(image, vaddr, 8)?;
    Ok(u64::from_le_bytes([
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
    ]))
}

fn range_contains_span(outer: VaddrRange, start: u64, len: u64) -> bool {
    let Some(outer_end) = outer.checked_end() else {
        return false;
    };
    let Some(inner_end) = range_end_checked(start, len) else {
        return false;
    };
    len > 0 && start >= outer.start && inner_end <= outer_end
}

fn spans_overlap(a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> bool {
    if a_len == 0 || b_len == 0 {
        return false;
    }
    let Some(a_end) = range_end_checked(a_start, a_len) else {
        return true;
    };
    let Some(b_end) = range_end_checked(b_start, b_len) else {
        return true;
    };
    a_start < b_end && b_start < a_end
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pm32RegKind {
    Cr0,
    Cr4,
    Efer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pm32Val {
    Unknown,
    Const(u32),
    CtrlBits {
        kind: Pm32RegKind,
        must_set: u32,
        must_clear: u32,
    },
}

impl Pm32Val {
    fn has_bits_set(self, mask: u32, expected_kind: Option<Pm32RegKind>) -> bool {
        match self {
            Self::Const(c) => (c & mask) == mask,
            Self::CtrlBits {
                kind,
                must_set,
                must_clear,
            } => {
                expected_kind.is_none_or(|k| k == kind)
                    && (must_set & mask) == mask
                    && (must_clear & mask) == 0
            }
            Self::Unknown => false,
        }
    }
}

struct DerivedPm32Boot {
    cr3_pml4_vaddr: u64,
    gdtr_vaddr: u64,
    saw_cld: bool,
}

fn eval_pm32_addr(mem: MemAddr, regs: &[Pm32Val; 16]) -> Option<u64> {
    if mem.rip_relative {
        return None;
    }
    let mut acc: i128 = i128::from(mem.disp);
    if let Some(b) = mem.base {
        match regs[usize::from(b)] {
            Pm32Val::Const(v) => acc += i128::from(v),
            _ => return None,
        }
    }
    if let Some(ix) = mem.index {
        match regs[usize::from(ix)] {
            Pm32Val::Const(v) => acc += i128::from(v) * i128::from(mem.scale),
            _ => return None,
        }
    }
    u32::try_from(acc).ok().map(u64::from)
}

fn audit_pm32_boot_prefix(
    pm32_insns: &[DetailedInsn],
    spec: &ComposedNvmeBridgeSpec,
) -> Result<DerivedPm32Boot, BridgeAuditError> {
    let mut regs = [Pm32Val::Unknown; 16];
    let mut saw_cli = false;
    let mut saw_cld = false;
    let mut cr4_pae_set = false;
    let mut derived_cr3: Option<u64> = None;
    let mut efer_lme_nxe_set = false;
    let mut cr0_pg_wp_set = false;
    let mut derived_gdtr: Option<u64> = None;

    for insn in pm32_insns {
        match insn.op {
            DetailedOp::Nop | DetailedOp::Fence => {}
            DetailedOp::Cli => saw_cli = true,
            DetailedOp::Cld => saw_cld = true,
            DetailedOp::Sti => {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!("forbidden STI (IF=1) in PM32 boot prefix at 0x{:x}", insn.vaddr),
                    Some(insn.vaddr),
                    None,
                ));
            }
            DetailedOp::Std => {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!("forbidden STD (DF=1) in PM32 boot prefix at 0x{:x}", insn.vaddr),
                    Some(insn.vaddr),
                    None,
                ));
            }
            DetailedOp::MovRegImm {
                dst,
                imm,
                width: _,
                high8: _,
            } => {
                regs[usize::from(dst)] = Pm32Val::Const(imm as u32);
            }
            DetailedOp::MovRegReg { dst, src, width: _ } => {
                regs[usize::from(dst)] = regs[usize::from(src)];
            }
            DetailedOp::MovFromCr { cr, dst } => {
                regs[usize::from(dst)] = match cr {
                    0 => Pm32Val::CtrlBits {
                        kind: Pm32RegKind::Cr0,
                        must_set: 0,
                        must_clear: 0,
                    },
                    4 => Pm32Val::CtrlBits {
                        kind: Pm32RegKind::Cr4,
                        must_set: 0,
                        must_clear: 0,
                    },
                    3 => derived_cr3
                        .and_then(|v| u32::try_from(v).ok())
                        .map_or(Pm32Val::Unknown, Pm32Val::Const),
                    _ => Pm32Val::Unknown,
                };
            }
            DetailedOp::MovToCr { cr, src } => {
                let val = regs[usize::from(src)];
                match cr {
                    4 => {
                        if !val.has_bits_set(CR4_PAE, Some(Pm32RegKind::Cr4)) {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                                format!(
                                    "PM32 mov cr4 at 0x{:x} fails to statically set CR4.PAE (0x20)",
                                    insn.vaddr
                                ),
                                Some(insn.vaddr),
                                None,
                            ));
                        }
                        cr4_pae_set = true;
                    }
                    3 => match val {
                        Pm32Val::Const(c) => {
                            let cr3_val = u64::from(c);
                            if cr3_val != spec.pml4_vaddr {
                                return Err(BridgeAuditError::with_addrs(
                                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                                    format!(
                                        "PM32 mov cr3 at 0x{:x} installs 0x{cr3_val:x}, expected spec.pml4_vaddr 0x{:x}",
                                        insn.vaddr, spec.pml4_vaddr
                                    ),
                                    Some(insn.vaddr),
                                    Some(cr3_val),
                                ));
                            }
                            derived_cr3 = Some(cr3_val);
                        }
                        _ => {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                                format!(
                                    "PM32 mov cr3 at 0x{:x} installs non-constant PML4 address",
                                    insn.vaddr
                                ),
                                Some(insn.vaddr),
                                None,
                            ));
                        }
                    },
                    0 => {
                        if !val.has_bits_set(CR0_PG | CR0_WP, Some(Pm32RegKind::Cr0)) {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                                format!(
                                    "PM32 mov cr0 at 0x{:x} fails to statically set CR0.PG|WP (0x80010000)",
                                    insn.vaddr
                                ),
                                Some(insn.vaddr),
                                None,
                            ));
                        }
                        cr0_pg_wp_set = true;
                    }
                    other => {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                            format!("unexpected CR{other} write in PM32 boot at 0x{:x}", insn.vaddr),
                            Some(insn.vaddr),
                            None,
                        ));
                    }
                }
            }
            DetailedOp::Rdmsr => {
                if regs[usize::from(REG_RCX)] == Pm32Val::Const(MSR_IA32_EFER) {
                    regs[usize::from(REG_RAX)] = Pm32Val::CtrlBits {
                        kind: Pm32RegKind::Efer,
                        must_set: 0,
                        must_clear: 0,
                    };
                    regs[usize::from(REG_RDX)] = Pm32Val::Unknown;
                } else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "PM32 rdmsr at 0x{:x} targets MSR other than IA32_EFER (0xC0000080)",
                            insn.vaddr
                        ),
                        Some(insn.vaddr),
                        None,
                    ));
                }
            }
            DetailedOp::Wrmsr => {
                if regs[usize::from(REG_RCX)] != Pm32Val::Const(MSR_IA32_EFER) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "PM32 wrmsr at 0x{:x} writes non-IA32_EFER MSR",
                            insn.vaddr
                        ),
                        Some(insn.vaddr),
                        None,
                    ));
                }
                if !regs[usize::from(REG_RAX)]
                    .has_bits_set(EFER_LME | EFER_NXE, Some(Pm32RegKind::Efer))
                {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "PM32 wrmsr(EFER) at 0x{:x} fails to statically set EFER.LME|NXE (0x900)",
                            insn.vaddr
                        ),
                        Some(insn.vaddr),
                        None,
                    ));
                }
                efer_lme_nxe_set = true;
            }
            DetailedOp::AluRegImm {
                op,
                dst,
                imm,
                width: _,
                high8: _,
            } => {
                let imm32 = imm as u32;
                let cur = regs[usize::from(dst)];
                regs[usize::from(dst)] = match (op, cur) {
                    (AluOp::Or, Pm32Val::Const(v)) => Pm32Val::Const(v | imm32),
                    (
                        AluOp::Or,
                        Pm32Val::CtrlBits {
                            kind,
                            must_set,
                            must_clear,
                        },
                    ) => Pm32Val::CtrlBits {
                        kind,
                        must_set: must_set | imm32,
                        must_clear: must_clear & !imm32,
                    },
                    (AluOp::And, Pm32Val::Const(v)) => Pm32Val::Const(v & imm32),
                    (
                        AluOp::And,
                        Pm32Val::CtrlBits {
                            kind,
                            must_set,
                            must_clear,
                        },
                    ) => Pm32Val::CtrlBits {
                        kind,
                        must_set: must_set & imm32,
                        must_clear: must_clear | !imm32,
                    },
                    (AluOp::Add, Pm32Val::Const(v)) => Pm32Val::Const(v.wrapping_add(imm32)),
                    (AluOp::Sub, Pm32Val::Const(v)) => Pm32Val::Const(v.wrapping_sub(imm32)),
                    (AluOp::Xor, Pm32Val::Const(v)) => Pm32Val::Const(v ^ imm32),
                    _ => Pm32Val::Unknown,
                };
            }
            DetailedOp::AluRegReg {
                op,
                dst,
                src,
                width: _,
            } => {
                regs[usize::from(dst)] = if op == AluOp::Xor && dst == src {
                    Pm32Val::Const(0)
                } else if let (Pm32Val::Const(a), Pm32Val::Const(b)) =
                    (regs[usize::from(dst)], regs[usize::from(src)])
                {
                    match op {
                        AluOp::Add => Pm32Val::Const(a.wrapping_add(b)),
                        AluOp::Sub => Pm32Val::Const(a.wrapping_sub(b)),
                        AluOp::Or => Pm32Val::Const(a | b),
                        AluOp::And => Pm32Val::Const(a & b),
                        AluOp::Xor => Pm32Val::Const(a ^ b),
                        _ => Pm32Val::Unknown,
                    }
                } else {
                    Pm32Val::Unknown
                };
            }
            DetailedOp::Lgdt { mem } => {
                let gdtr = eval_pm32_addr(mem, &regs).ok_or_else(|| {
                    BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "PM32 lgdt at 0x{:x} does not resolve to a constant GDTR address",
                            insn.vaddr
                        ),
                        Some(insn.vaddr),
                        None,
                    )
                })?;
                if !range_contains_span(spec.gdt_idt_range, gdtr, 10) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "PM32 lgdt at 0x{:x} loads GDTR 0x{gdtr:x} outside gdt_idt_range [0x{:x}..+0x{:x})",
                            insn.vaddr, spec.gdt_idt_range.start, spec.gdt_idt_range.len
                        ),
                        Some(insn.vaddr),
                        Some(gdtr),
                    ));
                }
                derived_gdtr = Some(gdtr);
            }
            DetailedOp::FarJmp32To64 {
                target: _,
                selector: _,
            } => break,
            _ => {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!(
                        "unexpected instruction {:?} in PM32 boot prefix at 0x{:x}",
                        insn.op, insn.vaddr
                    ),
                    Some(insn.vaddr),
                    None,
                ));
            }
        }
    }

    if !saw_cli {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "PM32 boot prefix must execute `cli` (IF=0) before entering long mode",
        ));
    }
    if !cr4_pae_set {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "PM32 boot prefix did not enable CR4.PAE",
        ));
    }
    let cr3_pml4_vaddr = derived_cr3.ok_or_else(|| {
        BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "PM32 boot prefix did not install CR3 = spec.pml4_vaddr",
        )
    })?;
    if !efer_lme_nxe_set {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "PM32 boot prefix did not enable IA32_EFER.LME|NXE",
        ));
    }
    if !cr0_pg_wp_set {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "PM32 boot prefix did not enable CR0.PG|WP",
        ));
    }
    let gdtr_vaddr = derived_gdtr.ok_or_else(|| {
        BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "PM32 boot prefix did not install GDT via lgdt",
        )
    })?;

    Ok(DerivedPm32Boot {
        cr3_pml4_vaddr,
        gdtr_vaddr,
        saw_cld,
    })
}

/// Proves that EVERY 4 KiB page covering `[vaddr, vaddr + len)` is:
/// 1. File-backed inside a `PT_LOAD` segment with `p_paddr == p_vaddr`, AND
/// 2. Identity-mapped (`phys == virt`, `P = 1`, `U/S = 0`, `NX = 1`) in the static 4-level page
///    table rooted at `pml4_vaddr`,
///
/// guaranteeing that the CPU reads the exact ELF bytes audited by `read_elf_*`.
fn verify_identity_mapped_file_backed_span(
    image: &LoaderImage<StaticPvh>,
    pml4_vaddr: u64,
    page_tables_range: VaddrRange,
    vaddr: u64,
    len: u64,
    label: &str,
) -> Result<(), BridgeAuditError> {
    let len_usize = usize::try_from(len).map_err(|_| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!("{label} span length {len} exceeds usize"),
            Some(vaddr),
            None,
        )
    })?;
    let _ = read_elf_vaddr_bytes(image, vaddr, len_usize)?;
    let (lo, hi) = page_mapped_span(vaddr, len)?;
    let mut page = lo;
    while page < hi {
        let perms = walk_static_page_table(image, pml4_vaddr, page_tables_range, page)?;
        if !perms.present || perms.user || !perms.nx || perms.paddr != page {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "{label} page 0x{page:x} must be identity-mapped Ring-0 NX=1 (got present={} user={} nx={} paddr=0x{:x})",
                    perms.present, perms.user, perms.nx, perms.paddr
                ),
                Some(page),
                Some(perms.paddr),
            ));
        }
        page += PAGE_SIZE;
    }
    Ok(())
}

fn audit_elf_gdt(
    image: &LoaderImage<StaticPvh>,
    pml4_vaddr: u64,
    page_tables_range: VaddrRange,
    gdtr_vaddr: u64,
    gdt_idt_range: VaddrRange,
) -> Result<u64, BridgeAuditError> {
    verify_identity_mapped_file_backed_span(
        image,
        pml4_vaddr,
        page_tables_range,
        gdtr_vaddr,
        10,
        "GDTR",
    )?;
    let limit = read_elf_u16(image, gdtr_vaddr)?;
    let gdt_base = read_elf_u64(image, gdtr_vaddr + 2)?;
    let table_len = u64::from(limit) + 1;
    if table_len < 24 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!("GDT limit {limit} too small (need >= 23 for null + 0x08 + 0x10)"),
            Some(gdtr_vaddr),
            Some(gdt_base),
        ));
    }
    if !range_contains_span(gdt_idt_range, gdt_base, table_len) {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "GDT [0x{gdt_base:x}..+0x{table_len:x}) lies outside gdt_idt_range [0x{:x}..+0x{:x})",
                gdt_idt_range.start, gdt_idt_range.len
            ),
            Some(gdtr_vaddr),
            Some(gdt_base),
        ));
    }
    verify_identity_mapped_file_backed_span(
        image,
        pml4_vaddr,
        page_tables_range,
        gdt_base,
        table_len,
        "GDT",
    )?;

    let null_desc = read_elf_u64(image, gdt_base)?;
    if null_desc != 0 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!("GDT[0] null descriptor must be 0, found 0x{null_desc:016x}"),
            Some(gdt_base),
            None,
        ));
    }
    let code_desc = read_elf_u64(image, gdt_base + 8)?;
    let code_acc = ((code_desc >> 40) & 0xFF) as u8;
    let code_flags = ((code_desc >> 52) & 0x0F) as u8;
    // Present(0x80) | DPL=0(0x00) | S=1(0x10) | Exec=1(0x08); L=1(0x02) & D=0(0x04 clear)
    if (code_acc & 0xF8) != 0x98 || (code_flags & 0x06) != 0x02 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "GDT selector 0x0008 (0x{code_desc:016x}) is not a valid 64-bit Ring-0 code segment"
            ),
            Some(gdt_base + 8),
            None,
        ));
    }
    let data_desc = read_elf_u64(image, gdt_base + 16)?;
    let data_acc = ((data_desc >> 40) & 0xFF) as u8;
    // Present(0x80) | DPL=0(0x00) | S=1(0x10) | Exec=0 | Writable=1(0x02)
    if (data_acc & 0xFA) != 0x92 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "GDT selector 0x0010 (0x{data_desc:016x}) is not a valid Ring-0 writable data segment"
            ),
            Some(gdt_base + 16),
            None,
        ));
    }
    Ok(gdt_base)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StaticPtePerms {
    present: bool,
    writable: bool,
    user: bool,
    nx: bool,
    paddr: u64,
}

fn walk_static_page_table(
    image: &LoaderImage<StaticPvh>,
    pml4_vaddr: u64,
    page_tables_range: VaddrRange,
    vaddr: u64,
) -> Result<StaticPtePerms, BridgeAuditError> {
    let indices = [
        (vaddr >> 39) & 0x1FF,
        (vaddr >> 30) & 0x1FF,
        (vaddr >> 21) & 0x1FF,
        (vaddr >> 12) & 0x1FF,
    ];
    let mut table_addr = pml4_vaddr;
    let mut eff_rw = true;
    let mut eff_us = true;
    let mut eff_nx = false;

    for (level, &idx) in indices.iter().enumerate() {
        if !range_contains_span(page_tables_range, table_addr, PAGE_SIZE) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "page-table walk for 0x{vaddr:x} level {level} references table 0x{table_addr:x} outside page_tables_range"
                ),
                Some(vaddr),
                Some(table_addr),
            ));
        }
        let entry = read_elf_u64(image, table_addr + idx * 8)?;
        if (entry & PTE_PRESENT_BIT) == 0 {
            return Ok(StaticPtePerms {
                present: false,
                writable: false,
                user: false,
                nx: false,
                paddr: 0,
            });
        }
        eff_rw &= (entry & PTE_WRITABLE_BIT) != 0;
        eff_us &= (entry & PTE_USER_BIT) != 0;
        eff_nx |= (entry & PTE_NX_BIT) != 0;

        let is_leaf = level == 3 || ((level == 1 || level == 2) && (entry & PTE_PS_BIT) != 0);
        if is_leaf {
            let page_base = entry & PTE_ADDR_MASK;
            let paddr = match level {
                1 => (page_base & !0x3FFF_FFFF) | (vaddr & 0x3FFF_FFFF),
                2 => (page_base & !0x1F_FFFF) | (vaddr & 0x1F_FFFF),
                _ => page_base | (vaddr & 0xFFF),
            };
            return Ok(StaticPtePerms {
                present: true,
                writable: eff_rw,
                user: eff_us,
                nx: eff_nx,
                paddr,
            });
        }
        table_addr = entry & PTE_ADDR_MASK;
    }

    unreachable!()
}

fn audit_static_wx_page_tables(
    image: &LoaderImage<StaticPvh>,
    pml4_vaddr: u64,
    spec: &ComposedNvmeBridgeSpec,
) -> Result<(), BridgeAuditError> {
    let check_pages = |range: VaddrRange,
                       label: &str,
                       expect_present: bool,
                       expect_rw: bool,
                       expect_nx: bool|
     -> Result<(), BridgeAuditError> {
        let (lo, hi) = page_mapped_span(range.start, range.len)?;
        let mut page = lo;
        while page < hi {
            let perms = walk_static_page_table(image, pml4_vaddr, spec.page_tables_range, page)?;
            if !expect_present {
                if perms.present {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "{label} page 0x{page:x} must be unmapped (P=0) in static page tables"
                        ),
                        Some(page),
                        None,
                    ));
                }
            } else {
                if !perms.present {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "{label} page 0x{page:x} is unmapped (P=0) in static page tables"
                        ),
                        Some(page),
                        None,
                    ));
                }
                if perms.paddr != page {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "{label} page 0x{page:x} maps to non-identity paddr 0x{:x}",
                            perms.paddr
                        ),
                        Some(page),
                        Some(perms.paddr),
                    ));
                }
                if perms.user {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!("{label} page 0x{page:x} has forbidden U/S=1 bit"),
                        Some(page),
                        None,
                    ));
                }
                if perms.writable != expect_rw || perms.nx != expect_nx {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "{label} page 0x{page:x} W^X mismatch: got RW={} NX={}, expected RW={expect_rw} NX={expect_nx}",
                            perms.writable, perms.nx
                        ),
                        Some(page),
                        None,
                    ));
                }
            }
            page += PAGE_SIZE;
        }
        Ok(())
    };

    // Every PF_X segment page MUST be mapped strictly RX (P=1, RW=0, NX=0).
    for seg in image.pt_loads() {
        if (seg.p_flags & PF_X) != 0 && seg.p_memsz > 0 {
            check_pages(
                VaddrRange::new(seg.p_vaddr, seg.p_memsz),
                "PF_X segment",
                true,
                false,
                false,
            )?;
        }
    }
    // Stack guard MUST be unmapped (P=0).
    check_pages(spec.stack_guard_range, "stack_guard", false, false, false)?;
    // Data/state/stack/queue/pool regions MUST be strictly RW+NX (never executable!).
    check_pages(spec.stack_range, "stack", true, true, true)?;
    check_pages(
        VaddrRange::new(spec.os_world_vaddr, OS_WORLD_LEN),
        "os_world",
        true,
        true,
        true,
    )?;
    check_pages(
        VaddrRange::new(spec.io_buf_vaddr, spec.io_buf_len),
        "io_buf",
        true,
        true,
        true,
    )?;
    check_pages(spec.bridge_state_range, "bridge_state", true, true, true)?;
    check_pages(
        VaddrRange::new(spec.nvme_iosq_vaddr, NVME_QUEUE_PAGE_LEN),
        "nvme_iosq",
        true,
        true,
        true,
    )?;
    check_pages(
        VaddrRange::new(spec.nvme_iocq_vaddr, NVME_QUEUE_PAGE_LEN),
        "nvme_iocq",
        true,
        true,
        true,
    )?;
    check_pages(spec.mmio_pt_pool_range, "mmio_pt_pool", true, true, true)?;
    for (idx, dma) in spec.runtime_dma_ranges.iter().enumerate() {
        check_pages(*dma, &format!("runtime_dma[{idx}]"), true, true, true)?;
    }
    // Page tables, GDT/IDT, and admin queues MUST be identity-mapped (phys == virt), Ring-0, and
    // non-executable (P=1, U/S=0, NX=1).
    for (range, label) in [
        (spec.page_tables_range, "page_tables"),
        (spec.gdt_idt_range, "gdt_idt"),
        (spec.nvme_admin_queues_range, "nvme_admin_queues"),
    ] {
        let (lo, hi) = page_mapped_span(range.start, range.len)?;
        let mut page = lo;
        while page < hi {
            let perms = walk_static_page_table(image, pml4_vaddr, spec.page_tables_range, page)?;
            if !perms.present || perms.user || !perms.nx || perms.paddr != page {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!(
                        "{label} page 0x{page:x} must be identity-mapped Ring-0 with NX=1 (got present={} user={} nx={} paddr=0x{:x})",
                        perms.present, perms.user, perms.nx, perms.paddr
                    ),
                    Some(page),
                    Some(perms.paddr),
                ));
            }
            page += PAGE_SIZE;
        }
    }
    Ok(())
}

struct DerivedBootPrologue {
    idtr_vaddr: u64,
    idt_base_vaddr: u64,
    idt_handler_vaddrs: Vec<u64>,
    runtime_entry_rbp: Option<u64>,
    mmio_pt_cursor_state_off: Option<u64>,
    saw_cld: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BootPrologueState {
    regs: [Option<u64>; 16],
    stack: Vec<Option<u64>>,
    rsp_init: bool,
    rsp_offset: Option<i64>,
    df_clear: bool,
}

impl BootPrologueState {
    fn new(pm32_df_clear: bool) -> Self {
        Self {
            regs: [None; 16],
            stack: Vec::new(),
            rsp_init: false,
            rsp_offset: None,
            df_clear: pm32_df_clear,
        }
    }

    fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for i in 0..16 {
            if self.regs[i].is_some() && self.regs[i] != other.regs[i] {
                self.regs[i] = None;
                changed = true;
            }
        }
        if self.stack != other.stack {
            self.stack.clear();
            changed = true;
        }
        if self.rsp_init && !other.rsp_init {
            self.rsp_init = false;
            changed = true;
        }
        if self.rsp_offset.is_some() && self.rsp_offset != other.rsp_offset {
            self.rsp_offset = None;
            changed = true;
        }
        if self.df_clear && !other.df_clear {
            self.df_clear = false;
            changed = true;
        }
        changed
    }
}

fn eval_const_mem_addr(mem: MemAddr, next_vaddr: u64, regs: &[Option<u64>; 16]) -> Option<u64> {
    let mut acc: i128 = i128::from(mem.disp);
    if mem.rip_relative {
        acc += i128::from(next_vaddr);
    }
    if let Some(b) = mem.base {
        acc += i128::from(regs[usize::from(b)]?);
    }
    if let Some(ix) = mem.index {
        acc += i128::from(regs[usize::from(ix)]?) * i128::from(mem.scale);
    }
    u64::try_from(acc).ok()
}

fn audit_mode64_boot_prologue_and_idt(
    image: &LoaderImage<StaticPvh>,
    pml4_vaddr: u64,
    pm32_df_clear: bool,
    insns: &BTreeMap<u64, DetailedInsn>,
    intra_succs: &BTreeMap<u64, Vec<u64>>,
    derived_mode64_entry_vaddr: u64,
    spec: &ComposedNvmeBridgeSpec,
) -> Result<DerivedBootPrologue, BridgeAuditError> {
    let stack_top = spec.stack_range.checked_end().ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "stack_range end overflow")
    })?;

    let mut states: BTreeMap<u64, BootPrologueState> = BTreeMap::new();
    let mut queue: VecDeque<u64> = VecDeque::new();
    states.insert(derived_mode64_entry_vaddr, BootPrologueState::new(pm32_df_clear));
    queue.push_back(derived_mode64_entry_vaddr);

    let mut idtr_candidates: BTreeSet<u64> = BTreeSet::new();
    let mut runtime_rbp_values: Vec<Option<u64>> = Vec::new();
    let mut mmio_pt_cursor_offs: BTreeSet<u64> = BTreeSet::new();
    let mut runtime_entry_df_clear = true;
    let mut runtime_entry_reached = false;
    let mut runtime_entry_rsp_ok = true;

    while let Some(pc) = queue.pop_front() {
        let mut st = states[&pc].clone();
        if pc == spec.runtime_loop_entry_vaddr {
            runtime_entry_reached = true;
            runtime_rbp_values.push(st.regs[usize::from(REG_RBP)]);
            if !st.rsp_init || st.rsp_offset != Some(0) {
                runtime_entry_rsp_ok = false;
            }
            if !st.df_clear {
                runtime_entry_df_clear = false;
            }
            continue;
        }
        let insn = insns[&pc];
        let next = insn.next_vaddr();

        match insn.op {
            DetailedOp::Cld => st.df_clear = true,
            DetailedOp::Std => {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!("forbidden STD (DF=1) in 64-bit boot prologue at 0x{pc:x}"),
                    Some(pc),
                    None,
                ));
            }
            DetailedOp::MovRegImm {
                dst,
                imm,
                width,
                high8: _,
            } => {
                let val = if width == 8 {
                    imm
                } else if width == 4 {
                    imm & 0xFFFF_FFFF
                } else {
                    imm
                };
                if width >= 4 {
                    st.regs[usize::from(dst)] = Some(val);
                    if dst == REG_RSP {
                        if val == stack_top {
                            st.rsp_init = true;
                            st.rsp_offset = Some(0);
                        } else {
                            st.rsp_init = false;
                            st.rsp_offset = None;
                        }
                    }
                } else {
                    st.regs[usize::from(dst)] = None;
                    if dst == REG_RSP {
                        st.rsp_init = false;
                        st.rsp_offset = None;
                    }
                }
            }
            DetailedOp::MovRegReg { dst, src, width } => {
                if width >= 4 {
                    let v = st.regs[usize::from(src)].map(|x| {
                        if width == 4 {
                            x & 0xFFFF_FFFF
                        } else {
                            x
                        }
                    });
                    st.regs[usize::from(dst)] = v;
                    if dst == REG_RSP {
                        if v == Some(stack_top) {
                            st.rsp_init = true;
                            st.rsp_offset = Some(0);
                        } else {
                            st.rsp_init = false;
                            st.rsp_offset = None;
                        }
                    }
                } else {
                    st.regs[usize::from(dst)] = None;
                    if dst == REG_RSP {
                        st.rsp_init = false;
                        st.rsp_offset = None;
                    }
                }
            }
            DetailedOp::MovExtendRegReg {
                dst,
                src: _,
                dst_width: _,
                src_width: _,
                extend: _,
                src_high8: _,
            } => {
                st.regs[usize::from(dst)] = None;
                if dst == REG_RSP {
                    st.rsp_init = false;
                    st.rsp_offset = None;
                }
            }
            DetailedOp::Lea { dst, mem, width } => {
                let addr = eval_const_mem_addr(mem, next, &st.regs).map(|v| {
                    if width == 4 {
                        v & 0xFFFF_FFFF
                    } else {
                        v
                    }
                });
                st.regs[usize::from(dst)] = addr;
                if dst == REG_RSP {
                    if addr == Some(stack_top) {
                        st.rsp_init = true;
                        st.rsp_offset = Some(0);
                    } else {
                        st.rsp_init = false;
                        st.rsp_offset = None;
                    }
                }
            }
            DetailedOp::PushImm { imm } => {
                if st.stack.len() < 32 {
                    st.stack.push(Some(imm as u64));
                }
                st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_sub(8));
                st.regs[usize::from(REG_RSP)] =
                    st.regs[usize::from(REG_RSP)].and_then(|r| r.checked_sub(8));
            }
            DetailedOp::PushReg { src } => {
                if st.stack.len() < 32 {
                    st.stack.push(st.regs[usize::from(src)]);
                }
                st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_sub(8));
                st.regs[usize::from(REG_RSP)] =
                    st.regs[usize::from(REG_RSP)].and_then(|r| r.checked_sub(8));
            }
            DetailedOp::PushMem { mem: _ } => {
                if st.stack.len() < 32 {
                    st.stack.push(None);
                }
                st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_sub(8));
                st.regs[usize::from(REG_RSP)] =
                    st.regs[usize::from(REG_RSP)].and_then(|r| r.checked_sub(8));
            }
            DetailedOp::PopReg { dst } => {
                let val = st.stack.pop().flatten();
                st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_add(8));
                st.regs[usize::from(REG_RSP)] =
                    st.regs[usize::from(REG_RSP)].and_then(|r| r.checked_add(8));
                st.regs[usize::from(dst)] = val;
                if dst == REG_RSP {
                    st.rsp_init = false;
                    st.rsp_offset = None;
                }
            }
            DetailedOp::AluRegReg {
                op: AluOp::Xor,
                dst,
                src,
                width,
            } if dst == src && width >= 4 => {
                st.regs[usize::from(dst)] = Some(0);
                if dst == REG_RSP {
                    st.rsp_init = false;
                    st.rsp_offset = None;
                }
            }
            DetailedOp::AluRegImm {
                op,
                dst,
                imm,
                width,
                high8: _,
            } => {
                st.regs[usize::from(dst)] = if width >= 4 {
                    st.regs[usize::from(dst)].and_then(|v| {
                        let out = match op {
                            AluOp::Add => v.wrapping_add(imm as u64),
                            AluOp::Sub => v.wrapping_sub(imm as u64),
                            AluOp::Or => v | (imm as u64),
                            AluOp::And => v & (imm as u64),
                            AluOp::Xor => v ^ (imm as u64),
                            _ => return None,
                        };
                        Some(if width == 4 { out & 0xFFFF_FFFF } else { out })
                    })
                } else {
                    None
                };
                if dst == REG_RSP {
                    if width == 8 && op == AluOp::Add {
                        st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_add(imm));
                    } else if width == 8 && op == AluOp::Sub {
                        st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_sub(imm));
                    } else {
                        st.rsp_init = false;
                        st.rsp_offset = None;
                    }
                }
            }
            DetailedOp::StoreMemImm { mem, imm, width } => {
                if width >= 4 {
                    if let Some(addr) = eval_const_mem_addr(mem, next, &st.regs) {
                        let stored_val = if width == 4 {
                            (imm as u64) & 0xFFFF_FFFF
                        } else {
                            imm as u64
                        };
                        if stored_val == spec.mmio_pt_pool_range.start
                            && range_contains_span(spec.bridge_state_range, addr, u64::from(width))
                        {
                            mmio_pt_cursor_offs.insert(addr - spec.bridge_state_range.start);
                        }
                    }
                }
            }
            DetailedOp::StoreMemReg { mem, src, width } => {
                if width >= 4 {
                    if let (Some(addr), Some(stored_val)) = (
                        eval_const_mem_addr(mem, next, &st.regs),
                        st.regs[usize::from(src)],
                    ) {
                        if stored_val == spec.mmio_pt_pool_range.start
                            && range_contains_span(spec.bridge_state_range, addr, u64::from(width))
                        {
                            mmio_pt_cursor_offs.insert(addr - spec.bridge_state_range.start);
                        }
                    }
                }
            }
            DetailedOp::Lidt { mem } => {
                let idtr = eval_const_mem_addr(mem, next, &st.regs).ok_or_else(|| {
                    BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "Mode64 lidt at 0x{pc:x} does not resolve to a constant IDTR address"
                        ),
                        Some(pc),
                        None,
                    )
                })?;
                if !range_contains_span(spec.gdt_idt_range, idtr, 10) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "Mode64 lidt at 0x{pc:x} loads IDTR 0x{idtr:x} outside gdt_idt_range"
                        ),
                        Some(pc),
                        Some(idtr),
                    ));
                }
                idtr_candidates.insert(idtr);
            }
            DetailedOp::CallRel32 { target: _ } => {
                // System V ABI preserves callee-saved regs (rbx, rbp, r12..r15, rsp); clobber caller-saved.
                // Helper balance (rsp_delta == 0) is independently proven in Phase 4 (`audit_internal_helpers`).
                for r in [REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RDI, 8, 9, 10, 11] {
                    st.regs[usize::from(r)] = None;
                }
            }
            DetailedOp::LoadMem {
                dst,
                mem: _,
                width: _,
                sign_extend: _,
            }
            | DetailedOp::AluRegReg {
                op: _,
                dst,
                src: _,
                width: _,
            }
            | DetailedOp::AluRegMem {
                op: _,
                dst,
                mem: _,
                width: _,
            }
            | DetailedOp::IncDecReg {
                dst,
                delta: _,
                width: _,
            }
            | DetailedOp::UnaryReg { dst }
            | DetailedOp::CmovReg { dst }
            | DetailedOp::SetccReg { dst }
            | DetailedOp::MovFromCr { cr: _, dst } => {
                st.regs[usize::from(dst)] = None;
                if dst == REG_RSP {
                    st.rsp_init = false;
                    st.rsp_offset = None;
                }
            }
            DetailedOp::MulDiv | DetailedOp::Rdmsr | DetailedOp::Rdtsc => {
                st.regs[usize::from(REG_RAX)] = None;
                st.regs[usize::from(REG_RDX)] = None;
            }
            DetailedOp::PortIn {
                port_imm: _,
                width: _,
            } => {
                st.regs[usize::from(REG_RAX)] = None;
            }
            DetailedOp::XchgRegReg {
                a,
                b,
                width,
                a_high8,
                b_high8,
            } => {
                if width == 8 && !a_high8 && !b_high8 {
                    st.regs.swap(usize::from(a), usize::from(b));
                } else {
                    st.regs[usize::from(a)] = None;
                    st.regs[usize::from(b)] = None;
                }
                if a == REG_RSP || b == REG_RSP {
                    st.rsp_init = false;
                    st.rsp_offset = None;
                }
            }
            DetailedOp::XchgMemReg {
                mem: _,
                reg,
                width: _,
            } => {
                st.regs[usize::from(reg)] = None;
                if reg == REG_RSP {
                    st.rsp_init = false;
                    st.rsp_offset = None;
                }
            }
            DetailedOp::RepMovs { width: _, rep: _ }
            | DetailedOp::RepStos { width: _, rep: _ }
            | DetailedOp::Lods { width: _, rep: _ } => {
                st.regs[usize::from(REG_RCX)] = None;
                st.regs[usize::from(REG_RSI)] = None;
                st.regs[usize::from(REG_RDI)] = None;
            }
            DetailedOp::MovSreg { src } => {
                if let Some(sel) = st.regs[usize::from(src)] {
                    if (sel & 0xFFFF) != 0x0010 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                            format!(
                                "Mode64 mov sreg at 0x{pc:x} loads selector 0x{:04x}, expected 0x0010",
                                sel & 0xFFFF
                            ),
                            Some(pc),
                            None,
                        ));
                    }
                }
            }
            DetailedOp::Nop
            | DetailedOp::Cli
            | DetailedOp::Sti
            | DetailedOp::Hlt
            | DetailedOp::Ret
            | DetailedOp::Iretq
            | DetailedOp::JmpRel { target: _ }
            | DetailedOp::Jcc { cond: _, target: _ }
            | DetailedOp::LoopRel8 { target: _ }
            | DetailedOp::FarJmp32To64 {
                target: _,
                selector: _,
            }
            | DetailedOp::MovToCr { cr: _, src: _ }
            | DetailedOp::Wrmsr
            | DetailedOp::Lgdt { mem: _ }
            | DetailedOp::Invlpg { mem: _ }
            | DetailedOp::Fence
            | DetailedOp::PortOut {
                port_imm: _,
                width: _,
            }
            | DetailedOp::AluMemImm {
                op: _,
                mem: _,
                imm: _,
                width: _,
            }
            | DetailedOp::AluMemReg {
                op: _,
                mem: _,
                src: _,
                width: _,
            }
            | DetailedOp::IncDecMem { mem: _, width: _ }
            | DetailedOp::UnaryMem { mem: _, width: _ }
            | DetailedOp::CmpTestRegReg {
                is_test: _,
                a: _,
                b: _,
                width: _,
            }
            | DetailedOp::CmpTestRegImm {
                is_test: _,
                a: _,
                imm: _,
                width: _,
                high8: _,
            }
            | DetailedOp::CmpTestMem { mem: _ }
            | DetailedOp::SetccMem { mem: _ } => {}
        }

        if let Some(succs) = intra_succs.get(&pc) {
            for &succ in succs {
                if let Some(existing) = states.get_mut(&succ) {
                    if existing.join_from(&st) {
                        queue.push_back(succ);
                    }
                } else {
                    states.insert(succ, st.clone());
                    queue.push_back(succ);
                }
            }
        }
    }

    if !runtime_entry_reached {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "runtime_loop_entry_vaddr 0x{:x} is unreachable from Mode64 boot entry 0x{derived_mode64_entry_vaddr:x}",
                spec.runtime_loop_entry_vaddr
            ),
            Some(derived_mode64_entry_vaddr),
            Some(spec.runtime_loop_entry_vaddr),
        ));
    }
    if !runtime_entry_rsp_ok {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "Mode64 boot prologue does not initialize rsp = stack_top (0x{stack_top:x}) on all paths reaching runtime_loop_entry_vaddr"
            ),
            Some(derived_mode64_entry_vaddr),
            Some(stack_top),
        ));
    }
    if idtr_candidates.len() != 1 {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "Mode64 boot prologue must execute exactly one unique lidt into gdt_idt_range (found {})",
                idtr_candidates.len()
            ),
        ));
    }
    let idtr_vaddr = *idtr_candidates.iter().next().unwrap();

    // Prove IDTR physical identity backing (`phys == virt`, `P=1`, `NX=1`, file-backed `p_paddr == p_vaddr`)
    // BEFORE reading IDTR!
    verify_identity_mapped_file_backed_span(
        image,
        pml4_vaddr,
        spec.page_tables_range,
        idtr_vaddr,
        10,
        "IDTR",
    )?;
    let idt_limit = read_elf_u16(image, idtr_vaddr)?;
    let idt_base_vaddr = read_elf_u64(image, idtr_vaddr + 2)?;
    let idt_len = u64::from(idt_limit) + 1;
    let min_idt_len = (IDT_ARCH_VECTOR_COUNT * 16) as u64;
    if idt_len < min_idt_len {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "IDT limit {idt_limit} covers only {idt_len} bytes, need >= {min_idt_len} for all 32 exception vectors"
            ),
            Some(idtr_vaddr),
            Some(idt_base_vaddr),
        ));
    }
    if !range_contains_span(spec.gdt_idt_range, idt_base_vaddr, idt_len) {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "IDT [0x{idt_base_vaddr:x}..+0x{idt_len:x}) lies outside gdt_idt_range"
            ),
            Some(idtr_vaddr),
            Some(idt_base_vaddr),
        ));
    }
    // Prove EVERY IDT page is identity-mapped (`phys == virt`, `P=1`, `NX=1`) AND file-backed in a
    // `PT_LOAD` (`p_paddr == p_vaddr`) BEFORE reading any IDT gate descriptors!
    verify_identity_mapped_file_backed_span(
        image,
        pml4_vaddr,
        spec.page_tables_range,
        idt_base_vaddr,
        idt_len,
        "IDT",
    )?;

    let mut idt_handler_vaddrs = Vec::with_capacity(IDT_ARCH_VECTOR_COUNT);
    for vec_idx in 0..IDT_ARCH_VECTOR_COUNT {
        let desc_addr = idt_base_vaddr + (vec_idx as u64) * 16;
        let off_lo = read_elf_u16(image, desc_addr)?;
        let selector = read_elf_u16(image, desc_addr + 2)?;
        let ist_type = read_elf_vaddr_bytes(image, desc_addr + 4, 2)?;
        let ist = ist_type[0];
        let type_attr = ist_type[1];
        let off_mid = read_elf_u16(image, desc_addr + 6)?;
        let off_hi = read_elf_u32(image, desc_addr + 8)?;
        let reserved = read_elf_u32(image, desc_addr + 12)?;

        if selector != 0x0008 || ist != 0 || type_attr != 0x8E || reserved != 0 {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "IDT[{vec_idx}] invalid 64-bit interrupt gate: selector=0x{selector:04x} ist={ist} type_attr=0x{type_attr:02x} reserved=0x{reserved:x}"
                ),
                Some(desc_addr),
                None,
            ));
        }
        let handler_vaddr =
            u64::from(off_lo) | (u64::from(off_mid) << 16) | (u64::from(off_hi) << 32);
        if handler_vaddr < derived_mode64_entry_vaddr || !insns.contains_key(&handler_vaddr) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "IDT[{vec_idx}] handler 0x{handler_vaddr:x} does not land on a decoded Mode64 instruction boundary inside bridge_rx_range"
                ),
                Some(desc_addr),
                Some(handler_vaddr),
            ));
        }
        idt_handler_vaddrs.push(handler_vaddr);
    }

    let runtime_entry_rbp = if !runtime_rbp_values.is_empty()
        && runtime_rbp_values
            .iter()
            .all(|v| *v == Some(spec.bridge_state_range.start))
    {
        Some(spec.bridge_state_range.start)
    } else {
        None
    };

    let mmio_pt_cursor_state_off = if mmio_pt_cursor_offs.len() == 1 {
        mmio_pt_cursor_offs.into_iter().next()
    } else {
        None
    };

    Ok(DerivedBootPrologue {
        idtr_vaddr,
        idt_base_vaddr,
        idt_handler_vaddrs,
        runtime_entry_rbp,
        mmio_pt_cursor_state_off,
        saw_cld: runtime_entry_reached && runtime_entry_df_clear,
    })
}

fn bfs_intra(
    seeds: impl IntoIterator<Item = u64>,
    intra_succs: &BTreeMap<u64, Vec<u64>>,
    stop_at: Option<u64>,
) -> BTreeSet<u64> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for s in seeds {
        if visited.insert(s) {
            queue.push_back(s);
        }
    }
    while let Some(u) = queue.pop_front() {
        if stop_at == Some(u) {
            continue;
        }
        if let Some(succs) = intra_succs.get(&u) {
            for &v in succs {
                if visited.insert(v) {
                    queue.push_back(v);
                }
            }
        }
    }
    visited
}

fn bfs_interproc(
    seeds: impl IntoIterator<Item = u64>,
    intra_succs: &BTreeMap<u64, Vec<u64>>,
    internal_call_targets: &BTreeMap<u64, u64>,
) -> BTreeSet<u64> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for s in seeds {
        if visited.insert(s) {
            queue.push_back(s);
        }
    }
    while let Some(u) = queue.pop_front() {
        if let Some(succs) = intra_succs.get(&u) {
            for &v in succs {
                if visited.insert(v) {
                    queue.push_back(v);
                }
            }
        }
        if let Some(&callee) = internal_call_targets.get(&u) {
            if visited.insert(callee) {
                queue.push_back(callee);
            }
        }
    }
    visited
}

fn is_privileged_boot_op(op: DetailedOp) -> bool {
    matches!(
        op,
        DetailedOp::MovFromCr { cr: _, dst: _ }
            | DetailedOp::MovToCr { cr: _, src: _ }
            | DetailedOp::Rdmsr
            | DetailedOp::Wrmsr
            | DetailedOp::Lgdt { mem: _ }
            | DetailedOp::Lidt { mem: _ }
            | DetailedOp::Invlpg { mem: _ }
            | DetailedOp::MovSreg { src: _ }
            | DetailedOp::Sti
            | DetailedOp::Iretq
            | DetailedOp::FarJmp32To64 {
                target: _,
                selector: _
            }
    )
}

fn op_writes_non_stack_memory(op: DetailedOp) -> bool {
    matches!(
        op,
        DetailedOp::StoreMemReg {
            mem: _,
            src: _,
            width: _
        } | DetailedOp::StoreMemImm {
            mem: _,
            imm: _,
            width: _
        } | DetailedOp::AluMemImm {
            op: _,
            mem: _,
            imm: _,
            width: _
        } | DetailedOp::AluMemReg {
            op: _,
            mem: _,
            src: _,
            width: _
        } | DetailedOp::IncDecMem { mem: _, width: _ }
            | DetailedOp::UnaryMem { mem: _, width: _ }
            | DetailedOp::SetccMem { mem: _ }
            | DetailedOp::XchgMemReg {
                mem: _,
                reg: _,
                width: _
            }
            | DetailedOp::RepMovs { width: _, rep: _ }
            | DetailedOp::RepStos { width: _, rep: _ }
    )
}

fn compute_terminal_poweroff_nodes(
    insns: &BTreeMap<u64, DetailedInsn>,
    intra_succs: &BTreeMap<u64, Vec<u64>>,
    internal_call_targets: &BTreeMap<u64, u64>,
    root_exit_insns: &BTreeSet<u64>,
) -> BTreeSet<u64> {
    let mut rev: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for (&u, succs) in intra_succs {
        for &v in succs {
            rev.entry(v).or_default().push(u);
        }
    }
    let mut can_reach_hlt = BTreeSet::new();
    let mut q = VecDeque::new();
    for (&pc, insn) in insns {
        if insn.op == DetailedOp::Hlt {
            can_reach_hlt.insert(pc);
            q.push_back(pc);
        }
    }
    while let Some(v) = q.pop_front() {
        if let Some(preds) = rev.get(&v) {
            for &p in preds {
                if can_reach_hlt.insert(p) {
                    q.push_back(p);
                }
            }
        }
    }

    // A node belongs to a pure terminal poweroff stub iff EVERY instruction reachable from it
    // (intra-procedurally) is a benign terminal/port-IO/ALU/branch op (zero calls, zero ret,
    // zero iretq, zero privileged ops, zero memory writes, zero os_step calls) AND can reach hlt.
    let mut pure_terminal = BTreeSet::new();
    for &start in &can_reach_hlt {
        let reach = bfs_intra([start], intra_succs, None);
        let ok = reach.iter().all(|&pc| {
            let op = insns[&pc].op;
            !matches!(op, DetailedOp::Ret | DetailedOp::Iretq)
                && !is_privileged_boot_op(op)
                && !op_writes_non_stack_memory(op)
                && !internal_call_targets.contains_key(&pc)
                && !root_exit_insns.contains(&pc)
                && can_reach_hlt.contains(&pc)
        });
        if ok {
            pure_terminal.insert(start);
        }
    }
    pure_terminal
}

fn audit_idt_handlers(
    insns: &BTreeMap<u64, DetailedInsn>,
    intra_succs: &BTreeMap<u64, Vec<u64>>,
    internal_call_targets: &BTreeMap<u64, u64>,
    root_exit_insns: &BTreeSet<u64>,
    idt_handler_vaddrs: &[u64],
) -> Result<(BTreeSet<u64>, BTreeSet<u64>), BridgeAuditError> {
    let unique_idt: BTreeSet<u64> = idt_handler_vaddrs.iter().copied().collect();
    let idt_top_nodes = bfs_intra(unique_idt.iter().copied(), intra_succs, None);

    // Every IDT top-level node MUST be terminal (zero iretq, zero ret, zero os_step calls,
    // zero privileged ops, zero non-stack memory writes) and MUST reach `hlt`.
    let mut rev: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for &u in &idt_top_nodes {
        if let Some(succs) = intra_succs.get(&u) {
            for &v in succs {
                if idt_top_nodes.contains(&v) {
                    rev.entry(v).or_default().push(u);
                }
            }
        }
    }
    let mut reaches_hlt = BTreeSet::new();
    let mut q = VecDeque::new();
    for &pc in &idt_top_nodes {
        if insns[&pc].op == DetailedOp::Hlt {
            reaches_hlt.insert(pc);
            q.push_back(pc);
        }
    }
    while let Some(v) = q.pop_front() {
        if let Some(preds) = rev.get(&v) {
            for &p in preds {
                if reaches_hlt.insert(p) {
                    q.push_back(p);
                }
            }
        }
    }

    let mut idt_called_helpers = BTreeSet::new();
    for &pc in &idt_top_nodes {
        let op = insns[&pc].op;
        if op == DetailedOp::Iretq {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!("IDT fault handler at 0x{pc:x} executes forbidden iretq (must be terminal)"),
                Some(pc),
                None,
            ));
        }
        if op == DetailedOp::Ret {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!("top-level IDT fault handler at 0x{pc:x} executes forbidden ret"),
                Some(pc),
                None,
            ));
        }
        if root_exit_insns.contains(&pc) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!("IDT fault handler at 0x{pc:x} calls os_step"),
                Some(pc),
                None,
            ));
        }
        if is_privileged_boot_op(op) || op_writes_non_stack_memory(op) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "IDT fault handler at 0x{pc:x} executes forbidden privileged/memory-write op {:?}",
                    op
                ),
                Some(pc),
                None,
            ));
        }
        if !reaches_hlt.contains(&pc) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!("IDT fault handler node 0x{pc:x} cannot reach terminal hlt"),
                Some(pc),
                None,
            ));
        }
        if let Some(&callee) = internal_call_targets.get(&pc) {
            idt_called_helpers.insert(callee);
        }
    }

    // Any helper called by an IDT handler (e.g. COM1 putc) MUST also execute zero iretq, zero
    // os_step calls, zero privileged ops, and zero non-stack memory writes!
    let idt_helper_closure = bfs_interproc(
        idt_called_helpers.iter().copied(),
        intra_succs,
        internal_call_targets,
    );
    for &pc in &idt_helper_closure {
        let op = insns[&pc].op;
        if op == DetailedOp::Iretq
            || root_exit_insns.contains(&pc)
            || is_privileged_boot_op(op)
            || op_writes_non_stack_memory(op)
        {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "helper called from IDT handler executes forbidden op {:?} at 0x{pc:x}",
                    op
                ),
                Some(pc),
                None,
            ));
        }
    }

    Ok((idt_top_nodes, idt_called_helpers))
}

struct HelperAuditCtx<'a> {
    insns: &'a BTreeMap<u64, DetailedInsn>,
    intra_succs: &'a BTreeMap<u64, Vec<u64>>,
    internal_call_targets: &'a BTreeMap<u64, u64>,
    helper_entries: &'a BTreeSet<u64>,
    idt_only_nodes: &'a BTreeSet<u64>,
    idt_handler_vaddrs: &'a [u64],
    reserved_top_entries: [u64; 3],
    top_level_nodes: &'a BTreeSet<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct HelperStackState {
    rsp_delta: i64,
    reg_rsp_off: [Option<i64>; 16],
}

impl HelperStackState {
    fn entry() -> Self {
        let mut reg_rsp_off = [None; 16];
        reg_rsp_off[usize::from(REG_RSP)] = Some(0);
        Self {
            rsp_delta: 0,
            reg_rsp_off,
        }
    }
}

fn check_helper_mem_write_not_ret_slot(
    mem: MemAddr,
    width: u8,
    st: &HelperStackState,
    pc: u64,
) -> Result<(), BridgeAuditError> {
    let base_off = mem.base.and_then(|b| st.reg_rsp_off[usize::from(b)]);
    let idx_is_rsp = mem
        .index
        .is_some_and(|ix| st.reg_rsp_off[usize::from(ix)].is_some());
    if idx_is_rsp {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_UNSAFE_HELPER_RET,
            format!("helper at 0x{pc:x} performs indexed stack write that may overwrite [rsp] return slot"),
            Some(pc),
            None,
        ));
    }
    if let Some(b_off) = base_off {
        if mem.index.is_some() {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNSAFE_HELPER_RET,
                format!("helper at 0x{pc:x} performs indexed write relative to stack pointer"),
                Some(pc),
                None,
            ));
        }
        let off = b_off.checked_add(mem.disp).ok_or_else(|| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_UNSAFE_HELPER_RET,
                format!("helper stack write offset overflow at 0x{pc:x}"),
                Some(pc),
                None,
            )
        })?;
        let end = off.checked_add(i64::from(width)).ok_or_else(|| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_UNSAFE_HELPER_RET,
                format!("helper stack write end overflow at 0x{pc:x}"),
                Some(pc),
                None,
            )
        })?;
        // `[0..8)` relative to helper entry `rsp_0` is the saved return address!
        // Reject ANY write reaching >= 0 (return slot or caller frame) or below current rsp.
        if end > 0 || off < st.rsp_delta {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNSAFE_HELPER_RET,
                format!(
                    "helper write at 0x{pc:x} targets stack offset [{off}..{end}) overlapping return slot [0..8) or outside frame [{}, 0)",
                    st.rsp_delta
                ),
                Some(pc),
                None,
            ));
        }
    }
    Ok(())
}

fn audit_internal_helpers(
    ctx: &HelperAuditCtx<'_>,
) -> Result<BTreeMap<u64, BTreeSet<u64>>, BridgeAuditError> {
    let idt_entry_set: BTreeSet<u64> = ctx.idt_handler_vaddrs.iter().copied().collect();

    // 1. Top-level boot/runtime/IDT code MUST NEVER execute `ret`!
    for &pc in ctx.top_level_nodes {
        if ctx.insns[&pc].op == DetailedOp::Ret {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNSAFE_HELPER_RET,
                format!("top-level bridge code at 0x{pc:x} executes ret without a valid caller frame"),
                Some(pc),
                None,
            ));
        }
    }

    // 2. Collect every helper's intra-procedural body & verify disjointness from IDT stubs / top entries.
    let mut helper_bodies: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    let mut helper_call_graph: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();

    for &h in ctx.helper_entries {
        if idt_entry_set.contains(&h) || ctx.reserved_top_entries.contains(&h) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNSAFE_HELPER_RET,
                format!("internal call target 0x{h:x} aliases a top-level or IDT fault handler entry"),
                Some(h),
                None,
            ));
        }
        let body = bfs_intra([h], ctx.intra_succs, None);
        let mut callees = BTreeSet::new();
        for &pc in &body {
            if idt_entry_set.contains(&pc) || ctx.idt_only_nodes.contains(&pc) {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNSAFE_HELPER_RET,
                    format!(
                        "helper 0x{h:x} body node 0x{pc:x} overlaps terminal IDT fault stub"
                    ),
                    Some(pc),
                    Some(h),
                ));
            }
            if ctx.insns[&pc].op == DetailedOp::Iretq {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNSAFE_HELPER_RET,
                    format!("helper 0x{h:x} executes forbidden iretq at 0x{pc:x}"),
                    Some(pc),
                    Some(h),
                ));
            }
            if let Some(&callee) = ctx.internal_call_targets.get(&pc) {
                callees.insert(callee);
            }
        }
        helper_bodies.insert(h, body);
        helper_call_graph.insert(h, callees);
    }

    // 3. Enforce strict call-graph acyclicity (zero direct or mutual recursion) via 3-color DFS!
    let mut color: BTreeMap<u64, u8> = BTreeMap::new(); // 0=white, 1=gray, 2=black
    for &h in ctx.helper_entries {
        if color.get(&h).copied().unwrap_or(0) != 0 {
            continue;
        }
        let mut stack: Vec<(u64, bool)> = vec![(h, false)];
        while let Some((node, exiting)) = stack.pop() {
            if exiting {
                color.insert(node, 2);
                continue;
            }
            match color.get(&node).copied().unwrap_or(0) {
                2 => continue,
                1 => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNSAFE_HELPER_RET,
                        format!("recursive helper call cycle detected at 0x{node:x}"),
                        Some(node),
                        None,
                    ));
                }
                _ => {}
            }
            color.insert(node, 1);
            stack.push((node, true));
            if let Some(callees) = helper_call_graph.get(&node) {
                for &callee in callees {
                    match color.get(&callee).copied().unwrap_or(0) {
                        1 => {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_UNSAFE_HELPER_RET,
                                format!(
                                    "recursive helper call edge 0x{node:x} -> 0x{callee:x} forbidden"
                                ),
                                Some(node),
                                Some(callee),
                            ));
                        }
                        0 => stack.push((callee, false)),
                        _ => {}
                    }
                }
            }
        }
    }

    // 4. Per-helper stack-balance fixed-point & `[rsp_0 .. rsp_0 + 8)` return-slot non-overwrite!
    for (&h, body) in &helper_bodies {
        let mut states: BTreeMap<u64, HelperStackState> = BTreeMap::new();
        let mut queue: VecDeque<u64> = VecDeque::new();
        states.insert(h, HelperStackState::entry());
        queue.push_back(h);

        while let Some(pc) = queue.pop_front() {
            let mut st = states[&pc].clone();
            let insn = ctx.insns[&pc];

            match insn.op {
                DetailedOp::PushReg { src: _ }
                | DetailedOp::PushImm { imm: _ }
                | DetailedOp::PushMem { mem: _ } => {
                    st.rsp_delta -= 8;
                    if st.rsp_delta < -4096 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!("helper 0x{h:x} stack frame exceeds 4 KiB at 0x{pc:x}"),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    st.reg_rsp_off[usize::from(REG_RSP)] = Some(st.rsp_delta);
                }
                DetailedOp::PopReg { dst } => {
                    if dst == REG_RSP {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!("helper 0x{h:x} executes forbidden `pop rsp` at 0x{pc:x}"),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    st.rsp_delta += 8;
                    if st.rsp_delta > 0 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!("helper 0x{h:x} stack underflows past return slot at 0x{pc:x}"),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    st.reg_rsp_off[usize::from(REG_RSP)] = Some(st.rsp_delta);
                    st.reg_rsp_off[usize::from(dst)] = None;
                }
                DetailedOp::AluRegImm {
                    op,
                    dst: REG_RSP,
                    imm,
                    width: 8,
                    high8: false,
                } if matches!(op, AluOp::Add | AluOp::Sub) => {
                    let next_delta = if op == AluOp::Sub {
                        st.rsp_delta.checked_sub(imm)
                    } else {
                        st.rsp_delta.checked_add(imm)
                    }
                    .ok_or_else(|| {
                        BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!("helper 0x{h:x} rsp arithmetic overflow at 0x{pc:x}"),
                            Some(pc),
                            Some(h),
                        )
                    })?;
                    if !(-4096..=0).contains(&next_delta) {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!(
                                "helper 0x{h:x} rsp_delta={next_delta} out of [-4096..0] at 0x{pc:x}"
                            ),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    st.rsp_delta = next_delta;
                    st.reg_rsp_off[usize::from(REG_RSP)] = Some(st.rsp_delta);
                }
                DetailedOp::MovRegReg { dst, src, width } => {
                    if dst == REG_RSP {
                        let Some(new_d) = (width == 8).then(|| st.reg_rsp_off[usize::from(src)]).flatten() else {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_UNSAFE_HELPER_RET,
                                format!("helper 0x{h:x} overwrites rsp with non-tracked value at 0x{pc:x}"),
                                Some(pc),
                                Some(h),
                            ));
                        };
                        if !(-4096..=0).contains(&new_d) {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_UNSAFE_HELPER_RET,
                                format!("helper 0x{h:x} sets out-of-range rsp_delta={new_d} at 0x{pc:x}"),
                                Some(pc),
                                Some(h),
                            ));
                        }
                        st.rsp_delta = new_d;
                        st.reg_rsp_off[usize::from(REG_RSP)] = Some(new_d);
                    } else {
                        st.reg_rsp_off[usize::from(dst)] = if width == 8 {
                            st.reg_rsp_off[usize::from(src)]
                        } else {
                            None
                        };
                    }
                }
                DetailedOp::Lea { dst, mem, width } => {
                    let derived_off = if width == 8 && !mem.rip_relative && mem.index.is_none() {
                        mem.base
                            .and_then(|b| st.reg_rsp_off[usize::from(b)])
                            .and_then(|b_off| b_off.checked_add(mem.disp))
                    } else {
                        None
                    };
                    if dst == REG_RSP {
                        let Some(new_d) = derived_off else {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_UNSAFE_HELPER_RET,
                                format!("helper 0x{h:x} computes untracked lea rsp at 0x{pc:x}"),
                                Some(pc),
                                Some(h),
                            ));
                        };
                        if !(-4096..=0).contains(&new_d) {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_UNSAFE_HELPER_RET,
                                format!("helper 0x{h:x} sets out-of-range rsp_delta={new_d} at 0x{pc:x}"),
                                Some(pc),
                                Some(h),
                            ));
                        }
                        st.rsp_delta = new_d;
                        st.reg_rsp_off[usize::from(REG_RSP)] = Some(new_d);
                    } else {
                        st.reg_rsp_off[usize::from(dst)] = derived_off;
                    }
                }
                DetailedOp::StoreMemReg { mem, src: _, width }
                | DetailedOp::StoreMemImm { mem, imm: _, width }
                | DetailedOp::AluMemImm { op: _, mem, imm: _, width }
                | DetailedOp::AluMemReg { op: _, mem, src: _, width }
                | DetailedOp::IncDecMem { mem, width }
                | DetailedOp::UnaryMem { mem, width } => {
                    check_helper_mem_write_not_ret_slot(mem, width, &st, pc)?;
                }
                DetailedOp::SetccMem { mem } => {
                    check_helper_mem_write_not_ret_slot(mem, 1, &st, pc)?;
                }
                DetailedOp::XchgMemReg { mem, reg, width } => {
                    check_helper_mem_write_not_ret_slot(mem, width, &st, pc)?;
                    if reg == REG_RSP {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!("helper 0x{h:x} modifies rsp via xchg at 0x{pc:x}"),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    st.reg_rsp_off[usize::from(reg)] = None;
                }
                DetailedOp::RepMovs { width: _, rep: _ }
                | DetailedOp::RepStos { width: _, rep: _ } => {
                    if st.reg_rsp_off[usize::from(REG_RDI)].is_some() {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!("helper 0x{h:x} executes rep movs/stos targeting stack at 0x{pc:x}"),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    st.reg_rsp_off[usize::from(REG_RCX)] = None;
                    st.reg_rsp_off[usize::from(REG_RSI)] = None;
                    st.reg_rsp_off[usize::from(REG_RDI)] = None;
                }
                DetailedOp::CallRel32 { target: _ } => {
                    for r in [REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RDI, 8, 9, 10, 11] {
                        st.reg_rsp_off[usize::from(r)] = None;
                    }
                }
                DetailedOp::Ret => {
                    if st.rsp_delta != 0 {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!(
                                "helper 0x{h:x} returns with unbalanced stack rsp_delta={} at 0x{pc:x}",
                                st.rsp_delta
                            ),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    continue;
                }
                DetailedOp::XchgRegReg {
                    a,
                    b,
                    width,
                    a_high8,
                    b_high8,
                } => {
                    if a == REG_RSP || b == REG_RSP {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!("helper 0x{h:x} modifies rsp via xchg at 0x{pc:x}"),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    if width == 8 && !a_high8 && !b_high8 {
                        st.reg_rsp_off.swap(usize::from(a), usize::from(b));
                    } else {
                        st.reg_rsp_off[usize::from(a)] = None;
                        st.reg_rsp_off[usize::from(b)] = None;
                    }
                }
                DetailedOp::MovRegImm {
                    dst,
                    imm: _,
                    width: _,
                    high8: _,
                }
                | DetailedOp::MovExtendRegReg {
                    dst,
                    src: _,
                    dst_width: _,
                    src_width: _,
                    extend: _,
                    src_high8: _,
                }
                | DetailedOp::LoadMem {
                    dst,
                    mem: _,
                    width: _,
                    sign_extend: _,
                }
                | DetailedOp::AluRegImm {
                    op: _,
                    dst,
                    imm: _,
                    width: _,
                    high8: _,
                }
                | DetailedOp::AluRegReg {
                    op: _,
                    dst,
                    src: _,
                    width: _,
                }
                | DetailedOp::AluRegMem {
                    op: _,
                    dst,
                    mem: _,
                    width: _,
                }
                | DetailedOp::IncDecReg {
                    dst,
                    delta: _,
                    width: _,
                }
                | DetailedOp::UnaryReg { dst }
                | DetailedOp::CmovReg { dst }
                | DetailedOp::SetccReg { dst }
                | DetailedOp::MovFromCr { cr: _, dst } => {
                    if dst == REG_RSP {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!(
                                "helper 0x{h:x} executes untracked write {:?} to rsp at 0x{pc:x}",
                                insn.op
                            ),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    st.reg_rsp_off[usize::from(dst)] = None;
                }
                DetailedOp::MulDiv | DetailedOp::Rdmsr | DetailedOp::Rdtsc => {
                    st.reg_rsp_off[usize::from(REG_RAX)] = None;
                    st.reg_rsp_off[usize::from(REG_RDX)] = None;
                }
                DetailedOp::PortIn {
                    port_imm: _,
                    width: _,
                } => {
                    st.reg_rsp_off[usize::from(REG_RAX)] = None;
                }
                DetailedOp::Lods { width: _, rep: _ } => {
                    st.reg_rsp_off[usize::from(REG_RAX)] = None;
                    st.reg_rsp_off[usize::from(REG_RSI)] = None;
                    st.reg_rsp_off[usize::from(REG_RCX)] = None;
                }
                DetailedOp::Std => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!("forbidden STD (DF=1) in helper 0x{h:x} at 0x{pc:x}"),
                        Some(pc),
                        Some(h),
                    ));
                }
                DetailedOp::Nop
                | DetailedOp::Cli
                | DetailedOp::Sti
                | DetailedOp::Cld
                | DetailedOp::Hlt
                | DetailedOp::Iretq
                | DetailedOp::JmpRel { target: _ }
                | DetailedOp::Jcc { cond: _, target: _ }
                | DetailedOp::LoopRel8 { target: _ }
                | DetailedOp::FarJmp32To64 {
                    target: _,
                    selector: _,
                }
                | DetailedOp::MovToCr { cr: _, src: _ }
                | DetailedOp::Wrmsr
                | DetailedOp::Lgdt { mem: _ }
                | DetailedOp::Lidt { mem: _ }
                | DetailedOp::Invlpg { mem: _ }
                | DetailedOp::MovSreg { src: _ }
                | DetailedOp::Fence
                | DetailedOp::PortOut {
                    port_imm: _,
                    width: _,
                }
                | DetailedOp::CmpTestRegReg {
                    is_test: _,
                    a: _,
                    b: _,
                    width: _,
                }
                | DetailedOp::CmpTestRegImm {
                    is_test: _,
                    a: _,
                    imm: _,
                    width: _,
                    high8: _,
                }
                | DetailedOp::CmpTestMem { mem: _ } => {}
            }

            if let Some(succs) = ctx.intra_succs.get(&pc) {
                for &succ in succs {
                    if !body.contains(&succ) {
                        continue;
                    }
                    if let Some(existing) = states.get_mut(&succ) {
                        if existing.rsp_delta != st.rsp_delta {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_UNSAFE_HELPER_RET,
                                format!(
                                    "helper 0x{h:x} has inconsistent stack depth ({} vs {}) at merge 0x{succ:x}",
                                    existing.rsp_delta, st.rsp_delta
                                ),
                                Some(succ),
                                Some(h),
                            ));
                        }
                        let mut changed = false;
                        for r in 0..16 {
                            if existing.reg_rsp_off[r].is_some()
                                && existing.reg_rsp_off[r] != st.reg_rsp_off[r]
                            {
                                existing.reg_rsp_off[r] = None;
                                changed = true;
                            }
                        }
                        if changed {
                            queue.push_back(succ);
                        }
                    } else {
                        states.insert(succ, st.clone());
                        queue.push_back(succ);
                    }
                }
            }
        }
    }

    Ok(helper_bodies)
}

struct BootMmioAuditInput<'a> {
    insns: &'a BTreeMap<u64, DetailedInsn>,
    internal_call_targets: &'a BTreeMap<u64, u64>,
    helper_bodies: &'a BTreeMap<u64, BTreeSet<u64>>,
    boot_top_nodes: &'a BTreeSet<u64>,
    runtime_reachable_all: &'a BTreeSet<u64>,
    idt_called_helpers: &'a BTreeSet<u64>,
    mmio_pt_cursor_state_off: Option<u64>,
    spec: &'a ComposedNvmeBridgeSpec,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum PtLevel {
    Pml4,
    Pdpt,
    Pd,
}

impl PtLevel {
    const fn child(self) -> Option<Self> {
        match self {
            Self::Pml4 => Some(Self::Pdpt),
            Self::Pdpt => Some(Self::Pd),
            Self::Pd => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MmioSym {
    Unknown,
    Const(u64),
    LowByteConst(u8),
    TableIndex,
    Cr3Reload,
    Bar0Arg,
    Bar0Frame2M { flags: u64 },
    TablePtr(PtLevel),
    TablePte(PtLevel),
    TablePtePresent(PtLevel),
    PoolCursorUnchecked,
    PoolCursorBounded {
        flags: u64,
        installed_for_level: Option<PtLevel>,
    },
    Bits { must_set: u64 },
}

impl MmioSym {
    fn must_set_bits(self) -> u64 {
        match self {
            Self::Const(v) => v,
            Self::LowByteConst(b) => u64::from(b),
            Self::Bar0Frame2M { flags } => flags,
            Self::PoolCursorBounded {
                flags,
                installed_for_level: _,
            } => flags,
            Self::Bits { must_set } => must_set,
            Self::Unknown
            | Self::TableIndex
            | Self::Cr3Reload
            | Self::Bar0Arg
            | Self::TablePtr(_)
            | Self::TablePte(_)
            | Self::TablePtePresent(_)
            | Self::PoolCursorUnchecked => 0,
        }
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::TableIndex, Self::Const(v)) | (Self::Const(v), Self::TableIndex) if v < 512 => {
                Self::TableIndex
            }
            (Self::Const(a), Self::Const(b)) if a < 512 && b < 512 => Self::TableIndex,
            (Self::Bar0Frame2M { flags: a }, Self::Bar0Frame2M { flags: b }) => {
                Self::Bar0Frame2M { flags: a & b }
            }
            (
                Self::TablePtePresent(lvl),
                Self::PoolCursorBounded {
                    flags: _,
                    installed_for_level: Some(child),
                },
            )
            | (
                Self::PoolCursorBounded {
                    flags: _,
                    installed_for_level: Some(child),
                },
                Self::TablePtePresent(lvl),
            ) if lvl.child() == Some(child) => Self::TablePtePresent(lvl),
            (
                Self::PoolCursorBounded {
                    flags: a,
                    installed_for_level: la,
                },
                Self::PoolCursorBounded {
                    flags: b,
                    installed_for_level: lb,
                },
            ) if la == lb => Self::PoolCursorBounded {
                flags: a & b,
                installed_for_level: la,
            },
            (Self::TablePte(a), Self::TablePtePresent(b))
            | (Self::TablePtePresent(a), Self::TablePte(b))
                if a == b =>
            {
                Self::TablePte(a)
            }
            _ => {
                let common = self.must_set_bits() & other.must_set_bits();
                if common != 0 {
                    Self::Bits { must_set: common }
                } else {
                    Self::Unknown
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MmioFlags {
    None,
    CmpPoolEnd { reg: u8 },
    CmpConst { eq: bool, lt_u: bool },
    TestTablePtePresent { reg: u8, lvl: PtLevel },
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BootMmioState {
    regs: [MmioSym; 16],
    flags: MmioFlags,
    cursor_bump_available: bool,
}

impl BootMmioState {
    fn entry(bridge_state_start: u64) -> Self {
        let mut regs = [MmioSym::Unknown; 16];
        regs[usize::from(REG_RBP)] = MmioSym::Const(bridge_state_start);
        regs[usize::from(REG_RDI)] = MmioSym::Bar0Arg;
        Self {
            regs,
            flags: MmioFlags::None,
            cursor_bump_available: false,
        }
    }

    fn table_level_key(&self) -> (Option<PtLevel>, Option<PtLevel>) {
        let mut min_lvl: Option<PtLevel> = None;
        let mut max_lvl: Option<PtLevel> = None;
        for sym in self.regs {
            if let MmioSym::TablePtr(lvl) = sym {
                min_lvl = Some(match min_lvl {
                    Some(cur) if cur <= lvl => cur,
                    _ => lvl,
                });
                max_lvl = Some(match max_lvl {
                    Some(cur) if cur >= lvl => cur,
                    _ => lvl,
                });
            }
        }
        (min_lvl, max_lvl)
    }

    fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for r in 0..16 {
            let merged = self.regs[r].join(other.regs[r]);
            if merged != self.regs[r] {
                self.regs[r] = merged;
                changed = true;
            }
        }
        if self.flags != MmioFlags::None && self.flags != other.flags {
            self.flags = MmioFlags::None;
            changed = true;
        }
        let merged_bump = self.cursor_bump_available && other.cursor_bump_available;
        if merged_bump != self.cursor_bump_available {
            self.cursor_bump_available = merged_bump;
            changed = true;
        }
        changed
    }
}

fn apply_mmio_alu_imm(
    cur: MmioSym,
    op: AluOp,
    imm: i64,
    width: u8,
    high8: bool,
) -> MmioSym {
    let imm_u64 = imm as u64;
    let width_bits = match width {
        1 => {
            if high8 {
                (imm_u64 & 0xFF) << 8
            } else {
                imm_u64 & 0xFF
            }
        }
        2 => imm_u64 & 0xFFFF,
        4 => imm_u64 & 0xFFFF_FFFF,
        _ => imm_u64,
    };
    let upper_keep_mask: u64 = if width == 4 { 0xFFFF_FFFF } else { u64::MAX };

    // Any ALU operation on an unchecked pool cursor invalidates it immediately.
    if matches!(cur, MmioSym::PoolCursorUnchecked) {
        return MmioSym::Unknown;
    }

    match op {
        AluOp::Or => match cur {
            MmioSym::Const(c) => MmioSym::Const((c | width_bits) & upper_keep_mask),
            MmioSym::LowByteConst(b) if width == 1 && !high8 => {
                MmioSym::LowByteConst(b | ((imm_u64 & 0xFF) as u8))
            }
            MmioSym::PoolCursorBounded {
                flags,
                installed_for_level,
            } => {
                // ONLY non-32-bit OR setting strictly low-12 non-PS flag bits preserves PoolCursorBounded.
                if width != 4 && (width_bits & !0xFFF) == 0 && (width_bits & PTE_PS_BIT) == 0 {
                    MmioSym::PoolCursorBounded {
                        flags: flags | width_bits,
                        installed_for_level,
                    }
                } else {
                    MmioSym::Unknown
                }
            }
            MmioSym::Bar0Frame2M { flags } => {
                // ONLY non-32-bit OR setting strictly low-12 leaf flag bits or bit 63 (NX) preserves Bar0Frame2M.
                if width != 4 && (width_bits & !0x8000_0000_0000_0FFF) == 0 {
                    MmioSym::Bar0Frame2M {
                        flags: flags | width_bits,
                    }
                } else {
                    MmioSym::Unknown
                }
            }
            MmioSym::Bits { must_set } => MmioSym::Bits {
                must_set: (must_set | width_bits) & upper_keep_mask,
            },
            MmioSym::LowByteConst(b) => MmioSym::Bits {
                must_set: (u64::from(b) | width_bits) & upper_keep_mask,
            },
            MmioSym::Unknown
            | MmioSym::TableIndex
            | MmioSym::Cr3Reload
            | MmioSym::Bar0Arg
            | MmioSym::TablePtr(_)
            | MmioSym::TablePte(_)
            | MmioSym::TablePtePresent(_)
            | MmioSym::PoolCursorUnchecked => MmioSym::Bits {
                must_set: width_bits & upper_keep_mask,
            },
        },
        AluOp::Bts => {
            let bit_in_range = (width == 8 && (0..64).contains(&imm))
                || (width == 4 && (0..32).contains(&imm))
                || (width == 2 && (0..16).contains(&imm));
            let bit_mask = if bit_in_range {
                1u64 << (imm as u32)
            } else {
                0
            };
            match cur {
                MmioSym::Const(c) => MmioSym::Const((c | bit_mask) & upper_keep_mask),
                MmioSym::Bar0Frame2M { flags } => {
                    // ONLY non-32-bit BTS on low-12 flag bits or bit 63 (NX) preserves Bar0Frame2M.
                    if width != 4 && bit_in_range && ((0..12).contains(&imm) || imm == 63) {
                        MmioSym::Bar0Frame2M {
                            flags: flags | bit_mask,
                        }
                    } else {
                        MmioSym::Unknown
                    }
                }
                MmioSym::PoolCursorBounded {
                    flags,
                    installed_for_level,
                } => {
                    // ONLY non-32-bit BTS on bit 0..12 excluding bit 7 (PTE_PS_BIT) preserves PoolCursorBounded.
                    if width != 4 && bit_in_range && (0..12).contains(&imm) && imm != 7 {
                        MmioSym::PoolCursorBounded {
                            flags: flags | bit_mask,
                            installed_for_level,
                        }
                    } else {
                        MmioSym::Unknown
                    }
                }
                MmioSym::Bits { must_set } => MmioSym::Bits {
                    must_set: (must_set | bit_mask) & upper_keep_mask,
                },
                MmioSym::LowByteConst(b) => MmioSym::Bits {
                    must_set: (u64::from(b) | bit_mask) & upper_keep_mask,
                },
                MmioSym::Unknown
                | MmioSym::TableIndex
                | MmioSym::Cr3Reload
                | MmioSym::Bar0Arg
                | MmioSym::TablePtr(_)
                | MmioSym::TablePte(_)
                | MmioSym::TablePtePresent(_)
                | MmioSym::PoolCursorUnchecked => MmioSym::Bits {
                    must_set: bit_mask & upper_keep_mask,
                },
            }
        }
        AluOp::Btr => {
            if matches!(
                cur,
                MmioSym::PoolCursorBounded {
                    flags: _,
                    installed_for_level: _
                } | MmioSym::Bar0Frame2M { flags: _ }
            ) {
                return MmioSym::Unknown;
            }
            let bit_in_range = (width == 8 && (0..64).contains(&imm))
                || (width == 4 && (0..32).contains(&imm))
                || (width == 2 && (0..16).contains(&imm));
            let clear_mask = if bit_in_range {
                !(1u64 << (imm as u32))
            } else {
                0
            };
            match cur {
                MmioSym::Const(c) => MmioSym::Const((c & clear_mask) & upper_keep_mask),
                MmioSym::Bits { must_set } => MmioSym::Bits {
                    must_set: (must_set & clear_mask) & upper_keep_mask,
                },
                _ => MmioSym::Unknown,
            }
        }
        AluOp::And => {
            // Exact 64-bit 2 MiB frame alignment (`and r, ~0x1fffff`) converts Bar0Arg into Bar0Frame2M.
            if matches!(cur, MmioSym::Bar0Arg)
                && width == 8
                && (imm_u64 & 0x1F_FFFF) == 0
                && (imm_u64 & 0x000F_FFFF_FFE0_0000) == 0x000F_FFFF_FFE0_0000
            {
                return MmioSym::Bar0Frame2M { flags: 0 };
            }
            if matches!(cur, MmioSym::Bar0Frame2M { flags: _ }) {
                if (width == 4 && (imm_u64 & 0xFFFF_FFFF) <= 0x1FF)
                    || (width == 8 && imm_u64 <= 0x1FF)
                {
                    return MmioSym::TableIndex;
                }
                return MmioSym::Unknown;
            }
            // Exact low-12 PTE flag clear converts a present parent PTE or already-installed
            // PoolCursorBounded into its child TablePtr(child_lvl).
            let is_exact_low12_clear = (width == 2 && (imm_u64 & 0xFFFF) == 0xF000)
                || (width == 8
                    && (imm_u64 & PTE_ADDR_MASK) == PTE_ADDR_MASK
                    && (imm_u64 & 0xFFF) == 0);
            if is_exact_low12_clear {
                match cur {
                    MmioSym::TablePtePresent(lvl) => {
                        return match lvl.child() {
                            Some(child) => MmioSym::TablePtr(child),
                            None => MmioSym::Unknown,
                        };
                    }
                    MmioSym::PoolCursorBounded {
                        flags: _,
                        installed_for_level: Some(child),
                    } => {
                        return MmioSym::TablePtr(child);
                    }
                    MmioSym::PoolCursorBounded {
                        flags: _,
                        installed_for_level: None,
                    } => {
                        return MmioSym::Unknown;
                    }
                    _ => {}
                }
            }
            if matches!(
                cur,
                MmioSym::PoolCursorBounded {
                    flags: _,
                    installed_for_level: _
                }
            ) {
                return MmioSym::Unknown;
            }
            // 32-bit (zero-extending) or 64-bit mask bounded <= 0x1FF proves 0..512 TableIndex.
            if (width == 4 && (imm_u64 & 0xFFFF_FFFF) <= 0x1FF)
                || (width == 8 && imm_u64 <= 0x1FF)
            {
                return match cur {
                    MmioSym::Const(c) => MmioSym::Const(c & width_bits),
                    _ => MmioSym::TableIndex,
                };
            }
            let keep = match width {
                1 => {
                    if high8 {
                        (!0xFF00u64) | width_bits
                    } else {
                        (!0xFFu64) | width_bits
                    }
                }
                2 => (!0xFFFFu64) | width_bits,
                4 => width_bits,
                _ => width_bits,
            };
            match cur {
                MmioSym::Const(c) => MmioSym::Const(c & keep),
                MmioSym::Bits { must_set } => MmioSym::Bits {
                    must_set: must_set & keep,
                },
                _ => MmioSym::Bits { must_set: 0 },
            }
        }
        AluOp::Sub => match cur {
            MmioSym::LowByteConst(b) if width == 1 && !high8 => {
                MmioSym::LowByteConst(b.wrapping_sub((imm_u64 & 0xFF) as u8))
            }
            MmioSym::Const(c) if width == 8 => MmioSym::Const(c.wrapping_sub(imm_u64)),
            MmioSym::Const(c) if width == 4 => {
                MmioSym::Const(c.wrapping_sub(width_bits) & 0xFFFF_FFFF)
            }
            _ => MmioSym::Unknown,
        },
        AluOp::Add => match cur {
            MmioSym::LowByteConst(b) if width == 1 && !high8 => {
                MmioSym::LowByteConst(b.wrapping_add((imm_u64 & 0xFF) as u8))
            }
            MmioSym::Const(c) if width == 8 => MmioSym::Const(c.wrapping_add(imm_u64)),
            MmioSym::Const(c) if width == 4 => {
                MmioSym::Const(c.wrapping_add(width_bits) & 0xFFFF_FFFF)
            }
            _ => MmioSym::Unknown,
        },
        AluOp::Adc
        | AluOp::Sbb
        | AluOp::Xor
        | AluOp::Shl
        | AluOp::Shr
        | AluOp::Sar
        | AluOp::Rol
        | AluOp::Ror
        | AluOp::Imul
        | AluOp::Btc
        | AluOp::Bt
        | AluOp::Other => MmioSym::Unknown,
    }
}

fn audit_boot_mmio_mapper(inp: &BootMmioAuditInput<'_>) -> Result<bool, BridgeAuditError> {
    const REQUIRED_LEAF_PTE_BITS: u64 =
        PTE_PRESENT_BIT | PTE_WRITABLE_BIT | PTE_PS_BIT | PTE_NX_BIT;
    const REQUIRED_INTERMEDIATE_PTE_BITS: u64 = PTE_PRESENT_BIT | PTE_WRITABLE_BIT;

    let mut mmio_helpers: Vec<u64> = Vec::new();
    for (&h, body) in inp.helper_bodies {
        let touches_tlb = body.iter().any(|pc| {
            matches!(
                inp.insns[pc].op,
                DetailedOp::MovToCr { cr: 3, src: _ } | DetailedOp::Invlpg { mem: _ }
            )
        });
        if touches_tlb {
            mmio_helpers.push(h);
        }
    }

    if mmio_helpers.is_empty() {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "missing audited one-shot boot BAR0 MMIO mapper helper (no boot CR3/invlpg mapper found)",
        ));
    }

    let pool_end = inp.spec.mmio_pt_pool_range.checked_end().ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "mmio_pt_pool_range end overflow")
    })?;
    let Some(cursor_off) = inp.mmio_pt_cursor_state_off else {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "boot prologue did not initialize unique MMIO PT pool bump cursor in bridge_state_range",
        ));
    };
    let cursor_addr = inp
        .spec
        .bridge_state_range
        .start
        .checked_add(cursor_off)
        .ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "MMIO PT cursor address overflow")
        })?;

    type MmioWorkKey = (u64, (Option<PtLevel>, Option<PtLevel>));

    for &h in &mmio_helpers {
        // Must be strictly unreachable from runtime loop AND IDT handlers!
        if inp.runtime_reachable_all.contains(&h) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME,
                format!(
                    "boot-only MMIO mapper helper 0x{h:x} is reachable from runtime_loop_entry_vaddr 0x{:x}",
                    inp.spec.runtime_loop_entry_vaddr
                ),
                Some(h),
                Some(inp.spec.runtime_loop_entry_vaddr),
            ));
        }
        if inp.idt_called_helpers.contains(&h) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!("boot-only MMIO mapper helper 0x{h:x} is called by an IDT handler"),
                Some(h),
                None,
            ));
        }

        // Collect all boot call sites targeting this MMIO mapper.
        let mut boot_call_sites: Vec<u64> = Vec::new();
        for &pc in inp.boot_top_nodes {
            if inp.internal_call_targets.get(&pc) == Some(&h) {
                boot_call_sites.push(pc);
            }
        }
        if boot_call_sites.is_empty() {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!("boot MMIO mapper helper 0x{h:x} is never invoked by boot setup"),
                Some(h),
                None,
            ));
        }

        let body = &inp.helper_bodies[&h];

        // Real level-sensitive forward CFG symbolic dataflow over the entire MMIO mapper proving:
        // (a) page-table walk starts at `spec.pml4_vaddr` (`Pml4`) and strictly descends `Pml4 -> Pdpt -> Pd`,
        // (b) every PTE load/store uses exact `[table_ptr + masked_index*8]` addressing (`disp == 0`,
        //     `scale == 8`, index proven `< 512`),
        // (c) `Pml4` and `Pdpt` accept ONLY freshly bumped `< pool_end` `PoolCursorBounded` entries
        //     with unmodified physical address bits, `P|RW`, and `!PS`,
        // (d) `Pd` accepts ONLY a 2 MiB leaf PTE with `P|RW|PS|NX` (never a `PoolCursor`),
        // (e) every `mov cr3, src` writes ONLY a freshly `mov dst, cr3` reloaded register,
        // (f) zero forbidden privileged ops (`lgdt`, `lidt`, `wrmsr`, non-CR3 writes) or unchecked stores!
        let mut states: BTreeMap<MmioWorkKey, BootMmioState> = BTreeMap::new();
        let mut queue: VecDeque<MmioWorkKey> = VecDeque::new();
        let entry_st = BootMmioState::entry(inp.spec.bridge_state_range.start);
        let entry_key: MmioWorkKey = (h, entry_st.table_level_key());
        states.insert(entry_key, entry_st);
        queue.push_back(entry_key);

        let mut verified_pml4_root = false;
        let mut verified_pml4_alloc = false;
        let mut verified_pdpt_alloc = false;
        let mut verified_2m_nx_leaf_store = false;
        let mut verified_cr3_reload = false;

        let push_mmio = |states: &mut BTreeMap<MmioWorkKey, BootMmioState>,
                         queue: &mut VecDeque<MmioWorkKey>,
                         succ: u64,
                         next_st: BootMmioState| {
            if !body.contains(&succ) {
                return;
            }
            let key: MmioWorkKey = (succ, next_st.table_level_key());
            if let Some(existing) = states.get_mut(&key) {
                if existing.join_from(&next_st) {
                    queue.push_back(key);
                }
            } else {
                states.insert(key, next_st);
                queue.push_back(key);
            }
        };

        let is_cursor_mem = |mem: MemAddr, st: &BootMmioState| -> bool {
            if mem.rip_relative || mem.index.is_some() {
                return false;
            }
            match mem.base {
                Some(b) => match st.regs[usize::from(b)] {
                    MmioSym::Const(base_v) => {
                        base_v.wrapping_add(mem.disp as u64) == cursor_addr
                    }
                    _ => false,
                },
                None => (mem.disp as u64) == cursor_addr,
            }
        };

        let classify_table_mem = |mem: MemAddr, st: &BootMmioState| -> Option<PtLevel> {
            if mem.rip_relative || mem.disp != 0 || mem.scale != 8 {
                return None;
            }
            let base_reg = mem.base?;
            let idx_reg = mem.index?;
            let MmioSym::TablePtr(lvl) = st.regs[usize::from(base_reg)] else {
                return None;
            };
            let idx_ok = match st.regs[usize::from(idx_reg)] {
                MmioSym::TableIndex => true,
                MmioSym::Const(v) => v < 512,
                _ => false,
            };
            if idx_ok { Some(lvl) } else { None }
        };

        let mut mmio_steps = 0usize;
        while let Some(key) = queue.pop_front() {
            mmio_steps += 1;
            if mmio_steps > 20_000 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                    format!("boot MMIO mapper 0x{h:x} dataflow exceeded iteration limit"),
                    Some(key.0),
                    Some(h),
                ));
            }

            let pc = key.0;
            let mut st = states[&key].clone();
            let insn = inp.insns[&pc];
            let next = insn.next_vaddr();

            match insn.op {
                DetailedOp::MovFromCr { cr: 3, dst } => {
                    st.regs[usize::from(dst)] = MmioSym::Cr3Reload;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::MovToCr { cr: 3, src } => {
                    if st.regs[usize::from(src)] != MmioSym::Cr3Reload {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                            format!(
                                "boot MMIO mapper 0x{h:x} writes CR3 at 0x{pc:x} from non-CR3-reloaded register"
                            ),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    verified_cr3_reload = true;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::MovToCr { cr, src: _ } => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!("boot MMIO mapper 0x{h:x} writes unexpected CR{cr} at 0x{pc:x}"),
                        Some(pc),
                        Some(h),
                    ));
                }
                DetailedOp::Lgdt { mem: _ } | DetailedOp::Lidt { mem: _ } | DetailedOp::Wrmsr => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "boot MMIO mapper 0x{h:x} executes forbidden privileged op {:?} at 0x{pc:x}",
                            insn.op
                        ),
                        Some(pc),
                        Some(h),
                    ));
                }
                DetailedOp::Invlpg { mem: _ } => {
                    verified_cr3_reload = true;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::MovRegImm {
                    dst,
                    imm,
                    width,
                    high8,
                } => {
                    let val = if width == 8 {
                        imm
                    } else if width == 4 {
                        imm & 0xFFFF_FFFF
                    } else {
                        imm
                    };
                    st.regs[usize::from(dst)] = if width == 1 && !high8 {
                        MmioSym::LowByteConst((imm & 0xFF) as u8)
                    } else if width >= 4 {
                        if val == inp.spec.pml4_vaddr {
                            verified_pml4_root = true;
                            MmioSym::TablePtr(PtLevel::Pml4)
                        } else {
                            MmioSym::Const(val)
                        }
                    } else {
                        MmioSym::Unknown
                    };
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::MovRegReg { dst, src, width } => {
                    st.regs[usize::from(dst)] = if width == 8 {
                        st.regs[usize::from(src)]
                    } else if width == 4 {
                        match st.regs[usize::from(src)] {
                            MmioSym::Const(c) => MmioSym::Const(c & 0xFFFF_FFFF),
                            MmioSym::TableIndex => MmioSym::TableIndex,
                            _ => MmioSym::Unknown,
                        }
                    } else {
                        MmioSym::Unknown
                    };
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::MovExtendRegReg {
                    dst,
                    src: _,
                    dst_width: _,
                    src_width: _,
                    extend: _,
                    src_high8: _,
                } => {
                    st.regs[usize::from(dst)] = MmioSym::Unknown;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::LoadMem {
                    dst,
                    mem,
                    width,
                    sign_extend,
                } => {
                    st.regs[usize::from(dst)] =
                        if width >= 4 && !sign_extend && is_cursor_mem(mem, &st) {
                            MmioSym::PoolCursorUnchecked
                        } else if width == 8 && !sign_extend {
                            if let Some(lvl) = classify_table_mem(mem, &st) {
                                MmioSym::TablePte(lvl)
                            } else {
                                MmioSym::Unknown
                            }
                        } else {
                            MmioSym::Unknown
                        };
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::CmpTestRegImm {
                    is_test: false,
                    a,
                    imm,
                    width,
                    high8,
                } => {
                    let va = st.regs[usize::from(a)];
                    if !high8
                        && width >= 4
                        && (imm as u64) == pool_end
                        && matches!(va, MmioSym::PoolCursorUnchecked)
                    {
                        st.flags = MmioFlags::CmpPoolEnd { reg: a };
                    } else if !high8 && width == 1 {
                        let rhs = (imm as u64 & 0xFF) as u8;
                        st.flags = match va {
                            MmioSym::LowByteConst(lhs) => MmioFlags::CmpConst {
                                eq: lhs == rhs,
                                lt_u: lhs < rhs,
                            },
                            MmioSym::Const(c) => {
                                let lhs = (c & 0xFF) as u8;
                                MmioFlags::CmpConst {
                                    eq: lhs == rhs,
                                    lt_u: lhs < rhs,
                                }
                            }
                            _ => MmioFlags::None,
                        };
                    } else if !high8 && (width == 4 || width == 8) {
                        st.flags = match va {
                            MmioSym::Const(c) => {
                                let lhs = if width == 4 { c & 0xFFFF_FFFF } else { c };
                                let rhs = if width == 4 {
                                    (imm as u64) & 0xFFFF_FFFF
                                } else {
                                    imm as u64
                                };
                                MmioFlags::CmpConst {
                                    eq: lhs == rhs,
                                    lt_u: lhs < rhs,
                                }
                            }
                            _ => MmioFlags::None,
                        };
                    } else {
                        st.flags = MmioFlags::None;
                    }
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::CmpTestRegImm {
                    is_test: true,
                    a,
                    imm,
                    width,
                    high8,
                } => {
                    let mask = match width {
                        1 => (imm as u64) & 0xFF,
                        2 => (imm as u64) & 0xFFFF,
                        4 => (imm as u64) & 0xFFFF_FFFF,
                        _ => imm as u64,
                    };
                    if !high8 && mask == PTE_PRESENT_BIT {
                        if let MmioSym::TablePte(lvl) = st.regs[usize::from(a)] {
                            st.flags = MmioFlags::TestTablePtePresent { reg: a, lvl };
                        } else {
                            st.flags = MmioFlags::None;
                        }
                    } else {
                        st.flags = MmioFlags::None;
                    }
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::CmpTestRegReg {
                    is_test: false,
                    a,
                    b,
                    width,
                } => {
                    if width >= 4
                        && st.regs[usize::from(b)] == MmioSym::Const(pool_end)
                        && matches!(st.regs[usize::from(a)], MmioSym::PoolCursorUnchecked)
                    {
                        st.flags = MmioFlags::CmpPoolEnd { reg: a };
                    } else {
                        st.flags = MmioFlags::None;
                    }
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::CmpTestRegReg {
                    is_test: true,
                    a: _,
                    b: _,
                    width: _,
                }
                | DetailedOp::CmpTestMem { mem: _ } => {
                    st.flags = MmioFlags::None;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::Jcc { cond, target } => {
                    let mut taken_st = st.clone();
                    let mut fall_st = st;
                    let mut push_taken = true;
                    let mut push_fall = true;
                    match taken_st.flags {
                        MmioFlags::CmpPoolEnd { reg } => match cond {
                            // `jae oom`: taken is `>= pool_end`, fallthrough is strictly `< pool_end`.
                            JccCond::Ae => {
                                if matches!(
                                    fall_st.regs[usize::from(reg)],
                                    MmioSym::PoolCursorUnchecked
                                ) {
                                    fall_st.regs[usize::from(reg)] = MmioSym::PoolCursorBounded {
                                        flags: 0,
                                        installed_for_level: None,
                                    };
                                    fall_st.cursor_bump_available = true;
                                }
                            }
                            // `jb ok`: taken is strictly `< pool_end`, fallthrough is `>= pool_end`.
                            JccCond::B => {
                                if matches!(
                                    taken_st.regs[usize::from(reg)],
                                    MmioSym::PoolCursorUnchecked
                                ) {
                                    taken_st.regs[usize::from(reg)] = MmioSym::PoolCursorBounded {
                                        flags: 0,
                                        installed_for_level: None,
                                    };
                                    taken_st.cursor_bump_available = true;
                                }
                            }
                            _ => {}
                        },
                        MmioFlags::TestTablePtePresent { reg, lvl } => match cond {
                            JccCond::Ne
                                if taken_st.regs[usize::from(reg)] == MmioSym::TablePte(lvl) =>
                            {
                                taken_st.regs[usize::from(reg)] = MmioSym::TablePtePresent(lvl);
                            }
                            JccCond::E
                                if fall_st.regs[usize::from(reg)] == MmioSym::TablePte(lvl) =>
                            {
                                fall_st.regs[usize::from(reg)] = MmioSym::TablePtePresent(lvl);
                            }
                            _ => {}
                        },
                        MmioFlags::CmpConst { eq, lt_u } => {
                            let definite_taken = match cond {
                                JccCond::E => Some(eq),
                                JccCond::Ne => Some(!eq),
                                JccCond::B => Some(lt_u),
                                JccCond::Ae => Some(!lt_u),
                                JccCond::Be => Some(lt_u || eq),
                                JccCond::A => Some(!lt_u && !eq),
                                _ => None,
                            };
                            if let Some(is_taken) = definite_taken {
                                push_taken = is_taken;
                                push_fall = !is_taken;
                            }
                        }
                        MmioFlags::None => {}
                    }
                    if push_taken {
                        push_mmio(&mut states, &mut queue, target, taken_st);
                    }
                    if push_fall {
                        push_mmio(&mut states, &mut queue, next, fall_st);
                    }
                }
                DetailedOp::JmpRel { target } => {
                    push_mmio(&mut states, &mut queue, target, st);
                }
                DetailedOp::LoopRel8 { target } => {
                    st.regs[usize::from(REG_RCX)] = MmioSym::Unknown;
                    push_mmio(&mut states, &mut queue, target, st.clone());
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::AluRegImm {
                    op,
                    dst,
                    imm,
                    width,
                    high8,
                } => {
                    st.regs[usize::from(dst)] =
                        apply_mmio_alu_imm(st.regs[usize::from(dst)], op, imm, width, high8);
                    st.flags = MmioFlags::None;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::AluRegReg {
                    op,
                    dst,
                    src,
                    width,
                } => {
                    st.regs[usize::from(dst)] =
                        match (op, st.regs[usize::from(dst)], st.regs[usize::from(src)]) {
                            (AluOp::Xor, _, _) if dst == src && width >= 4 => MmioSym::Const(0),
                            (AluOp::Or, a, MmioSym::Const(c)) if width != 1 => {
                                apply_mmio_alu_imm(a, AluOp::Or, c as i64, width, false)
                            }
                            (AluOp::Or, MmioSym::Const(c), b) if width == 8 => {
                                apply_mmio_alu_imm(b, AluOp::Or, c as i64, width, false)
                            }
                            _ => MmioSym::Unknown,
                        };
                    st.flags = MmioFlags::None;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::AluMemImm {
                    op,
                    mem,
                    imm,
                    width,
                } => {
                    // Only allow a SINGLE bounded `+ PAGE_SIZE` bump on the pool cursor AFTER `< pool_end` proof!
                    if is_cursor_mem(mem, &st) {
                        let has_bounded_cursor = st.regs.iter().any(|r| {
                            matches!(
                                r,
                                MmioSym::PoolCursorBounded {
                                    flags: _,
                                    installed_for_level: None
                                }
                            )
                        });
                        if op != AluOp::Add
                            || imm != PAGE_SIZE as i64
                            || width < 4
                            || !has_bounded_cursor
                            || !st.cursor_bump_available
                        {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                                format!(
                                    "boot MMIO mapper 0x{h:x} mutates pool cursor at 0x{pc:x} without fresh `< pool_end` bounds check (op={op:?} imm={imm} bounded={has_bounded_cursor} bump_avail={})",
                                    st.cursor_bump_available
                                ),
                                Some(pc),
                                Some(h),
                            ));
                        }
                        st.cursor_bump_available = false;
                    } else {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                            format!(
                                "boot MMIO mapper 0x{h:x} performs unclassified memory ALU at 0x{pc:x}"
                            ),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    st.flags = MmioFlags::None;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::StoreMemReg { mem, src, width } => {
                    if let Some(lvl) = classify_table_mem(mem, &st) {
                        if width != 8 {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                                format!(
                                    "boot MMIO mapper 0x{h:x} writes non-64-bit PTE (width={width}) at 0x{pc:x}"
                                ),
                                Some(pc),
                                Some(h),
                            ));
                        }
                        let src_val = st.regs[usize::from(src)];
                        match lvl {
                            PtLevel::Pml4 | PtLevel::Pdpt => match src_val {
                                MmioSym::PoolCursorBounded {
                                    flags,
                                    installed_for_level: None,
                                } if (flags & REQUIRED_INTERMEDIATE_PTE_BITS)
                                    == REQUIRED_INTERMEDIATE_PTE_BITS
                                    && (flags & PTE_PS_BIT) == 0
                                    && !st.cursor_bump_available =>
                                {
                                    let child_lvl =
                                        lvl.child().expect("Pml4/Pdpt always has child level");
                                    match lvl {
                                        PtLevel::Pml4 => verified_pml4_alloc = true,
                                        PtLevel::Pdpt => verified_pdpt_alloc = true,
                                        PtLevel::Pd => unreachable!(),
                                    }
                                    for r in &mut st.regs {
                                        if let MmioSym::PoolCursorBounded {
                                            flags: rf,
                                            installed_for_level: None,
                                        } = *r
                                        {
                                            *r = MmioSym::PoolCursorBounded {
                                                flags: rf,
                                                installed_for_level: Some(child_lvl),
                                            };
                                        }
                                    }
                                }
                                other => {
                                    return Err(BridgeAuditError::with_addrs(
                                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                                        format!(
                                            "boot MMIO mapper 0x{h:x} stores invalid intermediate PTE {other:?} into {lvl:?} at 0x{pc:x} (must be fresh bumped `< pool_end` PoolCursorBounded with P|RW and !PS)"
                                        ),
                                        Some(pc),
                                        Some(h),
                                    ));
                                }
                            },
                            PtLevel::Pd => match src_val {
                                MmioSym::Bar0Frame2M { flags }
                                    if (flags & REQUIRED_LEAF_PTE_BITS)
                                        == REQUIRED_LEAF_PTE_BITS =>
                                {
                                    verified_2m_nx_leaf_store = true;
                                }
                                other => {
                                    return Err(BridgeAuditError::with_addrs(
                                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                                        format!(
                                            "boot MMIO mapper 0x{h:x} stores invalid/unbound leaf PTE {other:?} into Pd at 0x{pc:x} (must be Bar0Frame2M derived from rdi & ~0x1fffff with P|RW|PS|NX)"
                                        ),
                                        Some(pc),
                                        Some(h),
                                    ));
                                }
                            },
                        }
                    } else if mem.base == Some(REG_RSP) && !mem.rip_relative && mem.index.is_none()
                    {
                        // Safe stack spill inside audited balanced helper frame.
                    } else {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                            format!(
                                "boot MMIO mapper 0x{h:x} stores to non-table or improperly-addressed memory {mem:?} at 0x{pc:x}"
                            ),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::StoreMemImm {
                    mem,
                    imm: _,
                    width: _,
                } => {
                    if mem.base != Some(REG_RSP) || mem.rip_relative || mem.index.is_some() {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                            format!(
                                "boot MMIO mapper 0x{h:x} performs immediate store to non-stack memory at 0x{pc:x}"
                            ),
                            Some(pc),
                            Some(h),
                        ));
                    }
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::AluMemReg {
                    op: _,
                    mem: _,
                    src: _,
                    width: _,
                }
                | DetailedOp::IncDecMem { mem: _, width: _ }
                | DetailedOp::UnaryMem { mem: _, width: _ }
                | DetailedOp::SetccMem { mem: _ }
                | DetailedOp::XchgMemReg {
                    mem: _,
                    reg: _,
                    width: _,
                }
                | DetailedOp::RepMovs { width: _, rep: _ }
                | DetailedOp::RepStos { width: _, rep: _ } => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!(
                            "boot MMIO mapper 0x{h:x} performs unsupported memory write {:?} at 0x{pc:x}",
                            insn.op
                        ),
                        Some(pc),
                        Some(h),
                    ));
                }
                DetailedOp::Lea {
                    dst,
                    mem: _,
                    width: _,
                }
                | DetailedOp::PopReg { dst }
                | DetailedOp::AluRegMem {
                    op: _,
                    dst,
                    mem: _,
                    width: _,
                }
                | DetailedOp::IncDecReg {
                    dst,
                    delta: _,
                    width: _,
                }
                | DetailedOp::UnaryReg { dst }
                | DetailedOp::CmovReg { dst }
                | DetailedOp::SetccReg { dst }
                | DetailedOp::MovFromCr { cr: _, dst } => {
                    st.regs[usize::from(dst)] = MmioSym::Unknown;
                    st.flags = MmioFlags::None;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::XchgRegReg {
                    a,
                    b,
                    width,
                    a_high8,
                    b_high8,
                } => {
                    if width == 8 && !a_high8 && !b_high8 {
                        st.regs.swap(usize::from(a), usize::from(b));
                    } else {
                        st.regs[usize::from(a)] = MmioSym::Unknown;
                        st.regs[usize::from(b)] = MmioSym::Unknown;
                    }
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::CallRel32 { target: _ } => {
                    for r in [REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RDI, 8, 9, 10, 11] {
                        st.regs[usize::from(r)] = MmioSym::Unknown;
                    }
                    st.flags = MmioFlags::None;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::MulDiv | DetailedOp::Rdmsr | DetailedOp::Rdtsc => {
                    st.regs[usize::from(REG_RAX)] = MmioSym::Unknown;
                    st.regs[usize::from(REG_RDX)] = MmioSym::Unknown;
                    st.flags = MmioFlags::None;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::PortIn {
                    port_imm: _,
                    width: _,
                } => {
                    st.regs[usize::from(REG_RAX)] = MmioSym::Unknown;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::Lods { width: _, rep: _ } => {
                    st.regs[usize::from(REG_RAX)] = MmioSym::Unknown;
                    st.regs[usize::from(REG_RSI)] = MmioSym::Unknown;
                    st.regs[usize::from(REG_RCX)] = MmioSym::Unknown;
                    push_mmio(&mut states, &mut queue, next, st);
                }
                DetailedOp::Ret | DetailedOp::Hlt | DetailedOp::Iretq => {}
                DetailedOp::Std => {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                        format!("forbidden STD (DF=1) in boot MMIO mapper 0x{h:x} at 0x{pc:x}"),
                        Some(pc),
                        Some(h),
                    ));
                }
                DetailedOp::Nop
                | DetailedOp::Cli
                | DetailedOp::Sti
                | DetailedOp::Cld
                | DetailedOp::Fence
                | DetailedOp::PushReg { src: _ }
                | DetailedOp::PushImm { imm: _ }
                | DetailedOp::PushMem { mem: _ }
                | DetailedOp::PortOut {
                    port_imm: _,
                    width: _,
                }
                | DetailedOp::MovSreg { src: _ }
                | DetailedOp::FarJmp32To64 {
                    target: _,
                    selector: _,
                } => {
                    push_mmio(&mut states, &mut queue, next, st);
                }
            }
        }

        if !verified_pml4_root {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "boot MMIO mapper 0x{h:x} does not root page-table walk at spec.pml4_vaddr 0x{:x}",
                    inp.spec.pml4_vaddr
                ),
                Some(h),
                Some(inp.spec.pml4_vaddr),
            ));
        }
        if !verified_pml4_alloc || !verified_pdpt_alloc {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "boot MMIO mapper 0x{h:x} does not prove `< pool_end` bounds-checked intermediate PT allocations across PML4 ({verified_pml4_alloc}) and PDPT ({verified_pdpt_alloc})"
                ),
                Some(h),
                Some(pool_end),
            ));
        }
        if !verified_2m_nx_leaf_store {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "boot MMIO mapper 0x{h:x} does not store a verified 2 MiB RW+NX leaf PTE (P|RW|PS|NX) into Pd"
                ),
                Some(h),
                None,
            ));
        }
        if !verified_cr3_reload {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!("boot MMIO mapper 0x{h:x} never performs safe CR3/invlpg TLB flush"),
                Some(h),
                None,
            ));
        }
    }

    Ok(true)
}

// ---------------------------------------------------------------------------
// Phase 5: Complete Runtime Abstract Interpreter & Frozen NVMe TX Verifier
// ---------------------------------------------------------------------------

// Exhaustive 4-bucket partition of i64 for SUBMIT `os_step` return value `rax`.
const SUB_ZERO: u8 = 1 << 0;
const SUB_POS_LO32_ZERO: u8 = 1 << 1;
const SUB_POS_OTHER: u8 = 1 << 2;
const SUB_NEG: u8 = 1 << 3;
const SUB_ALL: u8 = SUB_ZERO | SUB_POS_LO32_ZERO | SUB_POS_OTHER | SUB_NEG;

// Exhaustive 6-bucket partition of i64 for POLL `os_step` return value `rax`.
const POLL_ZERO: u8 = 1 << 0;
const POLL_NEG96: u8 = 1 << 1;
const POLL_ONE: u8 = 1 << 2;
const POLL_NEG30: u8 = 1 << 3;
const POLL_OTHER_POS: u8 = 1 << 4;
const POLL_OTHER_NEG: u8 = 1 << 5;
const POLL_ALL: u8 =
    POLL_ZERO | POLL_NEG96 | POLL_ONE | POLL_NEG30 | POLL_OTHER_POS | POLL_OTHER_NEG;
const POLL_ACK_EXACT: u8 = POLL_ZERO | POLL_NEG96;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TxTag {
    Submit(u64),
    Poll(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CqeIngressState {
    None,
    Partial { obs_id: u64, mask: u8 },
    Ready { obs_id: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SymVal {
    Unknown,
    Const(u64),
    StackPtr(i64),
    SavedRetAddr,
    SubmitStatus(u64),
    PollStatus(u64),
    SubmitNewTail(u64),
    SubmitOldTailRaw(u64),
    SubmitSlotScaled { tx_id: u64, factor: u64 },
    SubmitSqeSrcPtr(u64),
    SubmitSqeDstPtr(u64),
    PollCqHead(u64),
    PollSlotScaled { obs_id: u64, factor: u64 },
    PollCqeSrcPtr { obs_id: u64, byte_off: u64 },
    PollCqeDstPtr { obs_id: u64, byte_off: u64 },
    PollCqeWord0(u64),
    PollCqeWord1(u64),
    PollNewHead(u64),
    NvmeBar0Ptr { stride_mult: i64, byte_off: i64 },
    NvmeDbStrideScaled(i64),
}

impl SymVal {
    const fn is_tx_or_cqe_token(self) -> bool {
        matches!(
            self,
            Self::SubmitStatus(_)
                | Self::PollStatus(_)
                | Self::SubmitNewTail(_)
                | Self::SubmitOldTailRaw(_)
                | Self::SubmitSlotScaled {
                    tx_id: _,
                    factor: _
                }
                | Self::SubmitSqeSrcPtr(_)
                | Self::SubmitSqeDstPtr(_)
                | Self::PollCqHead(_)
                | Self::PollSlotScaled {
                    obs_id: _,
                    factor: _
                }
                | Self::PollCqeSrcPtr {
                    obs_id: _,
                    byte_off: _
                }
                | Self::PollCqeDstPtr {
                    obs_id: _,
                    byte_off: _
                }
                | Self::PollCqeWord0(_)
                | Self::PollCqeWord1(_)
                | Self::PollNewHead(_)
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlagsKind {
    None,
    TestSubmit { tx_id: u64, width: u8 },
    CmpSubmit { tx_id: u64, imm: i64, width: u8 },
    TestPoll { tx_id: u64, width: u8 },
    CmpPoll { tx_id: u64, imm: i64, width: u8 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ActiveTx {
    None,
    Submit {
        tx_site: u64,
        tx_id: u64,
        domain: u8,
        sqe_copied: bool,
        doorbell_count: u8,
    },
    Poll {
        tx_site: u64,
        tx_id: u64,
        domain: u8,
        doorbell_count: u8,
    },
}

fn compute_tx_instance_id(call_stack: &[u64], call_pc: u64, tx_epoch: u64) -> u64 {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-pcc-bridge-tx-instance/v2\0");
    h.update(&(call_stack.len() as u64).to_le_bytes());
    for &ret_pc in call_stack {
        h.update(&ret_pc.to_le_bytes());
    }
    h.update(&call_pc.to_le_bytes());
    h.update(&tx_epoch.to_le_bytes());
    let digest = h.finalize();
    let bytes = digest.as_bytes();
    let raw = u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]);
    if raw == 0 { 1 } else { raw }
}

fn span_covers_word(start: u64, len: u64, word_off: u64) -> bool {
    let Some(end) = start.checked_add(len) else {
        return false;
    };
    let Some(word_end) = word_off.checked_add(8) else {
        return false;
    };
    start <= word_off && end >= word_end
}

fn is_allowed_runtime_port_in(port: u16, width: u8) -> bool {
    matches!(port, 0x03F8..=0x03FF) && width == 1
}

fn is_allowed_runtime_port_out(port: u16, width: u8) -> bool {
    match port {
        // COM1 16550 UART serial output (8-bit register accesses)
        0x03F8..=0x03FF => width == 1,
        // Cloud Hypervisor ACPI GED S5 sleep trigger (8-bit)
        0x03C0 => width == 1,
        // QEMU ISA debug-exit (8-bit)
        0x0501 => width == 1,
        // Cloud Hypervisor 54.0 PM S5 sleep control (8-bit / 16-bit)
        0x0600 => width == 1 || width == 2,
        // QEMU / Bochs ACPI PM1a S5 poweroff (16-bit)
        0x0604 | 0xB004 => width == 2,
        // ICH / PIIX system reset (8-bit ONLY; width=1 cannot straddle PCI 0x0CFC!)
        0x0CF9 => width == 1,
        _ => false,
    }
}

fn compute_dfs_back_edges(
    entries: impl IntoIterator<Item = u64>,
    intra_succs: &BTreeMap<u64, Vec<u64>>,
) -> BTreeSet<(u64, u64)> {
    let mut back_edges = BTreeSet::new();
    for entry in entries {
        let mut color: BTreeMap<u64, u8> = BTreeMap::new(); // 0=white, 1=gray, 2=black
        let mut stack: Vec<(u64, usize)> = vec![(entry, 0)];
        color.insert(entry, 1);
        while let Some((u, idx)) = stack.pop() {
            let succs = intra_succs.get(&u).map(Vec::as_slice).unwrap_or(&[]);
            if idx < succs.len() {
                stack.push((u, idx + 1));
                let v = succs[idx];
                match color.get(&v).copied().unwrap_or(0) {
                    1 => {
                        back_edges.insert((u, v));
                    }
                    0 => {
                        color.insert(v, 1);
                        stack.push((v, 0));
                    }
                    _ => {}
                }
            } else {
                color.insert(u, 2);
            }
        }
    }
    back_edges
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RuntimeState {
    regs: [SymVal; 16],
    stack_slots: BTreeMap<i64, SymVal>,
    flags: FlagsKind,
    dx_port: Option<u16>,
    io_buf_word24: SymVal,
    io_buf_word32: SymVal,
    io_buf_word56: SymVal,
    io_buf_word64: SymVal,
    io_buf_fresh_from: Option<TxTag>,
    cqe_ingress: CqeIngressState,
    active_tx: ActiveTx,
}

impl RuntimeState {
    fn entry(runtime_entry_rbp: Option<u64>) -> Self {
        let mut regs = [SymVal::Unknown; 16];
        regs[usize::from(REG_RSP)] = SymVal::StackPtr(0);
        if let Some(rbp) = runtime_entry_rbp {
            regs[usize::from(REG_RBP)] = SymVal::Const(rbp);
        }
        Self {
            regs,
            stack_slots: BTreeMap::new(),
            flags: FlagsKind::None,
            dx_port: None,
            io_buf_word24: SymVal::Unknown,
            io_buf_word32: SymVal::Unknown,
            io_buf_word56: SymVal::Unknown,
            io_buf_word64: SymVal::Unknown,
            io_buf_fresh_from: None,
            cqe_ingress: CqeIngressState::None,
            active_tx: ActiveTx::None,
        }
    }

    fn join_from(&mut self, other: &Self) -> bool {
        debug_assert_eq!(self.active_tx, other.active_tx);
        debug_assert_eq!(self.cqe_ingress, other.cqe_ingress);
        let mut changed = false;
        for r in 0..16 {
            if self.regs[r] != SymVal::Unknown && self.regs[r] != other.regs[r] {
                self.regs[r] = SymVal::Unknown;
                changed = true;
            }
        }
        let mut to_remove = Vec::new();
        for (&k, &v) in &self.stack_slots {
            if other.stack_slots.get(&k) != Some(&v) {
                to_remove.push(k);
            }
        }
        if !to_remove.is_empty() {
            for k in to_remove {
                self.stack_slots.remove(&k);
            }
            changed = true;
        }
        if self.flags != FlagsKind::None && self.flags != other.flags {
            self.flags = FlagsKind::None;
            changed = true;
        }
        if self.dx_port.is_some() && self.dx_port != other.dx_port {
            self.dx_port = None;
            changed = true;
        }
        if self.io_buf_word24 != SymVal::Unknown && self.io_buf_word24 != other.io_buf_word24 {
            self.io_buf_word24 = SymVal::Unknown;
            changed = true;
        }
        if self.io_buf_word32 != SymVal::Unknown && self.io_buf_word32 != other.io_buf_word32 {
            self.io_buf_word32 = SymVal::Unknown;
            changed = true;
        }
        if self.io_buf_word56 != SymVal::Unknown && self.io_buf_word56 != other.io_buf_word56 {
            self.io_buf_word56 = SymVal::Unknown;
            changed = true;
        }
        if self.io_buf_word64 != SymVal::Unknown && self.io_buf_word64 != other.io_buf_word64 {
            self.io_buf_word64 = SymVal::Unknown;
            changed = true;
        }
        if self.io_buf_fresh_from.is_some() && self.io_buf_fresh_from != other.io_buf_fresh_from {
            self.io_buf_fresh_from = None;
            changed = true;
        }
        changed
    }
}

fn sync_dx_port_from_reg(st: &mut RuntimeState) {
    st.dx_port = match st.regs[usize::from(REG_RDX)] {
        SymVal::Const(c) => Some((c & 0xFFFF) as u16),
        _ => None,
    };
}

fn scrub_tx_tokens(st: &mut RuntimeState) {
    for r in 0..16 {
        if st.regs[r].is_tx_or_cqe_token() {
            st.regs[r] = SymVal::Unknown;
        }
    }
    st.stack_slots.retain(|_, v| !v.is_tx_or_cqe_token());
    st.flags = FlagsKind::None;
    st.io_buf_fresh_from = None;
    st.cqe_ingress = CqeIngressState::None;
    st.active_tx = ActiveTx::None;
}

fn verify_active_tx_discharged(
    active_tx: ActiveTx,
    cqe_ingress: CqeIngressState,
    pc: u64,
    allow_ready_cqe_for_poll: bool,
) -> Result<(), BridgeAuditError> {
    match cqe_ingress {
        CqeIngressState::None => {}
        CqeIngressState::Ready { obs_id: _ } if allow_ready_cqe_for_poll => {}
        other => {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_POLL_TX_VIOLATION,
                format!(
                    "unconsumed or partial CQE ingress state {other:?} at boundary 0x{pc:x} (must be consumed immediately by POLL call os_step)"
                ),
                Some(pc),
                None,
            ));
        }
    }
    match active_tx {
        ActiveTx::None => Ok(()),
        ActiveTx::Submit {
            tx_site,
            tx_id: _,
            domain,
            sqe_copied,
            doorbell_count,
        } => {
            if (domain & SUB_ZERO) != 0 && (!sqe_copied || doorbell_count != 1) {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_SUBMIT_TX_VIOLATION,
                    format!(
                        "SUBMIT path from 0x{tx_site:x} reaches boundary 0x{pc:x} with rax==0 feasible (domain=0x{domain:02x}) without exact 64B SQE copy + single SQ1 doorbell (sqe_copied={sqe_copied}, doorbell_count={doorbell_count})"
                    ),
                    Some(pc),
                    Some(tx_site),
                ));
            }
            if (domain & !SUB_ZERO) != 0 && doorbell_count != 0 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_SUBMIT_TX_VIOLATION,
                    format!(
                        "SUBMIT path from 0x{tx_site:x} reaches boundary 0x{pc:x} with non-zero status feasible (domain=0x{domain:02x}) and doorbell_count={doorbell_count}"
                    ),
                    Some(pc),
                    Some(tx_site),
                ));
            }
            Ok(())
        }
        ActiveTx::Poll {
            tx_site,
            tx_id: _,
            domain,
            doorbell_count,
        } => {
            if (domain & POLL_ACK_EXACT) != 0 && doorbell_count != 1 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_POLL_TX_VIOLATION,
                    format!(
                        "POLL path from 0x{tx_site:x} reaches boundary 0x{pc:x} with ack-required status feasible (domain=0x{domain:02x}) and doorbell_count={doorbell_count} (expected exact 1)"
                    ),
                    Some(pc),
                    Some(tx_site),
                ));
            }
            if (domain & !POLL_ACK_EXACT) != 0 && doorbell_count != 0 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_POLL_TX_VIOLATION,
                    format!(
                        "POLL path from 0x{tx_site:x} reaches boundary 0x{pc:x} with non-ack status feasible (domain=0x{domain:02x}) and doorbell_count={doorbell_count} (expected 0)"
                    ),
                    Some(pc),
                    Some(tx_site),
                ));
            }
            Ok(())
        }
    }
}

fn apply_cqe_ingress_copy(
    st: &mut RuntimeState,
    obs_id: u64,
    half_bits: u8,
    pc: u64,
) -> Result<(), BridgeAuditError> {
    match (st.cqe_ingress, half_bits) {
        (CqeIngressState::None, 0b11) => {
            st.cqe_ingress = CqeIngressState::Ready { obs_id };
            Ok(())
        }
        (CqeIngressState::None, 0b01 | 0b10) => {
            st.cqe_ingress = CqeIngressState::Partial {
                obs_id,
                mask: half_bits,
            };
            Ok(())
        }
        (CqeIngressState::Partial { obs_id: cur, mask }, hb)
            if cur == obs_id && (mask & hb) == 0 && (mask | hb) == 0b11 =>
        {
            st.cqe_ingress = CqeIngressState::Ready { obs_id };
            Ok(())
        }
        (cur, hb) => Err(BridgeAuditError::with_addrs(
            E_BRIDGE_POLL_TX_VIOLATION,
            format!(
                "duplicate, mismatched, or stray CQE ingress copy at 0x{pc:x} (cur={cur:?}, obs_id=0x{obs_id:x}, half_bits=0b{hb:02b})"
            ),
            Some(pc),
            None,
        )),
    }
}

fn verify_root_call_stack_preconditions(
    st: &RuntimeState,
    spec: &ComposedNvmeBridgeSpec,
    pc: u64,
    target: u64,
) -> Result<(), BridgeAuditError> {
    let SymVal::StackPtr(delta) = st.regs[usize::from(REG_RSP)] else {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "call os_step at 0x{pc:x} has untracked rsp {:?}",
                st.regs[usize::from(REG_RSP)]
            ),
            Some(pc),
            Some(target),
        ));
    };
    if delta > 0 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!("call os_step at 0x{pc:x} has rsp above stack_top (delta={delta})"),
            Some(pc),
            Some(target),
        ));
    }
    let stack_top = spec.stack_range.checked_end().ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "stack_range end overflow")
    })?;
    let used_bytes = delta.unsigned_abs();
    let rsp_vaddr = stack_top.checked_sub(used_bytes).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!("call os_step at 0x{pc:x} rsp underflow"),
            Some(pc),
            Some(target),
        )
    })?;
    if rsp_vaddr % 16 != 0 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "call os_step at 0x{pc:x} violates System V ABI 16-byte pre-call rsp alignment (rsp=0x{rsp_vaddr:x}, mod 16 = {})",
                rsp_vaddr % 16
            ),
            Some(pc),
            Some(target),
        ));
    }
    let guard_end = spec.stack_guard_range.checked_end().ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "stack_guard_range end overflow")
    })?;
    let frame_lo = rsp_vaddr.checked_sub(ROOT_PEAK_STACK_BYTES).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!("call os_step at 0x{pc:x} root peak stack underflows address 0"),
            Some(pc),
            Some(target),
        )
    })?;
    if frame_lo <= guard_end || frame_lo < spec.stack_range.start {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "call os_step at 0x{pc:x} insufficient stack headroom: [0x{frame_lo:x}..0x{rsp_vaddr:x}) reaches guard/bottom (guard_end=0x{guard_end:x}, peak={ROOT_PEAK_STACK_BYTES})"
            ),
            Some(pc),
            Some(target),
        ));
    }
    let frame_len = stack_top - frame_lo;
    let protected: [(&str, u64, u64); 3] = [
        ("os_world", spec.os_world_vaddr, OS_WORLD_LEN),
        ("io_buf", spec.io_buf_vaddr, spec.io_buf_len),
        (
            "stack_guard",
            spec.stack_guard_range.start,
            spec.stack_guard_range.len,
        ),
    ];
    for (name, p_start, p_len) in protected {
        ensure_ranges_disjoint(frame_lo, frame_len, p_start, p_len).map_err(|e| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_OVERLAPPING_REGIONS,
                format!(
                    "call os_step at 0x{pc:x} stack frame [0x{frame_lo:x}..0x{stack_top:x}) overlaps {name}: {e:?}"
                ),
                Some(pc),
                Some(p_start),
            )
        })?;
    }
    for dma in &spec.runtime_dma_ranges {
        ensure_ranges_disjoint(frame_lo, frame_len, dma.start, dma.len).map_err(|e| {
            BridgeAuditError::with_addrs(
                E_BRIDGE_OVERLAPPING_REGIONS,
                format!(
                    "call os_step at 0x{pc:x} stack frame [0x{frame_lo:x}..0x{stack_top:x}) overlaps runtime_dma [0x{:x}..+0x{:x}): {e:?}",
                    dma.start, dma.len
                ),
                Some(pc),
                Some(dma.start),
            )
        })?;
    }
    Ok(())
}

fn verify_submit_dma_prp1_containment(
    st: &RuntimeState,
    spec: &ComposedNvmeBridgeSpec,
    pc: u64,
    target: u64,
) -> Result<(), BridgeAuditError> {
    let SymVal::Const(opcode) = st.io_buf_word32 else {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "SUBMIT call os_step at 0x{pc:x} has unknown/unproven io_buf[32] (opcode)={:?}",
                st.io_buf_word32
            ),
            Some(pc),
            Some(target),
        ));
    };
    if opcode > 2 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "SUBMIT call os_step at 0x{pc:x} has invalid NVMe opcode={opcode} (expected 0, 1, or 2)"
            ),
            Some(pc),
            Some(target),
        ));
    }
    let SymVal::Const(nlb) = st.io_buf_word56 else {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "SUBMIT call os_step at 0x{pc:x} has unknown/unproven io_buf[56] (nlb)={:?}",
                st.io_buf_word56
            ),
            Some(pc),
            Some(target),
        ));
    };
    if !(1..=8).contains(&nlb) {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "SUBMIT call os_step at 0x{pc:x} has out-of-range io_buf[56] nlb={nlb} (expected 1..=8)"
            ),
            Some(pc),
            Some(target),
        ));
    }
    let SymVal::Const(prp1) = st.io_buf_word64 else {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "SUBMIT call os_step at 0x{pc:x} has unknown/unproven io_buf[64] (prp1)={:?}",
                st.io_buf_word64
            ),
            Some(pc),
            Some(target),
        ));
    };
    if prp1 % PAGE_SIZE != 0 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "SUBMIT call os_step at 0x{pc:x} has unaligned io_buf[64] prp1=0x{prp1:x} (must be 4 KiB-aligned)"
            ),
            Some(pc),
            Some(prp1),
        ));
    }
    let dma_len = nlb.checked_mul(PAGE_SIZE).ok_or_else(|| {
        BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!("SUBMIT call os_step at 0x{pc:x} nlb * 4096 overflow"),
            Some(pc),
            Some(prp1),
        )
    })?;
    let contained = spec
        .runtime_dma_ranges
        .iter()
        .any(|r| range_contains_span(*r, prp1, dma_len));
    if !contained {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            format!(
                "SUBMIT call os_step at 0x{pc:x} DMA span [0x{prp1:x}..+0x{dma_len:x}) (nlb={nlb}) lies outside spec.runtime_dma_ranges"
            ),
            Some(pc),
            Some(prp1),
        ));
    }
    Ok(())
}

fn eval_jcc_on_test_submit(cond: JccCond, width: u8, domain: u8) -> (u8, u8) {
    // Returns (taken_domain, fallthrough_domain) for `test rax, rax` (or `test eax, eax`).
    let taken_mask = match (cond, width) {
        (JccCond::E, 8) => SUB_ZERO,
        (JccCond::Ne, 8) => SUB_POS_LO32_ZERO | SUB_POS_OTHER | SUB_NEG,
        (JccCond::S, 8) | (JccCond::L, 8) => SUB_NEG,
        (JccCond::Ns, 8) | (JccCond::Ge, 8) => SUB_ZERO | SUB_POS_LO32_ZERO | SUB_POS_OTHER,
        (JccCond::Le, 8) => SUB_ZERO | SUB_NEG,
        (JccCond::G, 8) => SUB_POS_LO32_ZERO | SUB_POS_OTHER,
        // 32-bit test CANNOT distinguish `0` from `0x1_0000_0000` (SUB_POS_LO32_ZERO)!
        (JccCond::E, 4) => SUB_ZERO | SUB_POS_LO32_ZERO,
        (JccCond::Ne, 4) => SUB_POS_OTHER | SUB_NEG,
        // Any other condition/width is conservatively sound (both branches keep full domain).
        _ => return (domain, domain),
    };
    let taken = domain & taken_mask;
    let fall = domain & (!taken_mask & SUB_ALL);
    (taken, fall)
}

fn eval_jcc_on_cmp_submit(cond: JccCond, imm: i64, width: u8, domain: u8) -> (u8, u8) {
    if width == 8 && imm == 0 {
        return eval_jcc_on_test_submit(cond, 8, domain);
    }
    if width == 4 && imm == 0 {
        return eval_jcc_on_test_submit(cond, 4, domain);
    }
    (domain, domain)
}

fn eval_jcc_on_test_poll(cond: JccCond, width: u8, domain: u8) -> (u8, u8) {
    let taken_mask = match (cond, width) {
        (JccCond::E, 8) => POLL_ZERO,
        (JccCond::Ne, 8) => POLL_ALL & !POLL_ZERO,
        (JccCond::S, 8) | (JccCond::L, 8) => POLL_NEG96 | POLL_NEG30 | POLL_OTHER_NEG,
        (JccCond::Ns, 8) | (JccCond::Ge, 8) => POLL_ZERO | POLL_ONE | POLL_OTHER_POS,
        (JccCond::Le, 8) => POLL_ZERO | POLL_NEG96 | POLL_NEG30 | POLL_OTHER_NEG,
        (JccCond::G, 8) => POLL_ONE | POLL_OTHER_POS,
        (JccCond::E, 4) => POLL_ZERO | POLL_OTHER_POS,
        (JccCond::Ne, 4) => POLL_ALL & !POLL_ZERO,
        _ => return (domain, domain),
    };
    let taken = domain & taken_mask;
    let fall = domain & (!taken_mask & POLL_ALL);
    (taken, fall)
}

fn eval_jcc_on_cmp_poll(cond: JccCond, imm: i64, width: u8, domain: u8) -> (u8, u8) {
    if width != 8 {
        if width == 4 && imm == 0 {
            return eval_jcc_on_test_poll(cond, 4, domain);
        }
        return (domain, domain);
    }
    let taken_mask = match (cond, imm) {
        (JccCond::E, 0) => POLL_ZERO,
        (JccCond::Ne, 0) => POLL_ALL & !POLL_ZERO,
        (JccCond::S, 0) | (JccCond::L, 0) => POLL_NEG96 | POLL_NEG30 | POLL_OTHER_NEG,
        (JccCond::Ns, 0) | (JccCond::Ge, 0) => POLL_ZERO | POLL_ONE | POLL_OTHER_POS,
        (JccCond::Le, 0) => POLL_ZERO | POLL_NEG96 | POLL_NEG30 | POLL_OTHER_NEG,
        (JccCond::G, 0) => POLL_ONE | POLL_OTHER_POS,
        (JccCond::E, -96) => POLL_NEG96,
        (JccCond::Ne, -96) => POLL_ALL & !POLL_NEG96,
        (JccCond::E, 1) => POLL_ONE,
        (JccCond::Ne, 1) => POLL_ALL & !POLL_ONE,
        (JccCond::E, -30) => POLL_NEG30,
        (JccCond::Ne, -30) => POLL_ALL & !POLL_NEG30,
        _ => return (domain, domain),
    };
    let taken = domain & taken_mask;
    let fall = domain & (!taken_mask & POLL_ALL);
    (taken, fall)
}

fn combine_sym_add(a: SymVal, b: SymVal, spec: &ComposedNvmeBridgeSpec) -> SymVal {
    let nvme_sqe_base = spec.os_world_vaddr + NVME_SQE_RING_OFFSET;
    let nvme_cqe_base = spec.os_world_vaddr + NVME_CQE_RING_OFFSET;

    match (a, b) {
        (SymVal::Const(0), other) | (other, SymVal::Const(0)) => other,
        (SymVal::Const(x), SymVal::Const(y)) => SymVal::Const(x.wrapping_add(y)),
        (SymVal::StackPtr(d), SymVal::Const(c)) | (SymVal::Const(c), SymVal::StackPtr(d)) => {
            SymVal::StackPtr(d.wrapping_add(c as i64))
        }
        (SymVal::SubmitNewTail(tx), SymVal::Const(c))
        | (SymVal::Const(c), SymVal::SubmitNewTail(tx))
            if (c as i64) == -1 =>
        {
            SymVal::SubmitOldTailRaw(tx)
        }
        (SymVal::SubmitSlotScaled { tx_id, factor: 64 }, SymVal::Const(c))
        | (SymVal::Const(c), SymVal::SubmitSlotScaled { tx_id, factor: 64 }) => {
            if c == nvme_sqe_base {
                SymVal::SubmitSqeSrcPtr(tx_id)
            } else if c == spec.nvme_iosq_vaddr {
                SymVal::SubmitSqeDstPtr(tx_id)
            } else {
                SymVal::Unknown
            }
        }
        (SymVal::PollSlotScaled { obs_id, factor: 16 }, SymVal::Const(c))
        | (SymVal::Const(c), SymVal::PollSlotScaled { obs_id, factor: 16 }) => {
            if c == spec.nvme_iocq_vaddr {
                SymVal::PollCqeSrcPtr {
                    obs_id,
                    byte_off: 0,
                }
            } else if c == nvme_cqe_base {
                SymVal::PollCqeDstPtr {
                    obs_id,
                    byte_off: 0,
                }
            } else {
                SymVal::Unknown
            }
        }
        (SymVal::PollCqeSrcPtr { obs_id, byte_off }, SymVal::Const(c))
        | (SymVal::Const(c), SymVal::PollCqeSrcPtr { obs_id, byte_off }) => byte_off
            .checked_add(c)
            .map_or(SymVal::Unknown, |off| SymVal::PollCqeSrcPtr {
                obs_id,
                byte_off: off,
            }),
        (SymVal::PollCqeDstPtr { obs_id, byte_off }, SymVal::Const(c))
        | (SymVal::Const(c), SymVal::PollCqeDstPtr { obs_id, byte_off }) => byte_off
            .checked_add(c)
            .map_or(SymVal::Unknown, |off| SymVal::PollCqeDstPtr {
                obs_id,
                byte_off: off,
            }),
        (
            SymVal::NvmeBar0Ptr {
                stride_mult,
                byte_off,
            },
            SymVal::Const(c),
        )
        | (
            SymVal::Const(c),
            SymVal::NvmeBar0Ptr {
                stride_mult,
                byte_off,
            },
        ) => SymVal::NvmeBar0Ptr {
            stride_mult,
            byte_off: byte_off.wrapping_add(c as i64),
        },
        (
            SymVal::NvmeBar0Ptr {
                stride_mult,
                byte_off,
            },
            SymVal::NvmeDbStrideScaled(k),
        )
        | (
            SymVal::NvmeDbStrideScaled(k),
            SymVal::NvmeBar0Ptr {
                stride_mult,
                byte_off,
            },
        ) => SymVal::NvmeBar0Ptr {
            stride_mult: stride_mult.wrapping_add(k),
            byte_off,
        },
        (SymVal::NvmeDbStrideScaled(k1), SymVal::NvmeDbStrideScaled(k2)) => {
            SymVal::NvmeDbStrideScaled(k1.wrapping_add(k2))
        }
        _ => SymVal::Unknown,
    }
}

fn scale_sym_val(val: SymVal, scale: u8) -> SymVal {
    if scale == 1 {
        return val;
    }
    let s = u64::from(scale);
    match val {
        SymVal::Const(c) => SymVal::Const(c.wrapping_mul(s)),
        SymVal::SubmitSlotScaled { tx_id, factor } => SymVal::SubmitSlotScaled {
            tx_id,
            factor: factor.saturating_mul(s),
        },
        SymVal::PollSlotScaled { obs_id, factor } => SymVal::PollSlotScaled {
            obs_id,
            factor: factor.saturating_mul(s),
        },
        SymVal::NvmeDbStrideScaled(k) => {
            SymVal::NvmeDbStrideScaled(k.wrapping_mul(i64::from(scale)))
        }
        _ => SymVal::Unknown,
    }
}

fn eval_mem_addr_sym(
    mem: MemAddr,
    next_vaddr: u64,
    regs: &[SymVal; 16],
    spec: &ComposedNvmeBridgeSpec,
) -> SymVal {
    // Sum all concrete constants first so base/index/disp ordering never loses precision!
    let mut const_sum: u64 = mem.disp as u64;
    if mem.rip_relative {
        const_sum = const_sum.wrapping_add(next_vaddr);
    }
    let mut sym_terms: [Option<SymVal>; 2] = [None, None];
    let mut term_count = 0usize;

    if let Some(b) = mem.base {
        match regs[usize::from(b)] {
            SymVal::Const(c) => const_sum = const_sum.wrapping_add(c),
            other => {
                sym_terms[term_count] = Some(other);
                term_count += 1;
            }
        }
    }
    if let Some(ix) = mem.index {
        let scaled = scale_sym_val(regs[usize::from(ix)], mem.scale);
        match scaled {
            SymVal::Const(c) => const_sum = const_sum.wrapping_add(c),
            other => {
                sym_terms[term_count] = Some(other);
                term_count += 1;
            }
        }
    }

    match (term_count, sym_terms[0], sym_terms[1]) {
        (0, _, _) => SymVal::Const(const_sum),
        (1, Some(t0), _) => combine_sym_add(t0, SymVal::Const(const_sum), spec),
        (2, Some(t0), Some(t1)) => {
            let combined = combine_sym_add(t0, t1, spec);
            combine_sym_add(combined, SymVal::Const(const_sum), spec)
        }
        _ => SymVal::Unknown,
    }
}

fn apply_alu_imm(op: AluOp, cur: SymVal, imm: i64, width: u8, spec: &ComposedNvmeBridgeSpec) -> SymVal {
    if width < 4 {
        return SymVal::Unknown;
    }
    let mask = if width == 4 {
        0xFFFF_FFFFu64
    } else {
        u64::MAX
    };
    match (op, cur) {
        (AluOp::Add, SymVal::StackPtr(d)) if width == 8 => SymVal::StackPtr(d.wrapping_add(imm)),
        (AluOp::Add, v) if width == 8 => combine_sym_add(v, SymVal::Const(imm as u64), spec),
        (AluOp::Add, SymVal::Const(c)) => SymVal::Const(c.wrapping_add(imm as u64) & mask),
        (AluOp::Sub, SymVal::SubmitNewTail(tx)) if imm == 1 => SymVal::SubmitOldTailRaw(tx),
        (AluOp::Sub, SymVal::StackPtr(d)) if width == 8 => SymVal::StackPtr(d.wrapping_sub(imm)),
        (AluOp::Sub, SymVal::Const(c)) => SymVal::Const(c.wrapping_sub(imm as u64) & mask),
        (AluOp::And, SymVal::SubmitOldTailRaw(tx)) if imm == 15 => {
            SymVal::SubmitSlotScaled { tx_id: tx, factor: 1 }
        }
        (AluOp::And, SymVal::PollCqHead(obs_id)) if imm == 15 => SymVal::PollSlotScaled {
            obs_id,
            factor: 1,
        },
        (AluOp::And, SymVal::Const(c)) => SymVal::Const((c & (imm as u64)) & mask),
        (AluOp::Or, SymVal::Const(c)) => SymVal::Const((c | (imm as u64)) & mask),
        (AluOp::Xor, SymVal::Const(c)) => SymVal::Const((c ^ (imm as u64)) & mask),
        (AluOp::Shl, SymVal::SubmitSlotScaled { tx_id, factor }) if (0..=16).contains(&imm) => {
            SymVal::SubmitSlotScaled {
                tx_id,
                factor: factor.saturating_mul(1u64 << (imm as u32)),
            }
        }
        (AluOp::Shl, SymVal::PollSlotScaled { obs_id, factor }) if (0..=16).contains(&imm) => {
            SymVal::PollSlotScaled {
                obs_id,
                factor: factor.saturating_mul(1u64 << (imm as u32)),
            }
        }
        (AluOp::Shl, SymVal::NvmeDbStrideScaled(k)) if (0..=8).contains(&imm) => {
            SymVal::NvmeDbStrideScaled(k.wrapping_mul(1i64 << (imm as u32)))
        }
        (AluOp::Shl, SymVal::Const(c)) => {
            let shift = (imm as u32) & if width == 8 { 63 } else { 31 };
            SymVal::Const(((c & mask).wrapping_shl(shift)) & mask)
        }
        (AluOp::Shr, SymVal::Const(c)) => {
            let shift = (imm as u32) & if width == 8 { 63 } else { 31 };
            SymVal::Const(((c & mask).wrapping_shr(shift)) & mask)
        }
        (AluOp::Imul, SymVal::SubmitSlotScaled { tx_id, factor }) if imm > 0 => {
            SymVal::SubmitSlotScaled {
                tx_id,
                factor: factor.saturating_mul(imm as u64),
            }
        }
        (AluOp::Imul, SymVal::PollSlotScaled { obs_id, factor }) if imm > 0 => {
            SymVal::PollSlotScaled {
                obs_id,
                factor: factor.saturating_mul(imm as u64),
            }
        }
        (AluOp::Imul, SymVal::NvmeDbStrideScaled(k)) => {
            SymVal::NvmeDbStrideScaled(k.wrapping_mul(imm))
        }
        (AluOp::Imul, SymVal::Const(c)) => SymVal::Const(c.wrapping_mul(imm as u64) & mask),
        _ => SymVal::Unknown,
    }
}

fn apply_alu_reg(
    op: AluOp,
    dst_val: SymVal,
    src_val: SymVal,
    same_reg: bool,
    width: u8,
    spec: &ComposedNvmeBridgeSpec,
) -> SymVal {
    if width < 4 {
        return SymVal::Unknown;
    }
    if op == AluOp::Xor && same_reg {
        return SymVal::Const(0);
    }
    if op == AluOp::Sub && same_reg {
        return SymVal::Const(0);
    }
    match (op, dst_val, src_val) {
        (AluOp::Add, a, b) if width == 8 => combine_sym_add(a, b, spec),
        (AluOp::Add, SymVal::Const(a), SymVal::Const(b)) => {
            SymVal::Const(a.wrapping_add(b) & 0xFFFF_FFFF)
        }
        (AluOp::Sub, SymVal::Const(a), SymVal::Const(b)) => {
            let mask = if width == 4 { 0xFFFF_FFFFu64 } else { u64::MAX };
            SymVal::Const(a.wrapping_sub(b) & mask)
        }
        (AluOp::Sub, SymVal::SubmitNewTail(tx), SymVal::Const(1)) => SymVal::SubmitOldTailRaw(tx),
        (AluOp::And, SymVal::SubmitOldTailRaw(tx), SymVal::Const(15))
        | (AluOp::And, SymVal::Const(15), SymVal::SubmitOldTailRaw(tx)) => {
            SymVal::SubmitSlotScaled { tx_id: tx, factor: 1 }
        }
        (AluOp::And, SymVal::PollCqHead(obs_id), SymVal::Const(15))
        | (AluOp::And, SymVal::Const(15), SymVal::PollCqHead(obs_id)) => SymVal::PollSlotScaled {
            obs_id,
            factor: 1,
        },
        (AluOp::And, SymVal::Const(a), SymVal::Const(b)) => {
            let mask = if width == 4 { 0xFFFF_FFFFu64 } else { u64::MAX };
            SymVal::Const((a & b) & mask)
        }
        (AluOp::Or, SymVal::Const(a), SymVal::Const(b)) => {
            let mask = if width == 4 { 0xFFFF_FFFFu64 } else { u64::MAX };
            SymVal::Const((a | b) & mask)
        }
        (AluOp::Xor, SymVal::Const(a), SymVal::Const(b)) => {
            let mask = if width == 4 { 0xFFFF_FFFFu64 } else { u64::MAX };
            SymVal::Const((a ^ b) & mask)
        }
        (AluOp::Imul, SymVal::Const(a), SymVal::Const(b)) => {
            let mask = if width == 4 { 0xFFFF_FFFFu64 } else { u64::MAX };
            SymVal::Const(a.wrapping_mul(b) & mask)
        }
        _ => SymVal::Unknown,
    }
}

struct RuntimeAuditOutcome {
    verified_submit_tx_count: usize,
    verified_poll_tx_count: usize,
}

struct RuntimeAuditEnv<'a> {
    insns: &'a BTreeMap<u64, DetailedInsn>,
    back_edges: &'a BTreeSet<(u64, u64)>,
    spec: &'a ComposedNvmeBridgeSpec,
    runtime_entry_rbp: Option<u64>,
}

struct RuntimeTxTracker {
    seen_submit_instances: BTreeSet<(u64, u64)>,
    verified_submit_instances: BTreeSet<u64>,
    verified_submit_sites: BTreeSet<u64>,
    seen_poll_instances: BTreeSet<(u64, u64)>,
    poll_instance_domains: BTreeMap<u64, u8>,
    verified_poll_sites: BTreeSet<u64>,
}

fn classify_and_apply_runtime_store(
    addr_sym: SymVal,
    written_val: SymVal,
    width: u8,
    st: &mut RuntimeState,
    spec: &ComposedNvmeBridgeSpec,
    tracker: &mut RuntimeTxTracker,
    pc: u64,
) -> Result<(), BridgeAuditError> {
    let w64 = u64::from(width);
    match addr_sym {
        SymVal::StackPtr(off) => {
            let stack_len = spec.stack_range.len as i64;
            let Some(write_end) = off.checked_add(i64::from(width)) else {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                    format!("runtime stack write at 0x{pc:x} offset overflow"),
                    Some(pc),
                    None,
                ));
            };
            if off < -stack_len || write_end > 0 {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                    format!(
                        "runtime stack write at 0x{pc:x} offset [{off}..{write_end}) escapes stack_range"
                    ),
                    Some(pc),
                    None,
                ));
            }
            // Full-width overlap check against EVERY tracked 8-byte stack slot `[slot_off..slot_off+8)`:
            // rejects partial and straddling writes (e.g. `mov [rsp + 4], rax` overlapping `[rsp + 8..+16)`!).
            let mut overlapping_slots: Vec<i64> = Vec::new();
            for (&slot_off, &slot_val) in &st.stack_slots {
                let slot_end = slot_off.saturating_add(8);
                if off < slot_end && slot_off < write_end {
                    if slot_val == SymVal::SavedRetAddr {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!(
                                "runtime stack write at 0x{pc:x} spanning [{off}..{write_end}) overlaps saved return address slot [{slot_off}..{slot_end})"
                            ),
                            Some(pc),
                            None,
                        ));
                    }
                    overlapping_slots.push(slot_off);
                }
            }
            for slot_off in overlapping_slots {
                st.stack_slots.remove(&slot_off);
            }
            if width == 8 {
                st.stack_slots.insert(off, written_val);
            }
            Ok(())
        }
        SymVal::Const(addr) => {
            // 1. Writable io_buf mailbox
            let io_range = VaddrRange::new(spec.io_buf_vaddr, spec.io_buf_len);
            if range_contains_span(io_range, addr, w64) {
                let rel = addr - spec.io_buf_vaddr;
                if rel == IO_BUF_SUB_OP_OFFSET && width == 8 {
                    st.io_buf_word24 = written_val;
                } else if spans_overlap(rel, w64, IO_BUF_SUB_OP_OFFSET, 8) {
                    st.io_buf_word24 = SymVal::Unknown;
                }
                if rel == IO_BUF_OPCODE_OFFSET && width == 8 {
                    st.io_buf_word32 = written_val;
                } else if spans_overlap(rel, w64, IO_BUF_OPCODE_OFFSET, 8) {
                    st.io_buf_word32 = SymVal::Unknown;
                }
                if rel == IO_BUF_NLB_OFFSET && width == 8 {
                    st.io_buf_word56 = written_val;
                } else if spans_overlap(rel, w64, IO_BUF_NLB_OFFSET, 8) {
                    st.io_buf_word56 = SymVal::Unknown;
                }
                if rel == IO_BUF_PRP1_OFFSET && width == 8 {
                    st.io_buf_word64 = written_val;
                } else if spans_overlap(rel, w64, IO_BUF_PRP1_OFFSET, 8) {
                    st.io_buf_word64 = SymVal::Unknown;
                }
                if spans_overlap(rel, w64, IO_BUF_POLL_NEW_HEAD_OFFSET, 16) {
                    st.io_buf_fresh_from = None;
                }
                return Ok(());
            }

            // While a CQE ingress copy is pending consumption by POLL, forbid intervening non-io_buf writes!
            if st.cqe_ingress != CqeIngressState::None {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_POLL_TX_VIOLATION,
                    format!(
                        "intervening non-io_buf write to 0x{addr:x} at 0x{pc:x} while CQE ingress copy {:?} is pending POLL",
                        st.cqe_ingress
                    ),
                    Some(pc),
                    Some(addr),
                ));
            }

            // 2. Bridge-private state range (EXCEPT immutable boot-initialized bar0 & db_stride!)
            if range_contains_span(spec.bridge_state_range, addr, w64) {
                let rel = addr - spec.bridge_state_range.start;
                if spans_overlap(rel, w64, spec.state_off_nvme_bar0, 8)
                    || spans_overlap(rel, w64, spec.state_off_nvme_db_stride, 8)
                {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                        format!(
                            "runtime write at 0x{pc:x} mutates boot-immutable NVMe BAR0/db_stride state at offset 0x{rel:x}"
                        ),
                        Some(pc),
                        Some(addr),
                    ));
                }
                return Ok(());
            }

            // 3. Approved runtime DMA scratch ranges (already proven disjoint from os_world/tables/etc.)
            for dma in &spec.runtime_dma_ranges {
                if range_contains_span(*dma, addr, w64) {
                    return Ok(());
                }
            }

            // 4. Everything else (cap_arena, gpu_disp, nvme_state, page tables, GDT/IDT, admin queues,
            //    IOSQ/IOCQ outside checked copy, stack guard, PF_X, unknown) -> FAIL CLOSED!
            Err(BridgeAuditError::with_addrs(
                E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                format!(
                    "forbidden runtime write at 0x{pc:x} targeting [0x{addr:x}..+0x{w64:x})"
                ),
                Some(pc),
                Some(addr),
            ))
        }
        SymVal::PollCqeDstPtr { obs_id, byte_off } => {
            if width == 8 && byte_off == 0 && written_val == SymVal::PollCqeWord0(obs_id) {
                return apply_cqe_ingress_copy(st, obs_id, 0b01, pc);
            }
            if width == 8 && byte_off == 8 && written_val == SymVal::PollCqeWord1(obs_id) {
                return apply_cqe_ingress_copy(st, obs_id, 0b10, pc);
            }
            Err(BridgeAuditError::with_addrs(
                E_BRIDGE_POLL_TX_VIOLATION,
                format!(
                    "unchecked or mismatched write to nvme_state CQE ring at 0x{pc:x} (obs_id=0x{obs_id:x}, byte_off={byte_off}, width={width}, val={written_val:?})"
                ),
                Some(pc),
                None,
            ))
        }
        SymVal::NvmeBar0Ptr {
            stride_mult,
            byte_off,
        } => {
            if st.cqe_ingress != CqeIngressState::None {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_POLL_TX_VIOLATION,
                    format!(
                        "intervening BAR0 MMIO write at 0x{pc:x} while CQE ingress copy {:?} is pending POLL",
                        st.cqe_ingress
                    ),
                    Some(pc),
                    None,
                ));
            }
            if byte_off == NVME_DOORBELL_BASE_OFFSET && stride_mult == 2 {
                // Frozen exact NVMe SQ1 doorbell write inside verified SUBMIT transaction!
                let ActiveTx::Submit {
                    tx_site,
                    tx_id,
                    domain,
                    sqe_copied,
                    doorbell_count,
                } = st.active_tx
                else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_SUBMIT_TX_VIOLATION,
                        format!("SQ1 doorbell write at 0x{pc:x} outside an active SUBMIT transaction"),
                        Some(pc),
                        None,
                    ));
                };
                if domain != SUB_ZERO {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_SUBMIT_TX_VIOLATION,
                        format!(
                            "SQ1 doorbell write at 0x{pc:x} reachable with non-zero SUBMIT status domain=0x{domain:02x} (must be exact rax == 0 ONLY!)"
                        ),
                        Some(pc),
                        None,
                    ));
                }
                if width != 4 {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_SUBMIT_TX_VIOLATION,
                        format!("SQ1 doorbell write at 0x{pc:x} width={width}, expected 32-bit (4)"),
                        Some(pc),
                        None,
                    ));
                }
                if written_val != SymVal::SubmitNewTail(tx_id) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_SUBMIT_TX_VIOLATION,
                        format!(
                            "SQ1 doorbell write at 0x{pc:x} writes {:?}, expected post-check new_tail [io_buf + 112]",
                            written_val
                        ),
                        Some(pc),
                        None,
                    ));
                }
                if !sqe_copied {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_SUBMIT_TX_VIOLATION,
                        format!("SQ1 doorbell written at 0x{pc:x} before exact 64B SQE copy"),
                        Some(pc),
                        None,
                    ));
                }
                if doorbell_count != 0 {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_SUBMIT_TX_VIOLATION,
                        format!("duplicate/aliasing SQ1 doorbell write at 0x{pc:x}"),
                        Some(pc),
                        None,
                    ));
                }
                st.active_tx = ActiveTx::Submit {
                    tx_site,
                    tx_id,
                    domain,
                    sqe_copied,
                    doorbell_count: 1,
                };
                tracker.verified_submit_instances.insert(tx_id);
                tracker.verified_submit_sites.insert(tx_site);
                return Ok(());
            }

            if byte_off == NVME_DOORBELL_BASE_OFFSET && stride_mult == 3 {
                // Frozen exact NVMe CQ1 doorbell write inside verified POLL transaction!
                let ActiveTx::Poll {
                    tx_site,
                    tx_id,
                    domain,
                    doorbell_count,
                } = st.active_tx
                else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!("CQ1 doorbell write at 0x{pc:x} outside an active POLL transaction"),
                        Some(pc),
                        None,
                    ));
                };
                if domain == 0 || (domain & !POLL_ACK_EXACT) != 0 {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!(
                            "CQ1 doorbell write at 0x{pc:x} reachable with forbidden POLL status domain=0x{domain:02x} (allowed ONLY rax==0 || rax==-96)"
                        ),
                        Some(pc),
                        None,
                    ));
                }
                if width != 4 {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!("CQ1 doorbell write at 0x{pc:x} width={width}, expected 32-bit (4)"),
                        Some(pc),
                        None,
                    ));
                }
                if written_val != SymVal::PollNewHead(tx_id) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!(
                            "CQ1 doorbell write at 0x{pc:x} writes {:?}, expected [io_buf + 104]",
                            written_val
                        ),
                        Some(pc),
                        None,
                    ));
                }
                if doorbell_count != 0 {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!("duplicate/aliasing CQ1 doorbell write at 0x{pc:x}"),
                        Some(pc),
                        None,
                    ));
                }
                st.active_tx = ActiveTx::Poll {
                    tx_site,
                    tx_id,
                    domain,
                    doorbell_count: 1,
                };
                *tracker.poll_instance_domains.entry(tx_id).or_insert(0) |= domain;
                tracker.verified_poll_sites.insert(tx_site);
                return Ok(());
            }

            Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNAUTHORIZED_MMIO,
                format!(
                    "unauthorized runtime BAR0 MMIO write at 0x{pc:x} (stride_mult={stride_mult}, byte_off=0x{byte_off:x})"
                ),
                Some(pc),
                None,
            ))
        }
        _ => Err(BridgeAuditError::with_addrs(
            E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
            format!(
                "unclassified/forbidden runtime memory write at 0x{pc:x} targeting {:?}",
                addr_sym
            ),
            Some(pc),
            None,
        )),
    }
}

fn eval_runtime_load(
    addr_sym: SymVal,
    width: u8,
    sign_extend: bool,
    st: &RuntimeState,
    spec: &ComposedNvmeBridgeSpec,
    pc: u64,
) -> Result<SymVal, BridgeAuditError> {
    match addr_sym {
        SymVal::NvmeBar0Ptr {
            stride_mult,
            byte_off,
        } => Err(BridgeAuditError::with_addrs(
            E_BRIDGE_UNAUTHORIZED_MMIO,
            format!(
                "unauthorized runtime BAR0 MMIO read at 0x{pc:x} (stride_mult={stride_mult}, byte_off=0x{byte_off:x})"
            ),
            Some(pc),
            None,
        )),
        SymVal::StackPtr(off) => {
            if width == 8 && !sign_extend {
                Ok(st.stack_slots.get(&off).copied().unwrap_or(SymVal::Unknown))
            } else {
                Ok(SymVal::Unknown)
            }
        }
        SymVal::PollCqeSrcPtr { obs_id, byte_off } if width == 8 && !sign_extend => {
            match byte_off {
                0 => Ok(SymVal::PollCqeWord0(obs_id)),
                8 => Ok(SymVal::PollCqeWord1(obs_id)),
                _ => Ok(SymVal::Unknown),
            }
        }
        SymVal::Const(addr) => {
            if width == 8
                && !sign_extend
                && addr == spec.bridge_state_range.start + spec.state_off_nvme_bar0
            {
                return Ok(SymVal::NvmeBar0Ptr {
                    stride_mult: 0,
                    byte_off: 0,
                });
            }
            if width == 8
                && !sign_extend
                && addr == spec.bridge_state_range.start + spec.state_off_nvme_db_stride
            {
                return Ok(SymVal::NvmeDbStrideScaled(1));
            }
            if (width == 4 || width == 8)
                && !sign_extend
                && addr == spec.os_world_vaddr + NVME_CQ_HEAD_OFFSET
            {
                if st.cqe_ingress != CqeIngressState::None {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!(
                            "re-reading cq_head at 0x{pc:x} while prior CQE ingress copy {:?} is unconsumed",
                            st.cqe_ingress
                        ),
                        Some(pc),
                        Some(addr),
                    ));
                }
                return Ok(SymVal::PollCqHead(pc));
            }
            if (width == 4 || width == 8)
                && !sign_extend
                && addr == spec.io_buf_vaddr + IO_BUF_SUBMIT_NEW_TAIL_OFFSET
            {
                // MUST ONLY load `new_tail = [io_buf + 112]` strictly AFTER `rax == 0` status check!
                if let ActiveTx::Submit {
                    tx_site: _,
                    tx_id,
                    domain,
                    sqe_copied: _,
                    doorbell_count: _,
                } = st.active_tx
                {
                    if st.io_buf_fresh_from == Some(TxTag::Submit(tx_id)) {
                        if domain == SUB_ZERO {
                            return Ok(SymVal::SubmitNewTail(tx_id));
                        }
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_SUBMIT_TX_VIOLATION,
                            format!(
                                "SUBMIT transaction loads new_tail [io_buf + 112] at 0x{pc:x} before proving exact rax == 0 (domain=0x{domain:02x})"
                            ),
                            Some(pc),
                            Some(addr),
                        ));
                    }
                }
                return Ok(SymVal::Unknown);
            }
            if (width == 4 || width == 8)
                && !sign_extend
                && addr == spec.io_buf_vaddr + IO_BUF_POLL_NEW_HEAD_OFFSET
            {
                if let ActiveTx::Poll {
                    tx_site: _,
                    tx_id,
                    domain: _,
                    doorbell_count: _,
                } = st.active_tx
                {
                    if st.io_buf_fresh_from == Some(TxTag::Poll(tx_id)) {
                        return Ok(SymVal::PollNewHead(tx_id));
                    }
                }
                return Ok(SymVal::Unknown);
            }
            Ok(SymVal::Unknown)
        }
        _ => Ok(SymVal::Unknown),
    }
}

type RuntimeStateKey = (Vec<u64>, u64, ActiveTx, CqeIngressState);

fn audit_runtime_semantics(
    env: &RuntimeAuditEnv<'_>,
) -> Result<RuntimeAuditOutcome, BridgeAuditError> {
    let mut states: BTreeMap<RuntimeStateKey, RuntimeState> = BTreeMap::new();
    let mut queue: VecDeque<RuntimeStateKey> = VecDeque::new();

    let entry_st = RuntimeState::entry(env.runtime_entry_rbp);
    let start_key: RuntimeStateKey = (
        Vec::new(),
        env.spec.runtime_loop_entry_vaddr,
        entry_st.active_tx,
        entry_st.cqe_ingress,
    );
    states.insert(start_key.clone(), entry_st);
    queue.push_back(start_key);

    let mut tracker = RuntimeTxTracker {
        seen_submit_instances: BTreeSet::new(),
        verified_submit_instances: BTreeSet::new(),
        verified_submit_sites: BTreeSet::new(),
        seen_poll_instances: BTreeSet::new(),
        poll_instance_domains: BTreeMap::new(),
        verified_poll_sites: BTreeSet::new(),
    };

    let push_state = |states: &mut BTreeMap<RuntimeStateKey, RuntimeState>,
                      queue: &mut VecDeque<RuntimeStateKey>,
                      call_stack: Vec<u64>,
                      succ_pc: u64,
                      st: RuntimeState| {
        let key: RuntimeStateKey = (call_stack, succ_pc, st.active_tx, st.cqe_ingress);
        if let Some(existing) = states.get_mut(&key) {
            if existing.join_from(&st) {
                queue.push_back(key);
            }
        } else {
            states.insert(key.clone(), st);
            queue.push_back(key);
        }
    };

    let push_intra_edge = |states: &mut BTreeMap<RuntimeStateKey, RuntimeState>,
                           queue: &mut VecDeque<RuntimeStateKey>,
                           from_pc: u64,
                           call_stack: Vec<u64>,
                           succ_pc: u64,
                           mut st: RuntimeState|
     -> Result<(), BridgeAuditError> {
        if env.back_edges.contains(&(from_pc, succ_pc)) {
            verify_active_tx_discharged(st.active_tx, st.cqe_ingress, from_pc, false)?;
            scrub_tx_tokens(&mut st);
        }
        push_state(states, queue, call_stack, succ_pc, st);
        Ok(())
    };

    let mut steps = 0usize;
    let mut tx_exec_epoch: u64 = 0;
    const MAX_ABSTRACT_STEPS: usize = 200_000;

    while let Some(cur_key) = queue.pop_front() {
        steps += 1;
        let (call_stack, pc, _, _) = cur_key.clone();
        if steps > MAX_ABSTRACT_STEPS {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                "runtime abstract interpreter exceeded step budget without converging",
                Some(pc),
                None,
            ));
        }

        let mut st = states[&cur_key].clone();
        let insn = env.insns[&pc];
        let next = insn.next_vaddr();

        if is_privileged_boot_op(insn.op) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME,
                format!(
                    "privileged boot instruction {:?} reachable in runtime at 0x{pc:x}",
                    insn.op
                ),
                Some(pc),
                None,
            ));
        }
        if insn.op == DetailedOp::Std {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                format!("forbidden STD (DF=1) in runtime at 0x{pc:x}"),
                Some(pc),
                None,
            ));
        }

        match insn.op {
            DetailedOp::Nop | DetailedOp::Cli | DetailedOp::Cld | DetailedOp::Fence => {
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::Hlt => {
                verify_active_tx_discharged(st.active_tx, st.cqe_ingress, pc, false)?;
            }
            DetailedOp::Ret => {
                verify_active_tx_discharged(st.active_tx, st.cqe_ingress, pc, false)?;
                let mut parent_stack = call_stack;
                let Some(ret_pc) = parent_stack.pop() else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNSAFE_HELPER_RET,
                        format!("runtime executed ret with empty call stack at 0x{pc:x}"),
                        Some(pc),
                        None,
                    ));
                };
                let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNSAFE_HELPER_RET,
                        format!("runtime executed ret with untracked rsp at 0x{pc:x}"),
                        Some(pc),
                        None,
                    ));
                };
                if st.stack_slots.get(&d) != Some(&SymVal::SavedRetAddr) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNSAFE_HELPER_RET,
                        format!(
                            "runtime ret at 0x{pc:x} does not pop verified SavedRetAddr at stack offset {d}"
                        ),
                        Some(pc),
                        None,
                    ));
                }
                st.stack_slots.remove(&d);
                st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(d + 8);
                // Scrub ALL per-execution status/CQE tokens on helper return so saved status
                // can NEVER leak into a caller or later transaction!
                scrub_tx_tokens(&mut st);
                push_state(&mut states, &mut queue, parent_stack, ret_pc, st);
            }
            DetailedOp::JmpRel { target } => {
                push_intra_edge(&mut states, &mut queue, pc, call_stack, target, st)?;
            }
            DetailedOp::CallRel32 { target } => {
                if target == env.spec.os_step_vaddr {
                    // Application root `call os_step(os_world, io_buf, event)`!
                    if st.regs[usize::from(REG_RDI)] != SymVal::Const(env.spec.os_world_vaddr)
                        || st.regs[usize::from(REG_RSI)] != SymVal::Const(env.spec.io_buf_vaddr)
                    {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_SUBMIT_TX_VIOLATION,
                            format!(
                                "call os_step at 0x{pc:x} does not pass exact (rdi=os_world, rsi=io_buf)"
                            ),
                            Some(pc),
                            Some(target),
                        ));
                    }
                    // Verify System V 16-byte pre-call rsp alignment, stack headroom above guard page,
                    // and strict disjointness of active+root stack frame from world/io/DMA!
                    verify_root_call_stack_preconditions(&st, env.spec, pc, target)?;

                    let event_val = st.regs[usize::from(REG_RDX)];
                    let sub_op_val = st.io_buf_word24;
                    let SymVal::Const(event_code) = event_val else {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_SUBMIT_TX_VIOLATION,
                            format!(
                                "call os_step at 0x{pc:x} has unknown/unproven event register rdx={event_val:?}"
                            ),
                            Some(pc),
                            Some(target),
                        ));
                    };
                    if !matches!(event_code, 0..=4) {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_SUBMIT_TX_VIOLATION,
                            format!(
                                "call os_step at 0x{pc:x} has out-of-range event code rdx={event_code} (allowed 0..=4)"
                            ),
                            Some(pc),
                            Some(target),
                        ));
                    }
                    let is_poll_call = event_code == 3 && sub_op_val == SymVal::Const(2);

                    // Every prior transaction MUST have been completely discharged on this path
                    // before entering a new `call os_step`!
                    verify_active_tx_discharged(st.active_tx, st.cqe_ingress, pc, is_poll_call)?;

                    tx_exec_epoch = tx_exec_epoch.checked_add(1).ok_or_else(|| {
                        BridgeAuditError::with_addrs(
                            E_BRIDGE_SUBMIT_TX_VIOLATION,
                            format!("call os_step at 0x{pc:x} exhausted monotonic tx_epoch"),
                            Some(pc),
                            Some(target),
                        )
                    })?;
                    let tx_id = compute_tx_instance_id(&call_stack, pc, tx_exec_epoch);
                    let (ret_sym, new_tx, fresh_tag) = match (event_code, sub_op_val) {
                        (3, SymVal::Const(1)) => {
                            verify_submit_dma_prp1_containment(&st, env.spec, pc, target)?;
                            tracker.seen_submit_instances.insert((tx_id, pc));
                            (
                                SymVal::SubmitStatus(tx_id),
                                ActiveTx::Submit {
                                    tx_site: pc,
                                    tx_id,
                                    domain: SUB_ALL,
                                    sqe_copied: false,
                                    doorbell_count: 0,
                                },
                                Some(TxTag::Submit(tx_id)),
                            )
                        }
                        (3, SymVal::Const(2)) => {
                            if !matches!(st.cqe_ingress, CqeIngressState::Ready { obs_id: _ }) {
                                return Err(BridgeAuditError::with_addrs(
                                    E_BRIDGE_POLL_TX_VIOLATION,
                                    format!(
                                        "CQ1 POLL call os_step at 0x{pc:x} missing bound 16-byte CQE ingress copy (state={:?})",
                                        st.cqe_ingress
                                    ),
                                    Some(pc),
                                    Some(target),
                                ));
                            }
                            tracker.seen_poll_instances.insert((tx_id, pc));
                            (
                                SymVal::PollStatus(tx_id),
                                ActiveTx::Poll {
                                    tx_site: pc,
                                    tx_id,
                                    domain: POLL_ALL,
                                    doorbell_count: 0,
                                },
                                Some(TxTag::Poll(tx_id)),
                            )
                        }
                        (3, SymVal::Const(0)) => {
                            // NVMe queue init (sub_op=0) or non-submit/non-poll control op.
                            (SymVal::Unknown, ActiveTx::None, None)
                        }
                        (3, other) => {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_SUBMIT_TX_VIOLATION,
                                format!(
                                    "NVMe event=3 call os_step at 0x{pc:x} has unclassified io_buf[24] sub_op={other:?}"
                                ),
                                Some(pc),
                                Some(target),
                            ));
                        }
                        (0 | 1 | 2 | 4, _) => (SymVal::Unknown, ActiveTx::None, None),
                        _ => unreachable!(),
                    };

                    // Scrub ALL prior tx/CQE tokens across EVERY register AND EVERY stack slot
                    // before issuing the fresh execution token for THIS call!
                    scrub_tx_tokens(&mut st);

                    // System V ABI: clobber caller-saved regs, preserve callee-saved regs.
                    for r in [REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RDI, 8, 9, 10, 11] {
                        st.regs[usize::from(r)] = SymVal::Unknown;
                    }
                    st.dx_port = None;
                    st.regs[usize::from(REG_RAX)] = ret_sym;
                    st.flags = FlagsKind::None;
                    st.io_buf_word24 = SymVal::Unknown;
                    st.io_buf_word32 = SymVal::Unknown;
                    st.io_buf_word56 = SymVal::Unknown;
                    st.io_buf_word64 = SymVal::Unknown;
                    st.io_buf_fresh_from = fresh_tag;
                    st.cqe_ingress = CqeIngressState::None;
                    st.active_tx = new_tx;
                    push_state(&mut states, &mut queue, call_stack, next, st);
                } else {
                    // Internal audited non-recursive helper call.
                    if st.cqe_ingress != CqeIngressState::None {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_POLL_TX_VIOLATION,
                            format!(
                                "intervening helper call to 0x{target:x} at 0x{pc:x} while CQE ingress copy {:?} is pending POLL",
                                st.cqe_ingress
                            ),
                            Some(pc),
                            Some(target),
                        ));
                    }
                    let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!("internal helper call at 0x{pc:x} with untracked rsp"),
                            Some(pc),
                            Some(target),
                        ));
                    };
                    let new_d = d - 8;
                    classify_and_apply_runtime_store(
                        SymVal::StackPtr(new_d),
                        SymVal::SavedRetAddr,
                        8,
                        &mut st,
                        env.spec,
                        &mut tracker,
                        pc,
                    )?;
                    let mut callee_stack = call_stack;
                    callee_stack.push(next);
                    st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(new_d);
                    st.flags = FlagsKind::None;
                    push_state(&mut states, &mut queue, callee_stack, target, st);
                }
            }
            DetailedOp::Jcc { cond, target } => {
                let mut taken_st = st.clone();
                let mut fall_st = st;
                let mut taken_live = true;
                let mut fall_live = true;

                match (taken_st.flags, taken_st.active_tx) {
                    (
                        FlagsKind::TestSubmit { tx_id: ftx, width },
                        ActiveTx::Submit {
                            tx_site,
                            tx_id,
                            domain,
                            sqe_copied,
                            doorbell_count,
                        },
                    ) if ftx == tx_id => {
                        let (td, fd) = eval_jcc_on_test_submit(cond, width, domain);
                        taken_live = td != 0;
                        fall_live = fd != 0;
                        taken_st.active_tx = ActiveTx::Submit {
                            tx_site,
                            tx_id,
                            domain: td,
                            sqe_copied,
                            doorbell_count,
                        };
                        fall_st.active_tx = ActiveTx::Submit {
                            tx_site,
                            tx_id,
                            domain: fd,
                            sqe_copied,
                            doorbell_count,
                        };
                    }
                    (
                        FlagsKind::CmpSubmit {
                            tx_id: ftx,
                            imm,
                            width,
                        },
                        ActiveTx::Submit {
                            tx_site,
                            tx_id,
                            domain,
                            sqe_copied,
                            doorbell_count,
                        },
                    ) if ftx == tx_id => {
                        let (td, fd) = eval_jcc_on_cmp_submit(cond, imm, width, domain);
                        taken_live = td != 0;
                        fall_live = fd != 0;
                        taken_st.active_tx = ActiveTx::Submit {
                            tx_site,
                            tx_id,
                            domain: td,
                            sqe_copied,
                            doorbell_count,
                        };
                        fall_st.active_tx = ActiveTx::Submit {
                            tx_site,
                            tx_id,
                            domain: fd,
                            sqe_copied,
                            doorbell_count,
                        };
                    }
                    (
                        FlagsKind::TestPoll { tx_id: ftx, width },
                        ActiveTx::Poll {
                            tx_site,
                            tx_id,
                            domain,
                            doorbell_count,
                        },
                    ) if ftx == tx_id => {
                        let (td, fd) = eval_jcc_on_test_poll(cond, width, domain);
                        taken_live = td != 0;
                        fall_live = fd != 0;
                        taken_st.active_tx = ActiveTx::Poll {
                            tx_site,
                            tx_id,
                            domain: td,
                            doorbell_count,
                        };
                        fall_st.active_tx = ActiveTx::Poll {
                            tx_site,
                            tx_id,
                            domain: fd,
                            doorbell_count,
                        };
                    }
                    (
                        FlagsKind::CmpPoll {
                            tx_id: ftx,
                            imm,
                            width,
                        },
                        ActiveTx::Poll {
                            tx_site,
                            tx_id,
                            domain,
                            doorbell_count,
                        },
                    ) if ftx == tx_id => {
                        let (td, fd) = eval_jcc_on_cmp_poll(cond, imm, width, domain);
                        taken_live = td != 0;
                        fall_live = fd != 0;
                        taken_st.active_tx = ActiveTx::Poll {
                            tx_site,
                            tx_id,
                            domain: td,
                            doorbell_count,
                        };
                        fall_st.active_tx = ActiveTx::Poll {
                            tx_site,
                            tx_id,
                            domain: fd,
                            doorbell_count,
                        };
                    }
                    _ => {}
                }

                if taken_live {
                    push_intra_edge(&mut states, &mut queue, pc, call_stack.clone(), target, taken_st)?;
                }
                if fall_live {
                    push_intra_edge(&mut states, &mut queue, pc, call_stack, next, fall_st)?;
                }
            }
            DetailedOp::LoopRel8 { target } => {
                st.regs[usize::from(REG_RCX)] = SymVal::Unknown;
                push_intra_edge(&mut states, &mut queue, pc, call_stack.clone(), target, st.clone())?;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::MovRegImm {
                dst,
                imm,
                width,
                high8,
            } => {
                st.regs[usize::from(dst)] = if width == 8 {
                    SymVal::Const(imm)
                } else if width == 4 {
                    SymVal::Const(imm & 0xFFFF_FFFF)
                } else {
                    SymVal::Unknown
                };
                if dst == REG_RDX {
                    st.dx_port = match (width, high8) {
                        (8 | 4 | 2, _) => Some((imm & 0xFFFF) as u16),
                        (1, false) => st
                            .dx_port
                            .map(|dx| (dx & 0xFF00) | ((imm & 0xFF) as u16)),
                        (1, true) => st
                            .dx_port
                            .map(|dx| (dx & 0x00FF) | (((imm & 0xFF) as u16) << 8)),
                        _ => None,
                    };
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::MovRegReg { dst, src, width } => {
                let src_val = st.regs[usize::from(src)];
                st.regs[usize::from(dst)] = if width == 8 {
                    src_val
                } else if width == 4 {
                    match src_val {
                        SymVal::Const(c) => SymVal::Const(c & 0xFFFF_FFFF),
                        // Strictly 32-bit ring indices only; ALL 64-bit status/address/auth tokens
                        // MUST be invalidated on 32-bit narrowing!
                        SymVal::SubmitNewTail(tx) => SymVal::SubmitNewTail(tx),
                        SymVal::SubmitOldTailRaw(tx) => SymVal::SubmitOldTailRaw(tx),
                        SymVal::SubmitSlotScaled { tx_id, factor } => {
                            SymVal::SubmitSlotScaled { tx_id, factor }
                        }
                        SymVal::PollCqHead(obs_id) => SymVal::PollCqHead(obs_id),
                        SymVal::PollSlotScaled { obs_id, factor } => {
                            SymVal::PollSlotScaled { obs_id, factor }
                        }
                        SymVal::PollNewHead(tx) => SymVal::PollNewHead(tx),
                        _ => SymVal::Unknown,
                    }
                } else {
                    SymVal::Unknown
                };
                if dst == REG_RDX {
                    if src == REG_RDX && width >= 2 {
                        // `mov dx, dx` / `mov edx, edx` / `mov rdx, rdx` preserves low 16 bits.
                    } else if width >= 2 {
                        st.dx_port = match src_val {
                            SymVal::Const(c) => Some((c & 0xFFFF) as u16),
                            _ => None,
                        };
                    } else {
                        st.dx_port = None;
                    }
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::MovExtendRegReg {
                dst,
                src,
                dst_width,
                src_width,
                extend,
                src_high8,
            } => {
                let src_val = st.regs[usize::from(src)];
                let extended_const = match src_val {
                    SymVal::Const(c) => {
                        let raw = match (src_width, src_high8) {
                            (1, true) => (c >> 8) & 0xFF,
                            (1, false) => c & 0xFF,
                            (2, _) => c & 0xFFFF,
                            (4, _) => c & 0xFFFF_FFFF,
                            _ => c,
                        };
                        let ext = match extend {
                            ExtendKind::ZeroExtend => raw,
                            ExtendKind::SignExtend => match src_width {
                                1 => (raw as u8 as i8 as i64) as u64,
                                2 => (raw as u16 as i16 as i64) as u64,
                                4 => (raw as u32 as i32 as i64) as u64,
                                _ => raw,
                            },
                        };
                        Some(ext)
                    }
                    // NEVER treat narrowing or sign/zero-extending movzx/movsx as a full-64-bit
                    // status/address/auth token-preserving copy!
                    _ => None,
                };
                st.regs[usize::from(dst)] = match (dst_width, extended_const) {
                    (8, Some(v)) => SymVal::Const(v),
                    (4, Some(v)) => SymVal::Const(v & 0xFFFF_FFFF),
                    _ => SymVal::Unknown,
                };
                if dst == REG_RDX {
                    st.dx_port = extended_const.map(|v| (v & 0xFFFF) as u16);
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::Lea { dst, mem, width } => {
                st.regs[usize::from(dst)] = if width == 8 {
                    eval_mem_addr_sym(mem, next, &st.regs, env.spec)
                } else if width == 4 {
                    match eval_mem_addr_sym(mem, next, &st.regs, env.spec) {
                        SymVal::Const(c) => SymVal::Const(c & 0xFFFF_FFFF),
                        _ => SymVal::Unknown,
                    }
                } else {
                    SymVal::Unknown
                };
                if dst == REG_RDX {
                    sync_dx_port_from_reg(&mut st);
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::LoadMem {
                dst,
                mem,
                width,
                sign_extend,
            } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                st.regs[usize::from(dst)] =
                    eval_runtime_load(addr_sym, width, sign_extend, &st, env.spec, pc)?;
                if dst == REG_RDX {
                    sync_dx_port_from_reg(&mut st);
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::StoreMemReg { mem, src, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let val = st.regs[usize::from(src)];
                classify_and_apply_runtime_store(
                    addr_sym,
                    val,
                    width,
                    &mut st,
                    env.spec,
                    &mut tracker,
                    pc,
                )?;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::StoreMemImm { mem, imm, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let val = if width == 8 {
                    SymVal::Const(imm as u64)
                } else {
                    SymVal::Const((imm as u64) & ((1u64 << (u32::from(width) * 8)) - 1))
                };
                classify_and_apply_runtime_store(
                    addr_sym,
                    val,
                    width,
                    &mut st,
                    env.spec,
                    &mut tracker,
                    pc,
                )?;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::AluMemImm {
                op: _,
                mem,
                imm: _,
                width,
            }
            | DetailedOp::AluMemReg {
                op: _,
                mem,
                src: _,
                width,
            }
            | DetailedOp::IncDecMem { mem, width }
            | DetailedOp::UnaryMem { mem, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                classify_and_apply_runtime_store(
                    addr_sym,
                    SymVal::Unknown,
                    width,
                    &mut st,
                    env.spec,
                    &mut tracker,
                    pc,
                )?;
                st.flags = FlagsKind::None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::SetccMem { mem } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                classify_and_apply_runtime_store(
                    addr_sym,
                    SymVal::Unknown,
                    1,
                    &mut st,
                    env.spec,
                    &mut tracker,
                    pc,
                )?;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::XchgMemReg { mem, reg, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                classify_and_apply_runtime_store(
                    addr_sym,
                    SymVal::Unknown,
                    width,
                    &mut st,
                    env.spec,
                    &mut tracker,
                    pc,
                )?;
                st.regs[usize::from(reg)] = SymVal::Unknown;
                if reg == REG_RDX {
                    st.dx_port = None;
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::PushReg { src } => {
                let pushed = st.regs[usize::from(src)];
                let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                        format!("runtime push at 0x{pc:x} with untracked rsp"),
                        Some(pc),
                        None,
                    ));
                };
                let new_d = d - 8;
                classify_and_apply_runtime_store(
                    SymVal::StackPtr(new_d),
                    pushed,
                    8,
                    &mut st,
                    env.spec,
                    &mut tracker,
                    pc,
                )?;
                st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(new_d);
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::PushImm { imm } => {
                let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                        format!("runtime push imm at 0x{pc:x} with untracked rsp"),
                        Some(pc),
                        None,
                    ));
                };
                let new_d = d - 8;
                classify_and_apply_runtime_store(
                    SymVal::StackPtr(new_d),
                    SymVal::Const(imm as u64),
                    8,
                    &mut st,
                    env.spec,
                    &mut tracker,
                    pc,
                )?;
                st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(new_d);
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::PushMem { mem } => {
                let src_addr = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let val = eval_runtime_load(src_addr, 8, false, &st, env.spec, pc)?;
                let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                        format!("runtime push mem at 0x{pc:x} with untracked rsp"),
                        Some(pc),
                        None,
                    ));
                };
                let new_d = d - 8;
                classify_and_apply_runtime_store(
                    SymVal::StackPtr(new_d),
                    val,
                    8,
                    &mut st,
                    env.spec,
                    &mut tracker,
                    pc,
                )?;
                st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(new_d);
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::PopReg { dst } => {
                let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                        format!("runtime pop at 0x{pc:x} with untracked rsp"),
                        Some(pc),
                        None,
                    ));
                };
                let pop_end = d.saturating_add(8);
                for (&slot_off, &slot_val) in &st.stack_slots {
                    let slot_end = slot_off.saturating_add(8);
                    if d < slot_end && slot_off < pop_end && slot_val == SymVal::SavedRetAddr {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_UNSAFE_HELPER_RET,
                            format!(
                                "runtime pop at 0x{pc:x} pops saved return address slot [{slot_off}..{slot_end})"
                            ),
                            Some(pc),
                            None,
                        ));
                    }
                }
                let popped = st.stack_slots.remove(&d).unwrap_or(SymVal::Unknown);
                st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(d + 8);
                st.regs[usize::from(dst)] = popped;
                if dst == REG_RDX {
                    sync_dx_port_from_reg(&mut st);
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::RepMovs { width, rep } => {
                let rsi_v = st.regs[usize::from(REG_RSI)];
                let rdi_v = st.regs[usize::from(REG_RDI)];
                let rcx_v = st.regs[usize::from(REG_RCX)];

                // Case 1: Frozen exact 64-byte SUBMIT SQE copy (`rcx == 8; rep movsq`)!
                if width == 8 && rep && matches!(rdi_v, SymVal::SubmitSqeDstPtr(_)) {
                    let SymVal::SubmitSqeDstPtr(dst_tx) = rdi_v else {
                        unreachable!()
                    };
                    let ActiveTx::Submit {
                        tx_site,
                        tx_id,
                        domain,
                        sqe_copied,
                        doorbell_count,
                    } = st.active_tx
                    else {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_SUBMIT_TX_VIOLATION,
                            format!("SQE rep movsq at 0x{pc:x} outside active SUBMIT transaction"),
                            Some(pc),
                            None,
                        ));
                    };
                    if dst_tx != tx_id
                        || rsi_v != SymVal::SubmitSqeSrcPtr(tx_id)
                        || rcx_v != SymVal::Const(8)
                        || domain != SUB_ZERO
                        || sqe_copied
                        || doorbell_count != 0
                        || st.cqe_ingress != CqeIngressState::None
                    {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_SUBMIT_TX_VIOLATION,
                            format!(
                                "invalid SUBMIT SQE copy at 0x{pc:x}: rsi={rsi_v:?} rdi={rdi_v:?} rcx={rcx_v:?} domain=0x{domain:02x} sqe_copied={sqe_copied} doorbell_count={doorbell_count}"
                            ),
                            Some(pc),
                            None,
                        ));
                    }
                    st.active_tx = ActiveTx::Submit {
                        tx_site,
                        tx_id,
                        domain,
                        sqe_copied: true,
                        doorbell_count,
                    };
                    st.regs[usize::from(REG_RCX)] = SymVal::Const(0);
                    st.regs[usize::from(REG_RSI)] = SymVal::Unknown;
                    st.regs[usize::from(REG_RDI)] = SymVal::Unknown;
                    push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
                }
                // Case 2: Frozen exact 16-byte CQ1 POLL CQE ingress copy (`rcx == 2; rep movsq` OR `movsq; movsq`)!
                else if let (
                    8,
                    SymVal::PollCqeSrcPtr {
                        obs_id: src_obs,
                        byte_off: src_off,
                    },
                    SymVal::PollCqeDstPtr {
                        obs_id: dst_obs,
                        byte_off: dst_off,
                    },
                ) = (width, rsi_v, rdi_v)
                {
                    if src_obs != dst_obs {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_POLL_TX_VIOLATION,
                            format!(
                                "mismatched CQE ingress src/dst cq_head observations at 0x{pc:x} (src=0x{src_obs:x}, dst=0x{dst_obs:x})"
                            ),
                            Some(pc),
                            None,
                        ));
                    }
                    if rep && src_off == 0 && dst_off == 0 && rcx_v == SymVal::Const(2) {
                        apply_cqe_ingress_copy(&mut st, src_obs, 0b11, pc)?;
                        st.regs[usize::from(REG_RCX)] = SymVal::Const(0);
                        st.regs[usize::from(REG_RSI)] = SymVal::PollCqeSrcPtr {
                            obs_id: src_obs,
                            byte_off: 16,
                        };
                        st.regs[usize::from(REG_RDI)] = SymVal::PollCqeDstPtr {
                            obs_id: dst_obs,
                            byte_off: 16,
                        };
                        push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
                    } else if !rep && src_off == 0 && dst_off == 0 {
                        apply_cqe_ingress_copy(&mut st, src_obs, 0b01, pc)?;
                        st.regs[usize::from(REG_RSI)] = SymVal::PollCqeSrcPtr {
                            obs_id: src_obs,
                            byte_off: 8,
                        };
                        st.regs[usize::from(REG_RDI)] = SymVal::PollCqeDstPtr {
                            obs_id: dst_obs,
                            byte_off: 8,
                        };
                        push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
                    } else if !rep && src_off == 8 && dst_off == 8 {
                        apply_cqe_ingress_copy(&mut st, src_obs, 0b10, pc)?;
                        st.regs[usize::from(REG_RSI)] = SymVal::PollCqeSrcPtr {
                            obs_id: src_obs,
                            byte_off: 16,
                        };
                        st.regs[usize::from(REG_RDI)] = SymVal::PollCqeDstPtr {
                            obs_id: dst_obs,
                            byte_off: 16,
                        };
                        push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
                    } else {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_POLL_TX_VIOLATION,
                            format!(
                                "invalid/duplicate CQE ingress movsq at 0x{pc:x} (rep={rep}, src_off={src_off}, dst_off={dst_off}, rcx={rcx_v:?})"
                            ),
                            Some(pc),
                            None,
                        ));
                    }
                }
                // Case 3: Bounded copy strictly inside approved writable io_buf or runtime_dma_ranges!
                else if let SymVal::Const(dst_addr) = rdi_v {
                    let count = if rep {
                        match rcx_v {
                            SymVal::Const(c) if c > 0 => c,
                            _ => {
                                return Err(BridgeAuditError::with_addrs(
                                    E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                                    format!(
                                        "runtime rep movs at 0x{pc:x} has non-constant/zero rcx={rcx_v:?}"
                                    ),
                                    Some(pc),
                                    Some(dst_addr),
                                ));
                            }
                        }
                    } else {
                        1
                    };
                    let total_bytes = count.checked_mul(u64::from(width)).ok_or_else(|| {
                        BridgeAuditError::with_addrs(
                            E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                            format!("runtime rep movs length overflow at 0x{pc:x}"),
                            Some(pc),
                            Some(dst_addr),
                        )
                    })?;
                    let io_range = VaddrRange::new(env.spec.io_buf_vaddr, env.spec.io_buf_len);
                    let in_io = range_contains_span(io_range, dst_addr, total_bytes);
                    let in_dma = env
                        .spec
                        .runtime_dma_ranges
                        .iter()
                        .any(|r| range_contains_span(*r, dst_addr, total_bytes));
                    if !in_io && !in_dma {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                            format!(
                                "forbidden runtime rep movs at 0x{pc:x} writing [0x{dst_addr:x}..+0x{total_bytes:x})"
                            ),
                            Some(pc),
                            Some(dst_addr),
                        ));
                    }
                    if !in_io && st.cqe_ingress != CqeIngressState::None {
                        return Err(BridgeAuditError::with_addrs(
                            E_BRIDGE_POLL_TX_VIOLATION,
                            format!(
                                "intervening DMA rep movs at 0x{pc:x} while CQE ingress copy {:?} is pending POLL",
                                st.cqe_ingress
                            ),
                            Some(pc),
                            Some(dst_addr),
                        ));
                    }
                    if in_io {
                        let rel = dst_addr - env.spec.io_buf_vaddr;
                        if spans_overlap(rel, total_bytes, IO_BUF_SUB_OP_OFFSET, 8) {
                            st.io_buf_word24 = SymVal::Unknown;
                        }
                        if spans_overlap(rel, total_bytes, IO_BUF_OPCODE_OFFSET, 8) {
                            st.io_buf_word32 = SymVal::Unknown;
                        }
                        if spans_overlap(rel, total_bytes, IO_BUF_NLB_OFFSET, 8) {
                            st.io_buf_word56 = SymVal::Unknown;
                        }
                        if spans_overlap(rel, total_bytes, IO_BUF_PRP1_OFFSET, 8) {
                            st.io_buf_word64 = SymVal::Unknown;
                        }
                        if spans_overlap(rel, total_bytes, IO_BUF_POLL_NEW_HEAD_OFFSET, 16) {
                            st.io_buf_fresh_from = None;
                        }
                    }
                    if rep {
                        st.regs[usize::from(REG_RCX)] = SymVal::Const(0);
                    }
                    st.regs[usize::from(REG_RSI)] = SymVal::Unknown;
                    st.regs[usize::from(REG_RDI)] = SymVal::Const(dst_addr.wrapping_add(total_bytes));
                    push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
                } else {
                    let err_code = if matches!(
                        st.active_tx,
                        ActiveTx::Submit {
                            tx_site: _,
                            tx_id: _,
                            domain: _,
                            sqe_copied: _,
                            doorbell_count: _
                        }
                    ) && matches!(rsi_v, SymVal::SubmitSqeSrcPtr(_))
                    {
                        E_BRIDGE_SUBMIT_TX_VIOLATION
                    } else if matches!(
                        rdi_v,
                        SymVal::PollCqeDstPtr {
                            obs_id: _,
                            byte_off: _
                        }
                    ) {
                        E_BRIDGE_POLL_TX_VIOLATION
                    } else {
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE
                    };
                    return Err(BridgeAuditError::with_addrs(
                        err_code,
                        format!(
                            "forbidden/unchecked runtime movs at 0x{pc:x}: rsi={rsi_v:?} rdi={rdi_v:?} rcx={rcx_v:?} width={width} rep={rep}"
                        ),
                        Some(pc),
                        None,
                    ));
                }
            }
            DetailedOp::RepStos { width, rep } => {
                let rdi_v = st.regs[usize::from(REG_RDI)];
                let rcx_v = st.regs[usize::from(REG_RCX)];
                let SymVal::Const(dst_addr) = rdi_v else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                        format!(
                            "forbidden runtime rep stos at 0x{pc:x} with non-constant rdi={rdi_v:?}"
                        ),
                        Some(pc),
                        None,
                    ));
                };
                let count = if rep {
                    match rcx_v {
                        SymVal::Const(c) if c > 0 => c,
                        _ => {
                            return Err(BridgeAuditError::with_addrs(
                                E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                                format!(
                                    "forbidden runtime rep stos at 0x{pc:x} with non-constant rcx={rcx_v:?}"
                                ),
                                Some(pc),
                                Some(dst_addr),
                            ));
                        }
                    }
                } else {
                    1
                };
                let total_bytes = count.checked_mul(u64::from(width)).ok_or_else(|| {
                    BridgeAuditError::with_addrs(
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                        format!("runtime rep stos length overflow at 0x{pc:x}"),
                        Some(pc),
                        Some(dst_addr),
                    )
                })?;
                let io_range = VaddrRange::new(env.spec.io_buf_vaddr, env.spec.io_buf_len);
                let in_io = range_contains_span(io_range, dst_addr, total_bytes);
                let in_dma = env
                    .spec
                    .runtime_dma_ranges
                    .iter()
                    .any(|r| range_contains_span(*r, dst_addr, total_bytes));
                if !in_io && !in_dma {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE,
                        format!(
                            "forbidden runtime rep stos at 0x{pc:x} writing [0x{dst_addr:x}..+0x{total_bytes:x})"
                        ),
                        Some(pc),
                        Some(dst_addr),
                    ));
                }
                if !in_io && st.cqe_ingress != CqeIngressState::None {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!(
                            "intervening DMA rep stos at 0x{pc:x} while CQE ingress copy {:?} is pending POLL",
                            st.cqe_ingress
                        ),
                        Some(pc),
                        Some(dst_addr),
                    ));
                }
                if in_io {
                    let rel = dst_addr - env.spec.io_buf_vaddr;
                    let is_zero_fill = st.regs[usize::from(REG_RAX)] == SymVal::Const(0);
                    let update_word = |slot: &mut SymVal, word_off: u64| {
                        if spans_overlap(rel, total_bytes, word_off, 8) {
                            // Mark an 8-byte mailbox word known-zero ONLY when `STOS`/`REP STOS*`
                            // with `RAX == 0` covers ALL 8 bytes `[word_off..word_off + 8)`.
                            // Any partial overlap MUST invalidate the full 64-bit word to `Unknown`!
                            if is_zero_fill && span_covers_word(rel, total_bytes, word_off) {
                                *slot = SymVal::Const(0);
                            } else {
                                *slot = SymVal::Unknown;
                            }
                        }
                    };
                    update_word(&mut st.io_buf_word24, IO_BUF_SUB_OP_OFFSET);
                    update_word(&mut st.io_buf_word32, IO_BUF_OPCODE_OFFSET);
                    update_word(&mut st.io_buf_word56, IO_BUF_NLB_OFFSET);
                    update_word(&mut st.io_buf_word64, IO_BUF_PRP1_OFFSET);
                    if spans_overlap(rel, total_bytes, IO_BUF_POLL_NEW_HEAD_OFFSET, 16) {
                        st.io_buf_fresh_from = None;
                    }
                }
                if rep {
                    st.regs[usize::from(REG_RCX)] = SymVal::Const(0);
                }
                st.regs[usize::from(REG_RDI)] = SymVal::Const(dst_addr.wrapping_add(total_bytes));
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::Lods { width: _, rep: _ } => {
                st.regs[usize::from(REG_RAX)] = SymVal::Unknown;
                st.regs[usize::from(REG_RSI)] = SymVal::Unknown;
                st.regs[usize::from(REG_RCX)] = SymVal::Unknown;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::AluRegImm {
                op,
                dst,
                imm,
                width,
                high8: _,
            } => {
                st.regs[usize::from(dst)] =
                    apply_alu_imm(op, st.regs[usize::from(dst)], imm, width, env.spec);
                if dst == REG_RDX {
                    if width >= 4 {
                        sync_dx_port_from_reg(&mut st);
                    } else {
                        st.dx_port = None;
                    }
                }
                st.flags = FlagsKind::None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::AluRegReg {
                op,
                dst,
                src,
                width,
            } => {
                st.regs[usize::from(dst)] = apply_alu_reg(
                    op,
                    st.regs[usize::from(dst)],
                    st.regs[usize::from(src)],
                    dst == src,
                    width,
                    env.spec,
                );
                if dst == REG_RDX {
                    if width >= 4 {
                        sync_dx_port_from_reg(&mut st);
                    } else {
                        st.dx_port = None;
                    }
                }
                st.flags = FlagsKind::None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::AluRegMem {
                op,
                dst,
                mem,
                width,
            } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let rhs = eval_runtime_load(addr_sym, width, false, &st, env.spec, pc)?;
                st.regs[usize::from(dst)] = apply_alu_reg(
                    op,
                    st.regs[usize::from(dst)],
                    rhs,
                    false,
                    width,
                    env.spec,
                );
                if dst == REG_RDX {
                    if width >= 4 {
                        sync_dx_port_from_reg(&mut st);
                    } else {
                        st.dx_port = None;
                    }
                }
                st.flags = FlagsKind::None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::IncDecReg { dst, delta, width } => {
                let op = if delta >= 0 { AluOp::Add } else { AluOp::Sub };
                st.regs[usize::from(dst)] =
                    apply_alu_imm(op, st.regs[usize::from(dst)], delta.abs(), width, env.spec);
                if dst == REG_RDX {
                    if width >= 4 {
                        sync_dx_port_from_reg(&mut st);
                    } else {
                        st.dx_port = None;
                    }
                }
                st.flags = FlagsKind::None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::UnaryReg { dst } => {
                st.regs[usize::from(dst)] = SymVal::Unknown;
                if dst == REG_RDX {
                    st.dx_port = None;
                }
                st.flags = FlagsKind::None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::MulDiv => {
                st.regs[usize::from(REG_RAX)] = SymVal::Unknown;
                st.regs[usize::from(REG_RDX)] = SymVal::Unknown;
                st.dx_port = None;
                st.flags = FlagsKind::None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::CmpTestRegReg {
                is_test,
                a,
                b,
                width,
            } => {
                let va = st.regs[usize::from(a)];
                let vb = st.regs[usize::from(b)];
                st.flags = if is_test && a == b {
                    match va {
                        SymVal::SubmitStatus(tx_id) => FlagsKind::TestSubmit { tx_id, width },
                        SymVal::PollStatus(tx_id) => FlagsKind::TestPoll { tx_id, width },
                        _ => FlagsKind::None,
                    }
                } else if !is_test {
                    match (va, vb) {
                        (SymVal::SubmitStatus(tx_id), SymVal::Const(c)) => FlagsKind::CmpSubmit {
                            tx_id,
                            imm: c as i64,
                            width,
                        },
                        (SymVal::PollStatus(tx_id), SymVal::Const(c)) => FlagsKind::CmpPoll {
                            tx_id,
                            imm: c as i64,
                            width,
                        },
                        _ => FlagsKind::None,
                    }
                } else {
                    FlagsKind::None
                };
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::CmpTestRegImm {
                is_test,
                a,
                imm,
                width,
                high8,
            } => {
                let va = st.regs[usize::from(a)];
                st.flags = if !is_test && !high8 {
                    match va {
                        SymVal::SubmitStatus(tx_id) => FlagsKind::CmpSubmit { tx_id, imm, width },
                        SymVal::PollStatus(tx_id) => FlagsKind::CmpPoll { tx_id, imm, width },
                        _ => FlagsKind::None,
                    }
                } else {
                    FlagsKind::None
                };
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::CmpTestMem { mem } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let _ = eval_runtime_load(addr_sym, 8, false, &st, env.spec, pc)?;
                st.flags = FlagsKind::None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::CmovReg { dst } | DetailedOp::SetccReg { dst } => {
                st.regs[usize::from(dst)] = SymVal::Unknown;
                if dst == REG_RDX {
                    st.dx_port = None;
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::XchgRegReg {
                a,
                b,
                width,
                a_high8,
                b_high8,
            } => {
                if width == 8 && !a_high8 && !b_high8 {
                    st.regs.swap(usize::from(a), usize::from(b));
                    if a == REG_RDX || b == REG_RDX {
                        sync_dx_port_from_reg(&mut st);
                    }
                } else {
                    // Sub-64-bit register XCHG (8/16/32-bit, including high-byte AH..BH):
                    // NEVER swap full 64-bit symbolic tokens! Soundly invalidate BOTH registers.
                    st.regs[usize::from(a)] = SymVal::Unknown;
                    st.regs[usize::from(b)] = SymVal::Unknown;
                    if a == REG_RDX || b == REG_RDX {
                        st.dx_port = None;
                    }
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::Rdtsc => {
                st.regs[usize::from(REG_RAX)] = SymVal::Unknown;
                st.regs[usize::from(REG_RDX)] = SymVal::Unknown;
                st.dx_port = None;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::PortIn { port_imm, width } => {
                if st.cqe_ingress != CqeIngressState::None {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!(
                            "intervening port input at 0x{pc:x} while CQE ingress copy {:?} is pending POLL",
                            st.cqe_ingress
                        ),
                        Some(pc),
                        None,
                    ));
                }
                let Some(port) = port_imm.map(u16::from).or(st.dx_port) else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNAUTHORIZED_MMIO,
                        format!("runtime port input at 0x{pc:x} uses unknown/unproven DX port"),
                        Some(pc),
                        None,
                    ));
                };
                if !is_allowed_runtime_port_in(port, width) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNAUTHORIZED_MMIO,
                        format!(
                            "runtime port input at 0x{pc:x} targets non-allowlisted port 0x{port:04x} (width={width})"
                        ),
                        Some(pc),
                        Some(u64::from(port)),
                    ));
                }
                st.regs[usize::from(REG_RAX)] = SymVal::Unknown;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::PortOut { port_imm, width } => {
                if st.cqe_ingress != CqeIngressState::None {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_POLL_TX_VIOLATION,
                        format!(
                            "intervening port output at 0x{pc:x} while CQE ingress copy {:?} is pending POLL",
                            st.cqe_ingress
                        ),
                        Some(pc),
                        None,
                    ));
                }
                let Some(port) = port_imm.map(u16::from).or(st.dx_port) else {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNAUTHORIZED_MMIO,
                        format!("runtime port output at 0x{pc:x} uses unknown/unproven DX port"),
                        Some(pc),
                        None,
                    ));
                };
                if !is_allowed_runtime_port_out(port, width) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNAUTHORIZED_MMIO,
                        format!(
                            "runtime port output at 0x{pc:x} targets non-allowlisted port 0x{port:04x} (width={width})"
                        ),
                        Some(pc),
                        Some(u64::from(port)),
                    ));
                }
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
            }
            DetailedOp::Sti
            | DetailedOp::Std
            | DetailedOp::Iretq
            | DetailedOp::FarJmp32To64 {
                target: _,
                selector: _,
            }
            | DetailedOp::MovFromCr { cr: _, dst: _ }
            | DetailedOp::MovToCr { cr: _, src: _ }
            | DetailedOp::Rdmsr
            | DetailedOp::Wrmsr
            | DetailedOp::Lgdt { mem: _ }
            | DetailedOp::Lidt { mem: _ }
            | DetailedOp::Invlpg { mem: _ }
            | DetailedOp::MovSreg { src: _ } => unreachable!(),
        }
    }

    // Require at least one verified SUBMIT tx and at least one verified POLL tx, and EVERY seen
    // per-execution SUBMIT/POLL instance MUST satisfy its complete frozen transaction contract!
    if tracker.seen_submit_instances.is_empty() {
        return Err(BridgeAuditError::new(
            E_BRIDGE_SUBMIT_TX_VIOLATION,
            "runtime contains zero verified NVMe SUBMIT transactions",
        ));
    }
    for &(tx_id, tx_site) in &tracker.seen_submit_instances {
        if !tracker.verified_submit_instances.contains(&tx_id) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_SUBMIT_TX_VIOLATION,
                format!(
                    "NVMe SUBMIT call os_step at 0x{tx_site:x} (instance 0x{tx_id:x}) never completes exact rax==0 -> 64B SQE copy -> single SQ1 doorbell transaction"
                ),
                Some(tx_site),
                None,
            ));
        }
    }

    if tracker.seen_poll_instances.is_empty() {
        return Err(BridgeAuditError::new(
            E_BRIDGE_POLL_TX_VIOLATION,
            "runtime contains zero verified NVMe CQ1 POLL transactions",
        ));
    }
    for &(tx_id, tx_site) in &tracker.seen_poll_instances {
        let ack_domain = tracker.poll_instance_domains.get(&tx_id).copied().unwrap_or(0);
        if ack_domain != POLL_ACK_EXACT {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_POLL_TX_VIOLATION,
                format!(
                    "NVMe CQ1 POLL call os_step at 0x{tx_site:x} (instance 0x{tx_id:x}) rings CQ1 doorbell on status domain=0x{ack_domain:02x}, expected exact 0x{POLL_ACK_EXACT:02x} (BOTH rax==0 AND rax==-96 ONLY!)"
                ),
                Some(tx_site),
                None,
            ));
        }
    }

    Ok(RuntimeAuditOutcome {
        verified_submit_tx_count: tracker.verified_submit_sites.len(),
        verified_poll_tx_count: tracker.verified_poll_sites.len(),
    })
}

struct ComposedReceiptDigestInput<'a> {
    image_blake3: &'a [u8; 32],
    image_generation: u64,
    elf_e_entry: u64,
    derived_pm32_boot_range: VaddrRange,
    derived_mode64_entry_vaddr: u64,
    derived_cr3_pml4_vaddr: u64,
    derived_gdtr_vaddr: u64,
    derived_gdt_base_vaddr: u64,
    derived_idtr_vaddr: u64,
    derived_idt_base_vaddr: u64,
    derived_idt_vector_count: usize,
    derived_idt_handler_vaddrs: &'a [u64],
    boot_mmio_mapper_audited: bool,
    boot_region_unreachable_from_runtime: bool,
    runtime_loop_entry_vaddr: u64,
    os_step_vaddr: u64,
    bridge_rx_range: &'a RxRange,
    decoded_bridge_insns: usize,
    boot_insns: usize,
    runtime_insns: usize,
    idt_handler_insns: usize,
    verified_helper_count: usize,
    verified_submit_tx_count: usize,
    verified_poll_tx_count: usize,
    bridge_to_root_edges: usize,
    bridge_to_nonroot_subsystem_edges: usize,
    total_exec_mapped_bytes: u64,
    total_exec_memsz_bytes: u64,
    total_exec_filesz_bytes: u64,
    proven_body_bytes: u64,
    unverified_rx_bytes: u64,
    hardware_assumptions: &'a [HardwareAssumptionEntry],
}

fn compute_composed_nvme_receipt_blake3(inp: ComposedReceiptDigestInput<'_>) -> [u8; 32] {
    let ComposedReceiptDigestInput {
        image_blake3,
        image_generation,
        elf_e_entry,
        derived_pm32_boot_range,
        derived_mode64_entry_vaddr,
        derived_cr3_pml4_vaddr,
        derived_gdtr_vaddr,
        derived_gdt_base_vaddr,
        derived_idtr_vaddr,
        derived_idt_base_vaddr,
        derived_idt_vector_count,
        derived_idt_handler_vaddrs,
        boot_mmio_mapper_audited,
        boot_region_unreachable_from_runtime,
        runtime_loop_entry_vaddr,
        os_step_vaddr,
        bridge_rx_range,
        decoded_bridge_insns,
        boot_insns,
        runtime_insns,
        idt_handler_insns,
        verified_helper_count,
        verified_submit_tx_count,
        verified_poll_tx_count,
        bridge_to_root_edges,
        bridge_to_nonroot_subsystem_edges,
        total_exec_mapped_bytes,
        total_exec_memsz_bytes,
        total_exec_filesz_bytes,
        proven_body_bytes,
        unverified_rx_bytes,
        hardware_assumptions,
    } = inp;

    let mut h = blake3::Hasher::new();
    h.update(COMPOSED_NVME_BRIDGE_RECEIPT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(image_blake3);
    h.update(&image_generation.to_le_bytes());
    h.update(&elf_e_entry.to_le_bytes());
    h.update(&derived_pm32_boot_range.start.to_le_bytes());
    h.update(&derived_pm32_boot_range.len.to_le_bytes());
    h.update(&derived_mode64_entry_vaddr.to_le_bytes());
    h.update(&derived_cr3_pml4_vaddr.to_le_bytes());
    h.update(&derived_gdtr_vaddr.to_le_bytes());
    h.update(&derived_gdt_base_vaddr.to_le_bytes());
    h.update(&derived_idtr_vaddr.to_le_bytes());
    h.update(&derived_idt_base_vaddr.to_le_bytes());
    h.update(&(derived_idt_vector_count as u64).to_le_bytes());
    h.update(&(derived_idt_handler_vaddrs.len() as u64).to_le_bytes());
    for &v in derived_idt_handler_vaddrs {
        h.update(&v.to_le_bytes());
    }
    h.update(&[u8::from(boot_mmio_mapper_audited)]);
    h.update(&[u8::from(boot_region_unreachable_from_runtime)]);
    h.update(&runtime_loop_entry_vaddr.to_le_bytes());
    h.update(&os_step_vaddr.to_le_bytes());
    h.update(&bridge_rx_range.vaddr().to_le_bytes());
    h.update(&bridge_rx_range.len().to_le_bytes());
    h.update(&bridge_rx_range.file_offset().to_le_bytes());
    h.update(&bridge_rx_range.range_blake3());
    h.update(&(decoded_bridge_insns as u64).to_le_bytes());
    h.update(&(boot_insns as u64).to_le_bytes());
    h.update(&(runtime_insns as u64).to_le_bytes());
    h.update(&(idt_handler_insns as u64).to_le_bytes());
    h.update(&(verified_helper_count as u64).to_le_bytes());
    h.update(&(verified_submit_tx_count as u64).to_le_bytes());
    h.update(&(verified_poll_tx_count as u64).to_le_bytes());
    h.update(&(bridge_to_root_edges as u64).to_le_bytes());
    h.update(&(bridge_to_nonroot_subsystem_edges as u64).to_le_bytes());
    h.update(&total_exec_mapped_bytes.to_le_bytes());
    h.update(&total_exec_memsz_bytes.to_le_bytes());
    h.update(&total_exec_filesz_bytes.to_le_bytes());
    h.update(&proven_body_bytes.to_le_bytes());
    h.update(&unverified_rx_bytes.to_le_bytes());
    h.update(&(hardware_assumptions.len() as u64).to_le_bytes());
    for entry in hardware_assumptions {
        let HardwareAssumptionEntry {
            id,
            category,
            statement,
        } = entry;
        h.update(&(id.len() as u64).to_le_bytes());
        h.update(id.as_bytes());
        h.update(&[0u8]);
        h.update(&(category.len() as u64).to_le_bytes());
        h.update(category.as_bytes());
        h.update(&[0u8]);
        h.update(&(statement.len() as u64).to_le_bytes());
        h.update(statement.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

/// Strict Step 2 composed NVMe hardware-bridge auditor operating directly on an already-ingested
/// immutable [`LoaderImage<StaticPvh>`] (preserving its exact single `image_generation()`!).
///
/// Independently verifies EVERY boot, paging/GDT/IDT, one-way boot-to-runtime barrier,
/// helper `ret` continuation, complete runtime write classification, and frozen NVMe SUBMIT /
/// CQ1 POLL transaction invariant directly from immutable final-ELF bytes — with **ZERO caller
/// hints** for PM32 boot bounds, CR3, GDTR, IDTR, or IDT handlers!
pub fn audit_composed_nvme_bridge_for_image(
    image: &LoaderImage<StaticPvh>,
    spec: &ComposedNvmeBridgeSpec,
) -> Result<ComposedNvmeBridgeReceipt, BridgeAuditError> {
    let ComposedNvmeBridgeSpec {
        bridge_rx_range,
        os_step_vaddr,
        root_rx_range,
        ref admitted_nonroot_ranges,
        ref proven_body_ranges,
        allow_int3_trap_padding,
        pml4_vaddr,
        page_tables_range,
        gdt_idt_range,
        mmio_pt_pool_range,
        stack_guard_range,
        stack_range,
        os_world_vaddr,
        io_buf_vaddr,
        io_buf_len,
        bridge_state_range,
        ref runtime_dma_ranges,
        nvme_iosq_vaddr,
        nvme_iocq_vaddr,
        nvme_admin_queues_range,
        runtime_loop_entry_vaddr,
        state_off_nvme_bar0,
        state_off_nvme_db_stride,
    } = *spec;

    let (elf_e_entry, elf_notes) = parse_elf_notes_and_entry(image)?;
    if elf_e_entry != bridge_rx_range.start {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_ENTRY_MISMATCH,
            format!(
                "ELF e_entry 0x{elf_e_entry:x} disagrees with bridge_rx_range.start 0x{:x}",
                bridge_rx_range.start
            ),
            Some(elf_e_entry),
            Some(bridge_rx_range.start),
        ));
    }
    for note in &elf_notes {
        for &phys32 in &note.xen_phys32_entries {
            if phys32 != elf_e_entry {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_ENTRY_MISMATCH,
                    format!(
                        "Xen PHYS32_ENTRY 0x{phys32:x} disagrees with ELF e_entry 0x{elf_e_entry:x}"
                    ),
                    Some(phys32),
                    Some(elf_e_entry),
                ));
            }
        }
    }

    if os_step_vaddr != root_rx_range.start {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_INVALID_POLICY,
            format!(
                "os_step_vaddr 0x{os_step_vaddr:x} must equal root_rx_range.start 0x{:x}",
                root_rx_range.start
            ),
            Some(os_step_vaddr),
            Some(root_rx_range.start),
        ));
    }
    if !bridge_rx_range.contains_addr(runtime_loop_entry_vaddr) {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_INVALID_POLICY,
            format!(
                "runtime_loop_entry_vaddr 0x{runtime_loop_entry_vaddr:x} lies outside bridge_rx_range"
            ),
            Some(runtime_loop_entry_vaddr),
            None,
        ));
    }

    // Validate RX ranges and disjointness / embedded-child containment inside PF_X.
    let bridge_rx = image
        .rx_range(bridge_rx_range.start, bridge_rx_range.len)
        .map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("bridge_rx_range invalid in LoaderImage: {e:?}"),
            )
        })?;
    let root_rx = image
        .rx_range(root_rx_range.start, root_rx_range.len)
        .map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("root_rx_range invalid in LoaderImage: {e:?}"),
            )
        })?;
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

    let mut nonroot_rxs: Vec<RxRange> = Vec::with_capacity(admitted_nonroot_ranges.len());
    for (idx, sub) in admitted_nonroot_ranges.iter().enumerate() {
        let sub_rx = image.rx_range(sub.start, sub.len).map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("admitted_nonroot_ranges[{idx}] invalid in LoaderImage: {e:?}"),
            )
        })?;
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
                    sub.start,
                    root_rx.vaddr()
                ),
            ));
        }
        for (prev_idx, prev_rx) in nonroot_rxs.iter().enumerate() {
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
        nonroot_rxs.push(sub_rx);
    }

    if proven_body_ranges.is_empty() {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "proven_body_ranges must be non-empty",
        ));
    }
    let mut graph_intervals = Vec::with_capacity(1 + admitted_nonroot_ranges.len());
    graph_intervals.push(root_rx_range.to_half_open()?);
    for sub in admitted_nonroot_ranges {
        graph_intervals.push(sub.to_half_open()?);
    }
    let (canonical_graph_union, _) = compute_canonical_union(graph_intervals)?;

    let mut proven_intervals = Vec::with_capacity(proven_body_ranges.len());
    for (idx, pr) in proven_body_ranges.iter().enumerate() {
        let pr_rx = image.rx_range(pr.start, pr.len).map_err(|e| {
            BridgeAuditError::new(
                E_BRIDGE_INVALID_POLICY,
                format!("proven_body_ranges[{idx}] invalid in LoaderImage: {e:?}"),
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
                format!("proven_body_ranges[{idx}] overlaps bridge_rx_range: {e:?}"),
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

    // Enforce ZERO unclassified executable bytes across ALL PF_X PT_LOAD segments.
    let mut classified_code_intervals = Vec::with_capacity(2 + admitted_nonroot_ranges.len());
    classified_code_intervals.push(bridge_rx_range.to_half_open()?);
    classified_code_intervals.push(root_rx_range.to_half_open()?);
    for sub in admitted_nonroot_ranges {
        classified_code_intervals.push(sub.to_half_open()?);
    }
    let (canonical_code_union, _) = compute_canonical_union(classified_code_intervals)?;

    let mut classified_with_notes = canonical_code_union.clone();
    for note in &elf_notes {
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
                    format!("PT_NOTE overlaps classified RX code: {e:?}"),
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
    let mut exec_mapped_spans: Vec<(&str, u64, u64)> = Vec::new();
    let img_bytes = image.bytes();

    for seg in image.pt_loads() {
        if (seg.p_flags & PF_X) == 0 || seg.p_memsz == 0 {
            continue;
        }
        if seg.p_memsz > seg.p_filesz {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNCLASSIFIED_RX_BYTES,
                format!(
                    "PF_X PT_LOAD at 0x{:x} has non-file-backed executable tail",
                    seg.p_vaddr
                ),
                Some(seg.p_vaddr + seg.p_filesz),
                None,
            ));
        }
        let (page_lo, page_hi) = page_mapped_span(seg.p_vaddr, seg.p_memsz)?;
        let mapped_len = page_hi - page_lo;
        exec_mapped_spans.push(("pf_x_segment", page_lo, mapped_len));
        total_exec_filesz_bytes = total_exec_filesz_bytes
            .checked_add(seg.p_filesz)
            .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "filesz sum overflow"))?;
        total_exec_memsz_bytes = total_exec_memsz_bytes
            .checked_add(seg.p_memsz)
            .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "memsz sum overflow"))?;
        total_exec_mapped_bytes = total_exec_mapped_bytes
            .checked_add(mapped_len)
            .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "mapped sum overflow"))?;

        let seg_start = seg.p_vaddr;
        let seg_end = range_end_checked(seg.p_vaddr, seg.p_filesz).ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec seg end overflow")
        })?;
        let seg_classified: Vec<HalfOpenInterval> = canonical_classified_union
            .iter()
            .copied()
            .filter(|iv| iv.lo >= seg_start && iv.hi <= seg_end)
            .collect();
        if seg_classified.is_empty() {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNCLASSIFIED_RX_BYTES,
                format!("PF_X segment [0x{seg_start:x}..0x{seg_end:x}) has zero classified ranges"),
                Some(seg_start),
                None,
            ));
        }
        let mut cursor = seg_start;
        for iv in &seg_classified {
            if iv.lo > cursor {
                check_rx_gap(
                    img_bytes,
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
                img_bytes,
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

    // Validate memory-map geometry and pairwise disjointness of ALL regions.
    if io_buf_len < MIN_IO_BUF_LEN {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            format!("io_buf_len={io_buf_len} < {MIN_IO_BUF_LEN}"),
        ));
    }
    if pml4_vaddr % PAGE_SIZE != 0 || !range_contains_span(page_tables_range, pml4_vaddr, PAGE_SIZE)
    {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "pml4_vaddr must be 4 KiB-aligned and contained in page_tables_range",
        ));
    }
    if mmio_pt_pool_range.start % PAGE_SIZE != 0
        || mmio_pt_pool_range.len < PAGE_SIZE
        || mmio_pt_pool_range.len % PAGE_SIZE != 0
    {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "mmio_pt_pool_range must be non-empty and 4 KiB-aligned",
        ));
    }
    if stack_guard_range.start % PAGE_SIZE != 0
        || stack_guard_range.len < PAGE_SIZE
        || stack_guard_range.len % PAGE_SIZE != 0
        || stack_guard_range.checked_end() != Some(stack_range.start)
    {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "stack_guard_range must be 4 KiB-aligned and immediately below stack_range",
        ));
    }
    let stack_top = stack_range.checked_end().ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "stack_range end overflow")
    })?;
    if stack_range.len < PAGE_SIZE || stack_top % 16 != 0 {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "stack_range must be >= 4 KiB with 16-byte aligned stack_top",
        ));
    }
    if range_end_checked(state_off_nvme_bar0, 8).is_none_or(|e| e > bridge_state_range.len)
        || range_end_checked(state_off_nvme_db_stride, 8).is_none_or(|e| e > bridge_state_range.len)
        || spans_overlap(state_off_nvme_bar0, 8, state_off_nvme_db_stride, 8)
    {
        return Err(BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            "state_off_nvme_bar0 and state_off_nvme_db_stride must be disjoint 8-byte slots inside bridge_state_range",
        ));
    }

    let mut all_regions: Vec<(&str, u64, u64)> = exec_mapped_spans;
    all_regions.push(("page_tables", page_tables_range.start, page_tables_range.len));
    all_regions.push(("gdt_idt", gdt_idt_range.start, gdt_idt_range.len));
    all_regions.push(("mmio_pt_pool", mmio_pt_pool_range.start, mmio_pt_pool_range.len));
    all_regions.push(("stack_guard", stack_guard_range.start, stack_guard_range.len));
    all_regions.push(("stack", stack_range.start, stack_range.len));
    all_regions.push(("os_world", os_world_vaddr, OS_WORLD_LEN));
    all_regions.push(("io_buf", io_buf_vaddr, io_buf_len));
    all_regions.push(("bridge_state", bridge_state_range.start, bridge_state_range.len));
    all_regions.push(("nvme_iosq", nvme_iosq_vaddr, NVME_QUEUE_PAGE_LEN));
    all_regions.push(("nvme_iocq", nvme_iocq_vaddr, NVME_QUEUE_PAGE_LEN));
    all_regions.push((
        "nvme_admin_queues",
        nvme_admin_queues_range.start,
        nvme_admin_queues_range.len,
    ));
    for dma in runtime_dma_ranges {
        let _ = dma.to_half_open()?;
        all_regions.push(("runtime_dma", dma.start, dma.len));
    }
    for i in 0..all_regions.len() {
        for j in (i + 1)..all_regions.len() {
            let (na, va, la) = all_regions[i];
            let (nb, vb, lb) = all_regions[j];
            ensure_ranges_disjoint(va, la, vb, lb).map_err(|e| {
                BridgeAuditError::new(
                    E_BRIDGE_OVERLAPPING_REGIONS,
                    format!(
                        "memory region {na} [0x{va:x}..+0x{la:x}) overlaps {nb} [0x{vb:x}..+0x{lb:x}): {e:?}"
                    ),
                )
            })?;
        }
    }

    // Phase 2: Derive PM32 boot prefix strictly from ELF `e_entry` through first `0xEA` far jump
    //          (ZERO caller hints!) and decode Mode64 remainder.
    let bridge_bytes = slice_for_rx_range(image, &bridge_rx)?;
    let bridge_start = bridge_rx.vaddr();
    let bridge_end = bridge_rx_range.checked_end().ok_or_else(|| {
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "bridge_rx_range end overflow")
    })?;

    let mut insns: BTreeMap<u64, DetailedInsn> = BTreeMap::new();
    let mut pm32_insns: Vec<DetailedInsn> = Vec::new();
    let mut off = 0usize;
    let mut far_jmp_target: Option<(u64, u16)> = None;

    while off < bridge_bytes.len() {
        let vaddr = bridge_start + off as u64;
        let insn = decode_detailed_insn(bridge_bytes, off, vaddr, DecodeMode::Mode32Boot)?;
        off += insn.len;
        pm32_insns.push(insn);
        insns.insert(vaddr, insn);
        if let DetailedOp::FarJmp32To64 { target, selector } = insn.op {
            far_jmp_target = Some((target, selector));
            break;
        }
    }
    let Some((fj_target, fj_selector)) = far_jmp_target else {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "PM32 boot prefix never executed 0xEA far jump into 64-bit long mode",
            Some(bridge_start),
            None,
        ));
    };
    let mode64_start_off = off;
    if mode64_start_off == 0 || mode64_start_off >= bridge_bytes.len() {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "derived PM32 boot prefix leaves zero 64-bit bridge instructions",
        ));
    }
    let derived_mode64_entry_vaddr = bridge_start + mode64_start_off as u64;
    if fj_selector != 0x0008 || fj_target != derived_mode64_entry_vaddr {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            format!(
                "PM32 0xEA far jump targets 0x{fj_selector:04x}:0x{fj_target:x}, expected 0x0008:0x{derived_mode64_entry_vaddr:x}"
            ),
            Some(bridge_start),
            Some(fj_target),
        ));
    }
    let derived_pm32_boot_range = VaddrRange::new(bridge_start, mode64_start_off as u64);

    // Decode all 64-bit instructions in `[mode64_start_off..bridge_bytes.len())`.
    while off < bridge_bytes.len() {
        let vaddr = bridge_start + off as u64;
        let insn = decode_detailed_insn(bridge_bytes, off, vaddr, DecodeMode::Mode64)?;
        insns.insert(vaddr, insn);
        off += insn.len;
    }
    if runtime_loop_entry_vaddr < derived_mode64_entry_vaddr
        || !insns.contains_key(&runtime_loop_entry_vaddr)
    {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_UNALIGNED_TARGET,
            format!(
                "runtime_loop_entry_vaddr 0x{runtime_loop_entry_vaddr:x} is not a decoded Mode64 instruction boundary"
            ),
            Some(runtime_loop_entry_vaddr),
            None,
        ));
    }

    // Verify PM32 CR4.PAE, CR3 == pml4_vaddr, EFER.LME|NXE, CR0.PG|WP, static W^X PTs (FIRST!),
    // and THEN GDTR/GDT physical identity backing (`phys == virt`, `P=1`, `NX=1`, file-backed)!
    let pm32_boot = audit_pm32_boot_prefix(&pm32_insns, spec)?;
    audit_static_wx_page_tables(image, pm32_boot.cr3_pml4_vaddr, spec)?;
    let derived_gdt_base_vaddr = audit_elf_gdt(
        image,
        pm32_boot.cr3_pml4_vaddr,
        page_tables_range,
        pm32_boot.gdtr_vaddr,
        gdt_idt_range,
    )?;

    // Phase 3: Linear CFG closure over EVERY decoded bridge instruction!
    let mut intra_succs: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let mut internal_call_targets: BTreeMap<u64, u64> = BTreeMap::new();
    let mut root_exit_insns: BTreeSet<u64> = BTreeSet::new();

    for (&vaddr, insn) in &insns {
        if insn.op == DetailedOp::Sti {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!("forbidden STI (IF=1) instruction at 0x{vaddr:x}"),
                Some(vaddr),
                None,
            ));
        }
        if insn.op == DetailedOp::Iretq {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_INVARIANT_VIOLATION,
                format!(
                    "forbidden iretq instruction at 0x{vaddr:x} (all IDT handlers must be terminal)"
                ),
                Some(vaddr),
                None,
            ));
        }
        let next_vaddr = insn.next_vaddr();
        let mode_lo = if insn.mode == DecodeMode::Mode32Boot {
            bridge_start
        } else {
            derived_mode64_entry_vaddr
        };
        let mode_hi = if insn.mode == DecodeMode::Mode32Boot {
            derived_mode64_entry_vaddr
        } else {
            bridge_end
        };

        let check_fall = |succs: &mut Vec<u64>| -> Result<(), BridgeAuditError> {
            if next_vaddr >= mode_hi || !insns.contains_key(&next_vaddr) {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS,
                    format!("instruction at 0x{vaddr:x} falls through out of bridge bounds"),
                    Some(vaddr),
                    Some(next_vaddr),
                ));
            }
            succs.push(next_vaddr);
            Ok(())
        };

        let mut check_target = |target: u64,
                                is_call: bool,
                                succs: &mut Vec<u64>|
         -> Result<(), BridgeAuditError> {
            if target >= bridge_start && target < bridge_end {
                if target < mode_lo || target >= mode_hi || !insns.contains_key(&target) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNALIGNED_TARGET,
                        format!(
                            "internal bridge branch at 0x{vaddr:x} targets unaligned/wrong-mode 0x{target:x}"
                        ),
                        Some(vaddr),
                        Some(target),
                    ));
                }
                if is_call {
                    internal_call_targets.insert(vaddr, target);
                } else {
                    succs.push(target);
                }
                return Ok(());
            }

            if insn.mode == DecodeMode::Mode32Boot {
                return Err(BridgeAuditError::with_addrs(
                    E_BRIDGE_UNAPPROVED_EXIT_TARGET,
                    format!("PM32 instruction at 0x{vaddr:x} transfers outside bridge to 0x{target:x}"),
                    Some(vaddr),
                    Some(target),
                ));
            }

            // Check non-root subsystems FIRST so any direct bridge -> subsystem edge yields exact code.
            for sub in admitted_nonroot_ranges {
                if sub.contains_addr(target) {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
                        format!(
                            "bridge instruction at 0x{vaddr:x} directly targets non-root subsystem 0x{target:x}"
                        ),
                        Some(vaddr),
                        Some(target),
                    ));
                }
            }
            if target == os_step_vaddr {
                if !is_call {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_UNAPPROVED_EXIT_TARGET,
                        format!(
                            "bridge must invoke os_step_vaddr 0x{os_step_vaddr:x} via direct call rel32, not jump at 0x{vaddr:x}"
                        ),
                        Some(vaddr),
                        Some(target),
                    ));
                }
                root_exit_insns.insert(vaddr);
                return Ok(());
            }

            Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNAPPROVED_EXIT_TARGET,
                format!(
                    "bridge instruction at 0x{vaddr:x} transfers to unapproved target 0x{target:x}"
                ),
                Some(vaddr),
                Some(target),
            ))
        };

        let mut succs = Vec::new();
        match insn.control() {
            InsnControl::Fallthrough => check_fall(&mut succs)?,
            InsnControl::DirectCall { disp32: _, target } => {
                check_target(target, true, &mut succs)?;
                check_fall(&mut succs)?;
            }
            InsnControl::DirectJump { target } => {
                check_target(target, false, &mut succs)?;
            }
            InsnControl::ConditionalBranch { target } => {
                check_target(target, false, &mut succs)?;
                check_fall(&mut succs)?;
            }
            InsnControl::FarJump32To64 { target, selector } => {
                if selector != 0x0008
                    || target != derived_mode64_entry_vaddr
                    || !insns.contains_key(&target)
                {
                    return Err(BridgeAuditError::with_addrs(
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION,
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
        intra_succs.insert(vaddr, succs);
    }

    // Derive Mode64 IDTR + prove physical identity backing + read all 32 IDT descriptors & handlers!
    let boot_prologue = audit_mode64_boot_prologue_and_idt(
        image,
        pm32_boot.cr3_pml4_vaddr,
        pm32_boot.saw_cld,
        &insns,
        &intra_succs,
        derived_mode64_entry_vaddr,
        spec,
    )?;
    if !boot_prologue.saw_cld {
        return Err(BridgeAuditError::new(
            E_BRIDGE_BOOT_INVARIANT_VIOLATION,
            "bridge boot must guarantee DF=0 (`cld`) along every path to runtime_loop_entry_vaddr",
        ));
    }

    // Audit all 32 IDT fault handlers (terminal hlt/poweroff, zero iretq, zero os_step).
    let (idt_top_nodes, idt_called_helpers) = audit_idt_handlers(
        &insns,
        &intra_succs,
        &internal_call_targets,
        &root_exit_insns,
        &boot_prologue.idt_handler_vaddrs,
    )?;

    // Phase 4: Boot-vs-runtime partitioning, strict one-way barrier, helper `ret` audit, and
    //          boot-only BAR0 MMIO mapper audit!
    let terminal_poweroff_nodes =
        compute_terminal_poweroff_nodes(&insns, &intra_succs, &internal_call_targets, &root_exit_insns);
    let boot_top_nodes = bfs_intra(
        [derived_mode64_entry_vaddr],
        &intra_succs,
        Some(runtime_loop_entry_vaddr),
    );
    let runtime_top_nodes = bfs_intra([runtime_loop_entry_vaddr], &intra_succs, None);
    let runtime_reachable_all = bfs_interproc(
        [runtime_loop_entry_vaddr],
        &intra_succs,
        &internal_call_targets,
    );

    // Enforce strict one-way boot -> runtime barrier:
    // Runtime MUST NEVER re-enter non-terminal boot code OR invoke any boot-only privileged op!
    for &pc in &runtime_reachable_all {
        if pc != runtime_loop_entry_vaddr
            && boot_top_nodes.contains(&pc)
            && !terminal_poweroff_nodes.contains(&pc)
        {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME,
                format!(
                    "boot setup instruction 0x{pc:x} is reachable from runtime_loop_entry_vaddr 0x{runtime_loop_entry_vaddr:x}"
                ),
                Some(pc),
                Some(runtime_loop_entry_vaddr),
            ));
        }
        if is_privileged_boot_op(insns[&pc].op) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME,
                format!(
                    "privileged boot instruction {:?} at 0x{pc:x} is reachable from runtime loop",
                    insns[&pc].op
                ),
                Some(pc),
                Some(runtime_loop_entry_vaddr),
            ));
        }
        if idt_top_nodes.contains(&pc) && !terminal_poweroff_nodes.contains(&pc) {
            return Err(BridgeAuditError::with_addrs(
                E_BRIDGE_UNSAFE_HELPER_RET,
                format!("runtime reaches non-poweroff IDT fault stub node 0x{pc:x}"),
                Some(pc),
                None,
            ));
        }
    }

    let helper_entries: BTreeSet<u64> = internal_call_targets.values().copied().collect();
    let idt_only_nodes: BTreeSet<u64> = idt_top_nodes
        .difference(&terminal_poweroff_nodes)
        .copied()
        .collect();
    let mut top_level_nodes = boot_top_nodes.clone();
    top_level_nodes.extend(runtime_top_nodes.iter().copied());
    top_level_nodes.extend(idt_top_nodes.iter().copied());

    let helper_bodies = audit_internal_helpers(&HelperAuditCtx {
        insns: &insns,
        intra_succs: &intra_succs,
        internal_call_targets: &internal_call_targets,
        helper_entries: &helper_entries,
        idt_only_nodes: &idt_only_nodes,
        idt_handler_vaddrs: &boot_prologue.idt_handler_vaddrs,
        reserved_top_entries: [
            bridge_start,
            derived_mode64_entry_vaddr,
            runtime_loop_entry_vaddr,
        ],
        top_level_nodes: &top_level_nodes,
    })?;

    // Audit one-shot boot BAR0 MMIO mapper (bounded pool, 2 MiB RW+NX, unreachable from runtime).
    let boot_mmio_mapper_audited = audit_boot_mmio_mapper(&BootMmioAuditInput {
        insns: &insns,
        internal_call_targets: &internal_call_targets,
        helper_bodies: &helper_bodies,
        boot_top_nodes: &boot_top_nodes,
        runtime_reachable_all: &runtime_reachable_all,
        idt_called_helpers: &idt_called_helpers,
        mmio_pt_cursor_state_off: boot_prologue.mmio_pt_cursor_state_off,
        spec,
    })?;

    // Require os_step_vaddr is actually reachable from runtime_loop_entry_vaddr!
    let runtime_root_exits = root_exit_insns
        .iter()
        .filter(|pc| runtime_reachable_all.contains(pc))
        .count();
    if runtime_root_exits == 0 {
        return Err(BridgeAuditError::with_addrs(
            E_BRIDGE_ROOT_UNREACHABLE,
            format!(
                "runtime_loop_entry_vaddr 0x{runtime_loop_entry_vaddr:x} cannot reach os_step_vaddr 0x{os_step_vaddr:x}"
            ),
            Some(runtime_loop_entry_vaddr),
            Some(os_step_vaddr),
        ));
    }

    // Compute per-procedure DFS back-edges for runtime loop + every runtime-reachable helper so
    // EVERY loop back-edge discharges active transactions and scrubs prior execution tokens!
    let mut back_edge_roots = vec![runtime_loop_entry_vaddr];
    for &h in helper_bodies.keys() {
        if runtime_reachable_all.contains(&h) {
            back_edge_roots.push(h);
        }
    }
    let runtime_back_edges = compute_dfs_back_edges(back_edge_roots, &intra_succs);

    // Phase 5: Complete runtime abstract interpreter (write classification + frozen NVMe SUBMIT/POLL)!
    let runtime_outcome = audit_runtime_semantics(&RuntimeAuditEnv {
        insns: &insns,
        back_edges: &runtime_back_edges,
        spec,
        runtime_entry_rbp: boot_prologue.runtime_entry_rbp,
    })?;

    // Phase 6: Mint sealed ComposedNvmeBridgeReceipt with canonical hardware assumptions ledger!
    let image_blake3 = image.image_blake3();
    let image_generation = image.image_generation();
    let hardware_assumptions = canonical_composed_nvme_hardware_assumptions();
    let boot_insns = pm32_insns.len() + boot_top_nodes.len();
    let runtime_insns = runtime_reachable_all.len();
    let idt_handler_insns = idt_top_nodes.len();
    let verified_helper_count = helper_entries.len();
    let bridge_to_root_edges = root_exit_insns.len();
    let bridge_to_nonroot_subsystem_edges = 0usize;
    let boot_region_unreachable_from_runtime = true;

    let receipt_blake3 = compute_composed_nvme_receipt_blake3(ComposedReceiptDigestInput {
        image_blake3: &image_blake3,
        image_generation,
        elf_e_entry,
        derived_pm32_boot_range,
        derived_mode64_entry_vaddr,
        derived_cr3_pml4_vaddr: pm32_boot.cr3_pml4_vaddr,
        derived_gdtr_vaddr: pm32_boot.gdtr_vaddr,
        derived_gdt_base_vaddr,
        derived_idtr_vaddr: boot_prologue.idtr_vaddr,
        derived_idt_base_vaddr: boot_prologue.idt_base_vaddr,
        derived_idt_vector_count: boot_prologue.idt_handler_vaddrs.len(),
        derived_idt_handler_vaddrs: &boot_prologue.idt_handler_vaddrs,
        boot_mmio_mapper_audited,
        boot_region_unreachable_from_runtime,
        runtime_loop_entry_vaddr,
        os_step_vaddr,
        bridge_rx_range: &bridge_rx,
        decoded_bridge_insns: insns.len(),
        boot_insns,
        runtime_insns,
        idt_handler_insns,
        verified_helper_count,
        verified_submit_tx_count: runtime_outcome.verified_submit_tx_count,
        verified_poll_tx_count: runtime_outcome.verified_poll_tx_count,
        bridge_to_root_edges,
        bridge_to_nonroot_subsystem_edges,
        total_exec_mapped_bytes,
        total_exec_memsz_bytes,
        total_exec_filesz_bytes,
        proven_body_bytes,
        unverified_rx_bytes,
        hardware_assumptions: &hardware_assumptions,
    });

    Ok(ComposedNvmeBridgeReceipt {
        image_blake3,
        image_generation,
        elf_e_entry,
        derived_pm32_boot_range,
        derived_mode64_entry_vaddr,
        derived_cr3_pml4_vaddr: pm32_boot.cr3_pml4_vaddr,
        derived_gdtr_vaddr: pm32_boot.gdtr_vaddr,
        derived_gdt_base_vaddr,
        derived_idtr_vaddr: boot_prologue.idtr_vaddr,
        derived_idt_base_vaddr: boot_prologue.idt_base_vaddr,
        derived_idt_vector_count: boot_prologue.idt_handler_vaddrs.len(),
        derived_idt_handler_vaddrs: boot_prologue.idt_handler_vaddrs,
        boot_mmio_mapper_audited,
        boot_region_unreachable_from_runtime,
        runtime_loop_entry_vaddr,
        os_step_vaddr,
        bridge_rx_range: bridge_rx,
        decoded_bridge_insns: insns.len(),
        boot_insns,
        runtime_insns,
        idt_handler_insns,
        verified_helper_count,
        verified_submit_tx_count: runtime_outcome.verified_submit_tx_count,
        verified_poll_tx_count: runtime_outcome.verified_poll_tx_count,
        bridge_to_root_edges,
        bridge_to_nonroot_subsystem_edges,
        total_exec_mapped_bytes,
        total_exec_memsz_bytes,
        total_exec_filesz_bytes,
        proven_body_bytes,
        unverified_rx_bytes,
        hardware_assumptions,
        receipt_blake3,
        _sealed: (),
    })
}

/// Strict Step 2 composed NVMe hardware-bridge auditor from raw ELF bytes.
///
/// Ingests an immutable [`LoaderImage<StaticPvh>`] at generation `1` and delegates to
/// [`audit_composed_nvme_bridge_for_image`]. Callers that already hold a Verus-admitted
/// `LoaderImage<StaticPvh>` SHOULD call [`audit_composed_nvme_bridge_for_image`] directly to
/// preserve single-generation binding!
pub fn audit_composed_nvme_bridge(
    elf_bytes: &[u8],
    spec: &ComposedNvmeBridgeSpec,
) -> Result<ComposedNvmeBridgeReceipt, BridgeAuditError> {
    let image = LoaderImage::<StaticPvh>::from_bytes(elf_bytes.to_vec(), 1).map_err(|e| {
        BridgeAuditError::new(
            E_BRIDGE_INVALID_POLICY,
            format!("failed to ingest StaticPvh ELF bytes: {e:?}"),
        )
    })?;
    audit_composed_nvme_bridge_for_image(&image, spec)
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

    // -----------------------------------------------------------------------
    // Step 2 Strict Composed NVMe Bridge Auditor Tests
    // (`audit_composed_nvme_bridge` + `evaluate_composed_nvme_ratchets`)
    // -----------------------------------------------------------------------

    #[derive(Clone, Copy, Default)]
    struct ComposedBridgeMutation {
        wrong_cr3: bool,
        drop_cr0_wp: bool,
        drop_efer_nxe: bool,
        idt_uses_iretq: bool,
        non_identity_mapped_idt_page: bool,
        mmio_drop_nx: bool,
        mmio_unused_pool_end_imm: bool,
        mmio_decoy_bts_other_reg: bool,
        mmio_cursor_or_0x1000: bool,
        mmio_cursor_add_0x1000: bool,
        mmio_cursor_bts_12: bool,
        mmio_cursor_btr_12: bool,
        mmio_cursor_or_32bit: bool,
        mmio_store_nonzero_disp: bool,
        mmio_store_unmasked_index: bool,
        mmio_store_missing_index: bool,
        mmio_leaf_at_pml4: bool,
        mmio_leaf_at_pdpt: bool,
        runtime_calls_mmio_mapper: bool,
        runtime_xchg_8bit_dh_al_port: bool,
        runtime_xchg_16bit_status: bool,
        runtime_xchg_32bit_status: bool,
        runtime_xchg_rex_b_90_status: bool,
        runtime_f3_rex_b_90: bool,
        runtime_unknown_rdx_os_step: bool,
        runtime_oob_rdx_os_step: bool,
        runtime_push16_reg: bool,
        runtime_push16_ff6: bool,
        submit_partial_stosb_io24: bool,
        direct_call_nonroot: bool,
        submit_jnz_to_nop: bool,
        submit_jnz_to_js: bool,
        submit_test_32bit: bool,
        submit_movzx_al_status: bool,
        submit_movsxd_eax_status: bool,
        submit_movsx_ax_status: bool,
        submit_load_tail_before_check: bool,
        submit_reuse_saved_status_in_reg_across_call: bool,
        submit_reuse_saved_status_in_stack_across_call: bool,
        submit_reuse_saved_status_across_loop: bool,
        submit_sibling_branch_skips_sq1: bool,
        submit_unknown_prp1: bool,
        submit_unaligned_prp1: bool,
        submit_oob_prp1: bool,
        submit_nlb_overflows_dma_range: bool,
        poll_ack_on_stale_one: bool,
        poll_skip_neg96: bool,
        poll_skip_cqe_copy: bool,
        poll_sibling_branch_skips_cq1: bool,
        poll_intervening_call_after_cqe_copy: bool,
        poll_intervening_dma_write_after_cqe_copy: bool,
        poll_double_cqe_copy: bool,
        runtime_write_cap_arena: bool,
        runtime_write_nvme_sq_tail: bool,
        runtime_write_bar0_slot: bool,
        runtime_unauth_mmio_cc: bool,
        runtime_valid_com1_port_io: bool,
        runtime_out_unknown_dx: bool,
        runtime_out_disallowed_port: bool,
        runtime_out_dh_tamper_to_pci: bool,
        helper_recursive: bool,
        helper_unbalanced_ret: bool,
        helper_overwrite_ret_slot: bool,
        helper_straddle_ret_slot: bool,
        misaligned_rsp_at_os_step: bool,
        insufficient_stack_headroom_at_os_step: bool,
        boot64_emit_std: bool,
        mmio_cursor_or16_reg: bool,
        mmio_leaf_unbound_const: bool,
        extra_rx_pad_pages: usize,
    }

    struct ComposedTestFixture {
        elf_bytes: Vec<u8>,
        spec: ComposedNvmeBridgeSpec,
        expected_gdtr: u64,
        expected_gdt_base: u64,
        expected_idtr: u64,
        expected_idt_base: u64,
        expected_mode64_entry: u64,
    }

    fn build_composed_nvme_test_fixture(m: ComposedBridgeMutation) -> ComposedTestFixture {
        let rx_pages: usize = 4 + m.extra_rx_pad_pages;
        let rx_base: u64 = 0x0020_0000;
        let rx_size: u64 = (rx_pages as u64) * PAGE_SIZE;

        let rw_base: u64 = rx_base + rx_size;
        let pml4_vaddr = rw_base;
        let pdpt_vaddr = rw_base + PAGE_SIZE;
        let pd_vaddr = rw_base + 2 * PAGE_SIZE;
        let pt_vaddr = rw_base + 3 * PAGE_SIZE;
        let gdt_idt_page = rw_base + 4 * PAGE_SIZE;
        let gdt_vaddr = gdt_idt_page;
        let gdtr_vaddr = gdt_idt_page + 0x20;
        let idtr_vaddr = gdt_idt_page + 0x30;
        let idt_vaddr = gdt_idt_page + 0x100;

        let os_world_vaddr = rw_base + 5 * PAGE_SIZE; // 4 pages (16 KiB)
        let io_buf_vaddr = os_world_vaddr + OS_WORLD_LEN; // 1 page
        let bridge_state_vaddr = io_buf_vaddr + PAGE_SIZE; // 1 page
        let nvme_iosq_vaddr = bridge_state_vaddr + PAGE_SIZE; // 1 page
        let nvme_iocq_vaddr = nvme_iosq_vaddr + PAGE_SIZE; // 1 page
        let nvme_admin_vaddr = nvme_iocq_vaddr + PAGE_SIZE; // 2 pages
        let runtime_dma_vaddr = nvme_admin_vaddr + 2 * PAGE_SIZE; // 1 page
        let mmio_pt_pool_vaddr = runtime_dma_vaddr + PAGE_SIZE; // 4 pages
        let stack_guard_vaddr = mmio_pt_pool_vaddr + 4 * PAGE_SIZE; // 1 page (UNMAPPED P=0!)
        let stack_vaddr = stack_guard_vaddr + PAGE_SIZE; // 4 pages
        let stack_len: u64 = 4 * PAGE_SIZE;
        let stack_top: u64 = stack_vaddr + stack_len;
        let rw_memsz: u64 = stack_top - rw_base;
        let rw_filesz: u64 = 5 * PAGE_SIZE; // PML4, PDPT, PD, PT, GDT+IDT

        let os_step_vaddr = rx_base + PAGE_SIZE; // 0x0020_1000
        let cap_child_vaddr = os_step_vaddr + 0x40; // embedded non-root child inside linked root!

        let state_off_mmio_next: i8 = 0x00;
        let state_off_bar0: u64 = 0x08;
        let state_off_db_stride: u64 = 0x10;

        // Build bridge code cleanly with exact rel32/rel8 fixups.
        let mut code: Vec<u8> = Vec::new();
        let cur_vaddr = |c: &Vec<u8>| rx_base + c.len() as u64;

        // 1. PM32 boot prefix: cli; cld; PAE; CR3; EFER.LME|NXE; CR0.PG|WP; lgdt; 0xEA far jmp
        code.push(0xFA); // cli
        code.push(0xFC); // cld
        code.extend_from_slice(&[0x0F, 0x20, 0xE0]); // mov eax, cr4
        code.extend_from_slice(&[0x83, 0xC8, 0x20]); // or eax, 0x20 (PAE)
        code.extend_from_slice(&[0x0F, 0x22, 0xE0]); // mov cr4, eax
        let cr3_imm = if m.wrong_cr3 {
            pml4_vaddr + PAGE_SIZE
        } else {
            pml4_vaddr
        };
        code.push(0xB8); // mov eax, pml4
        code.extend_from_slice(&(cr3_imm as u32).to_le_bytes());
        code.extend_from_slice(&[0x0F, 0x22, 0xD8]); // mov cr3, eax
        code.push(0xB9); // mov ecx, 0xC000_0080 (IA32_EFER)
        code.extend_from_slice(&MSR_IA32_EFER.to_le_bytes());
        code.extend_from_slice(&[0x0F, 0x32]); // rdmsr
        let efer_bits: u32 = if m.drop_efer_nxe {
            EFER_LME
        } else {
            EFER_LME | EFER_NXE
        };
        code.push(0x0D); // or eax, efer_bits
        code.extend_from_slice(&efer_bits.to_le_bytes());
        code.extend_from_slice(&[0x0F, 0x30]); // wrmsr
        code.extend_from_slice(&[0x0F, 0x20, 0xC0]); // mov eax, cr0
        let cr0_bits: u32 = if m.drop_cr0_wp {
            CR0_PG
        } else {
            CR0_PG | CR0_WP
        };
        code.push(0x0D); // or eax, cr0_bits
        code.extend_from_slice(&cr0_bits.to_le_bytes());
        code.extend_from_slice(&[0x0F, 0x22, 0xC0]); // mov cr0, eax
        code.extend_from_slice(&[0x0F, 0x01, 0x15]); // lgdt [gdtr_vaddr] (Mode32 disp32)
        code.extend_from_slice(&(gdtr_vaddr as u32).to_le_bytes());
        let mode64_entry_vaddr = cur_vaddr(&code) + 7;
        code.push(0xEA); // far jmp 0x0008:mode64_entry
        code.extend_from_slice(&(mode64_entry_vaddr as u32).to_le_bytes());
        code.extend_from_slice(&0x0008u16.to_le_bytes());
        assert_eq!(cur_vaddr(&code), mode64_entry_vaddr);

        // 2. Mode64 boot prologue
        if m.boot64_emit_std {
            code.push(0xFD); // std (DF=1) in 64-bit boot prologue — MUST fail closed!
        }
        code.push(0xBC); // mov esp, stack_top
        code.extend_from_slice(&(stack_top as u32).to_le_bytes());
        code.extend_from_slice(&[0x6A, 0x10, 0x58]); // push 0x10; pop rax
        code.extend_from_slice(&[0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0]); // mov ds/es/ss, ax
        code.push(0xB8); // mov eax, idtr_vaddr
        code.extend_from_slice(&(idtr_vaddr as u32).to_le_bytes());
        code.extend_from_slice(&[0x0F, 0x01, 0x18]); // lidt [rax]
        code.push(0xBD); // mov ebp, bridge_state_vaddr
        code.extend_from_slice(&(bridge_state_vaddr as u32).to_le_bytes());
        // mov qword ptr [rbp + 0], mmio_pt_pool_vaddr (init MMIO PT pool cursor)
        code.extend_from_slice(&[0x48, 0xC7, 0x45, state_off_mmio_next as u8]);
        code.extend_from_slice(&(mmio_pt_pool_vaddr as u32).to_le_bytes());
        // Call boot-only map_mmio_2m helper (patched once helper vaddr is known!)
        let boot_call_mmio_pos = code.len();
        code.extend_from_slice(&[0xE8, 0, 0, 0, 0]);
        // Fall through directly into runtime_loop_entry_vaddr!

        // 3. Runtime loop entry
        let runtime_loop_entry_vaddr = cur_vaddr(&code);
        if m.insufficient_stack_headroom_at_os_step {
            // Allocate 15,104 B (0x3B00, 16B-aligned) on top-level runtime stack so
            // `rsp - ROOT_PEAK_STACK_BYTES (1536)` overflows into `stack_guard_range`!
            code.extend_from_slice(&[0x48, 0x81, 0xEC]);
            code.extend_from_slice(&0x3B00u32.to_le_bytes());
        }
        let rt_call_exec_pos = code.len();
        code.extend_from_slice(&[0xE8, 0, 0, 0, 0]); // call fn_nvme_exec_io

        let mut rt_call_mmio_pos: Option<usize> = None;
        if m.runtime_calls_mmio_mapper {
            rt_call_mmio_pos = Some(code.len());
            code.extend_from_slice(&[0xE8, 0, 0, 0, 0]);
        }
        if m.direct_call_nonroot {
            let p = cur_vaddr(&code);
            emit_call_rel32(&mut code, p, cap_child_vaddr);
        }
        if m.runtime_write_cap_arena {
            // mov eax, os_world_vaddr; mov qword ptr [rax], 1
            code.push(0xB8);
            code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0x48, 0xC7, 0x00, 1, 0, 0, 0]);
        }
        if m.runtime_write_nvme_sq_tail {
            // mov eax, os_world_vaddr + 8192 + 8; mov qword ptr [rax], 1
            code.push(0xB8);
            code.extend_from_slice(&((os_world_vaddr + NVME_STATE_OFFSET + 8) as u32).to_le_bytes());
            code.extend_from_slice(&[0x48, 0xC7, 0x00, 1, 0, 0, 0]);
        }
        if m.runtime_write_bar0_slot {
            // mov qword ptr [rbp + 0x08], 0
            code.extend_from_slice(&[0x48, 0xC7, 0x45, state_off_bar0 as u8, 0, 0, 0, 0]);
        }
        if m.runtime_unauth_mmio_cc {
            // mov rax, [rbp + 0x08]; mov dword ptr [rax + 0x14], 0
            code.extend_from_slice(&[0x48, 0x8B, 0x45, state_off_bar0 as u8]);
            code.extend_from_slice(&[0xC7, 0x40, 0x14, 0, 0, 0, 0]);
        }
        if m.runtime_valid_com1_port_io {
            // Valid COM1 THRE check + TX byte: mov dx, 0x03FD; in al, dx; mov dl, 0xF8; out dx, al
            code.extend_from_slice(&[0x66, 0xBA, 0xFD, 0x03, 0xEC, 0xB2, 0xF8, 0xEE]);
        }
        if m.runtime_out_unknown_dx {
            // Clear RDX to unknown (via rdtsc) then `out dx, al` -> MUST FAIL CLOSED!
            code.extend_from_slice(&[0x0F, 0x31, 0xEE]);
        }
        if m.runtime_out_disallowed_port {
            // mov dx, 0x0CF8; out dx, al -> MUST FAIL CLOSED!
            code.extend_from_slice(&[0x66, 0xBA, 0xF8, 0x0C, 0xEE]);
        }
        if m.runtime_out_dh_tamper_to_pci {
            // mov dx, 0x03F8; mov dh, 0x0C; out dx, al (DX becomes 0x0CF8!) -> MUST FAIL CLOSED!
            code.extend_from_slice(&[0x66, 0xBA, 0xF8, 0x03, 0xB6, 0x0C, 0xEE]);
        }
        if m.runtime_xchg_8bit_dh_al_port {
            // mov dx, 0x03F8; xchg dh, al; out dx, al -> MUST FAIL CLOSED!
            code.extend_from_slice(&[0x66, 0xBA, 0xF8, 0x03, 0x86, 0xC6, 0xEE]);
        }
        if m.runtime_f3_rex_b_90 {
            // f3 41 90 (rep xchg r8d, eax — ambiguous pause vs rex.b xchg) -> MUST FAIL CLOSED!
            code.extend_from_slice(&[0xF3, 0x41, 0x90]);
        }
        if m.runtime_push16_reg {
            // 66 50; 66 58 (16-bit push ax / pop ax) -> MUST FAIL CLOSED!
            code.extend_from_slice(&[0x66, 0x50, 0x66, 0x58]);
        }
        if m.runtime_push16_ff6 {
            // 66 ff f0 (16-bit push ax via 0xFF /6) -> MUST FAIL CLOSED!
            code.extend_from_slice(&[0x66, 0xFF, 0xF0]);
        }
        if m.runtime_unknown_rdx_os_step {
            // Call os_step with valid RDI/RSI/RSP but UNKNOWN RDX (`rdtsc` clobbers RDX!) -> MUST FAIL CLOSED!
            code.push(0xBF);
            code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
            code.push(0xBE);
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0x0F, 0x31]); // rdtsc -> RDX = Unknown
            let p = cur_vaddr(&code);
            emit_call_rel32(&mut code, p, os_step_vaddr);
        }
        if m.runtime_oob_rdx_os_step {
            // Call os_step with out-of-range RDX = 5 -> MUST FAIL CLOSED!
            code.push(0xBF);
            code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
            code.push(0xBE);
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0xBA, 5, 0, 0, 0]); // mov edx, 5
            let p = cur_vaddr(&code);
            emit_call_rel32(&mut code, p, os_step_vaddr);
        }
        // Clean runtime exit -> jmp poweroff (patched below)
        let rt_jmp_poweroff_pos = code.len();
        code.extend_from_slice(&[0xE9, 0, 0, 0, 0]);

        // 4. Boot-only one-shot BAR0 MMIO mapper helper `map_mmio_2m`
        // Genuine 3-level walk (`Pml4` shift 39 -> `Pdpt` shift 30 -> `Pd` shift 21)
        // using `[r8 + rdx*8]` addressing (mirroring `emit_r5c_map_mmio_2m`).
        let fn_map_mmio_vaddr = cur_vaddr(&code);
        let mmio_pt_pool_end = mmio_pt_pool_vaddr + 4 * PAGE_SIZE;
        if m.mmio_leaf_unbound_const {
            // Unbound constant physical address (NOT derived from `rdi & ~0x1fffff`)!
            code.push(0xB8); // mov eax, 0x0020_0000
            code.extend_from_slice(&0x0020_0000u32.to_le_bytes());
        } else {
            code.extend_from_slice(&[0x48, 0x89, 0xF8, 0x48, 0x25]); // mov rax, rdi; and rax, ~0x1fffff
            code.extend_from_slice(&0xFFE0_0000u32.to_le_bytes());
        }
        code.extend_from_slice(&[0x41, 0xB8]); // mov r8d, pml4
        code.extend_from_slice(&(pml4_vaddr as u32).to_le_bytes());
        code.extend_from_slice(&[0x41, 0xB1, 39]); // mov r9b, 39

        let lvl_loop_pos = code.len();
        code.extend_from_slice(&[0x48, 0x89, 0xC2, 0x44, 0x88, 0xC9, 0x48, 0xD3, 0xEA, 0x81, 0xE2]);
        code.extend_from_slice(&0x1FFu32.to_le_bytes()); // and edx, 0x1ff
        let leaf_cmp_val: u8 = if m.mmio_leaf_at_pml4 {
            39
        } else if m.mmio_leaf_at_pdpt {
            30
        } else {
            21
        };
        code.extend_from_slice(&[0x41, 0x80, 0xF9, leaf_cmp_val]); // cmp r9b, leaf_cmp_val
        let je_pde_pos = code.len();
        code.extend_from_slice(&[0x0F, 0x84, 0, 0, 0, 0]); // je rel32 je_pde

        code.extend_from_slice(&[0x49, 0x8B, 0x0C, 0xD0, 0xF6, 0xC1, 0x01]); // mov rcx, [r8+rdx*8]; test cl, 1
        let jnz_pres_pos = code.len();
        code.extend_from_slice(&[0x0F, 0x85, 0, 0, 0, 0]); // jnz rel32 jnz_pres

        code.extend_from_slice(&[0x48, 0x8B, 0x4D, state_off_mmio_next as u8]); // mov rcx, [rbp + 0]
        let mut jae_oom_pos: Option<usize> = None;
        if m.mmio_unused_pool_end_imm {
            // Decoy immediate `mov r10d, mmio_pt_pool_end` without checking `rcx < pool_end`!
            code.extend_from_slice(&[0x41, 0xBA]);
            code.extend_from_slice(&(mmio_pt_pool_end as u32).to_le_bytes());
        } else {
            code.extend_from_slice(&[0x48, 0x81, 0xF9]); // cmp rcx, mmio_pt_pool_end
            code.extend_from_slice(&(mmio_pt_pool_end as u32).to_le_bytes());
            jae_oom_pos = Some(code.len());
            code.extend_from_slice(&[0x0F, 0x83, 0, 0, 0, 0]); // jae rel32 oom
        }
        code.extend_from_slice(&[0x81, 0x45, state_off_mmio_next as u8]); // add dword ptr [rbp + 0], 0x1000
        code.extend_from_slice(&0x1000u32.to_le_bytes());
        if m.mmio_cursor_or_32bit {
            code.extend_from_slice(&[0x83, 0xC9, 0x03]); // or ecx, 3 (32-bit zero-extending!)
        } else {
            code.extend_from_slice(&[0x48, 0x83, 0xC9, 0x03]); // or rcx, 3 (P | RW)
        }
        if m.mmio_cursor_or_0x1000 {
            code.extend_from_slice(&[0x48, 0x81, 0xC9]); // or rcx, 0x1000
            code.extend_from_slice(&0x1000u32.to_le_bytes());
        } else if m.mmio_cursor_add_0x1000 {
            code.extend_from_slice(&[0x48, 0x81, 0xC1]); // add rcx, 0x1000
            code.extend_from_slice(&0x1000u32.to_le_bytes());
        } else if m.mmio_cursor_bts_12 {
            code.extend_from_slice(&[0x48, 0x0F, 0xBA, 0xE9, 12]); // bts rcx, 12
        } else if m.mmio_cursor_btr_12 {
            code.extend_from_slice(&[0x48, 0x0F, 0xBA, 0xF1, 12]); // btr rcx, 12
        }
        if m.mmio_cursor_or16_reg {
            // 16-bit register OR trying to launder `PoolCursorBounded` from `rcx` into `r10` (`mov r10d, 3; or r10w, cx; mov [r8+rdx*8], r10`)!
            code.extend_from_slice(&[0x41, 0xBA, 0x03, 0x00, 0x00, 0x00]); // mov r10d, 3
            code.extend_from_slice(&[0x66, 0x41, 0x09, 0xCA]); // or r10w, cx
            code.extend_from_slice(&[0x4D, 0x89, 0x14, 0xD0]); // mov [r8 + rdx*8], r10
        } else {
            code.extend_from_slice(&[0x49, 0x89, 0x0C, 0xD0]); // mov [r8 + rdx*8], rcx
        }

        let jnz_pres_target = code.len();
        let jnz_rel = (jnz_pres_target as i32) - ((jnz_pres_pos + 6) as i32);
        code[jnz_pres_pos + 2..jnz_pres_pos + 6].copy_from_slice(&jnz_rel.to_le_bytes());
        code.extend_from_slice(&[
            0x66, 0x81, 0xE1, 0x00, 0xF0, 0x49, 0x89, 0xC8, 0x41, 0x80, 0xE9, 9,
        ]); // and cx, 0xf000; mov r8, rcx; sub r9b, 9
        let jmp_back_pos = code.len();
        let jmp_back_rel = (lvl_loop_pos as i32) - ((jmp_back_pos + 5) as i32);
        code.push(0xE9);
        code.extend_from_slice(&jmp_back_rel.to_le_bytes());

        let je_pde_target = code.len();
        let je_rel = (je_pde_target as i32) - ((je_pde_pos + 6) as i32);
        code[je_pde_pos + 2..je_pde_pos + 6].copy_from_slice(&je_rel.to_le_bytes());
        code.extend_from_slice(&[0x0C, 0x9B]); // or al, 0x9b (P | RW | PWT | PCD | PS_2M)
        if m.mmio_drop_nx {
            code.extend_from_slice(&[0x90, 0x90, 0x90, 0x90, 0x90]); // 5x nop instead of bts rax, 63!
        } else if m.mmio_decoy_bts_other_reg {
            // Decoy `bts r11, 63` leaving stored `rax` without NX bit!
            code.extend_from_slice(&[0x49, 0x0F, 0xBA, 0xEB, 63]);
        } else {
            code.extend_from_slice(&[0x48, 0x0F, 0xBA, 0xE8, 63]); // bts rax, 63 (PTE_NX!)
        }
        if m.mmio_store_nonzero_disp {
            code.extend_from_slice(&[0x49, 0x89, 0x44, 0xD0, 0x08]); // mov [r8 + rdx*8 + 8], rax
        } else if m.mmio_store_unmasked_index {
            code.extend_from_slice(&[0x49, 0x89, 0x04, 0xF0]); // mov [r8 + rsi*8], rax
        } else if m.mmio_store_missing_index {
            code.extend_from_slice(&[0x49, 0x89, 0x00]); // mov [r8], rax
        } else {
            code.extend_from_slice(&[0x49, 0x89, 0x04, 0xD0]); // mov [r8 + rdx*8], rax
        }
        code.extend_from_slice(&[0x0F, 0x20, 0xD8, 0x0F, 0x22, 0xD8]); // mov rax, cr3; mov cr3, rax
        code.push(0xC3); // ret
        if let Some(p) = jae_oom_pos {
            let oom_pos = code.len();
            let oom_rel = (oom_pos as i32) - ((p + 6) as i32);
            code[p + 2..p + 6].copy_from_slice(&oom_rel.to_le_bytes());
            code.extend_from_slice(&[0xFA, 0xF4, 0xEB, 0xFC]); // cli; hlt; jmp -4
        }

        // Tiny no-op helper for testing intervening calls after CQE ingress copy.
        let fn_noop_helper_vaddr = cur_vaddr(&code);
        code.push(0xC3); // ret

        // 5. Runtime NVMe helper `fn_nvme_exec_io` (frozen SUBMIT + frozen CQ1 POLL!)
        let fn_nvme_exec_vaddr = cur_vaddr(&code);
        code.push(0x53); // push rbx (aligns rsp to 0 mod 16 before `call os_step`!)
        if m.misaligned_rsp_at_os_step {
            code.push(0x50); // extra push rax -> rsp % 16 == 8 (MISALIGNED!)
        }
        if m.helper_recursive {
            let p = cur_vaddr(&code);
            emit_call_rel32(&mut code, p, fn_nvme_exec_vaddr);
        }
        if m.helper_overwrite_ret_slot {
            // mov qword ptr [rsp + 8], rax  (overwrites return slot above saved rbx!)
            code.extend_from_slice(&[0x48, 0x89, 0x44, 0x24, 0x08]);
        }
        if m.helper_straddle_ret_slot {
            // mov qword ptr [rsp + 4], rax (spans [+4..+12), straddling [+8..+16) return slot!)
            code.extend_from_slice(&[0x48, 0x89, 0x44, 0x24, 0x04]);
        }

        // --- SUBMIT TX ---
        code.push(0xBF); // mov edi, os_world_vaddr
        code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
        code.push(0xBE); // mov esi, io_buf_vaddr
        code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
        code.extend_from_slice(&[0xBA, 3, 0, 0, 0]); // mov edx, 3 (EVENT_NVME)
        // Populate SUBMIT mailbox: io[24]=1 (SUBMIT), io[32]=1 (WRITE), io[56]=nlb, io[64]=prp1
        code.extend_from_slice(&[0x48, 0xC7, 0x46, 24, 1, 0, 0, 0]); // io[24] = 1 (SUBMIT)
        code.extend_from_slice(&[0x48, 0xC7, 0x46, 32, 1, 0, 0, 0]); // io[32] = 1 (WRITE)
        let nlb_val: u32 = if m.submit_nlb_overflows_dma_range { 2 } else { 1 };
        code.extend_from_slice(&[0x48, 0xC7, 0x46, 56]);
        code.extend_from_slice(&nlb_val.to_le_bytes());
        if !m.submit_unknown_prp1 {
            let prp1_val: u64 = if m.submit_unaligned_prp1 {
                runtime_dma_vaddr + 64
            } else if m.submit_oob_prp1 {
                os_world_vaddr
            } else {
                runtime_dma_vaddr
            };
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 64]);
            code.extend_from_slice(&(prp1_val as u32).to_le_bytes());
        }
        if m.submit_partial_stosb_io24 {
            // 1-byte zero `rep stosb` into `io[24]` partially overwrites the 8-byte `io[24]` word
            // (`1` -> `0` in byte 0 only), so `io[24]` MUST become `SymVal::Unknown` (NOT `Const(0)`)!
            code.push(0xBF); // mov edi, io_buf_vaddr + 24
            code.extend_from_slice(&((io_buf_vaddr + 24) as u32).to_le_bytes());
            code.extend_from_slice(&[0x31, 0xC0, 0xB9, 1, 0, 0, 0, 0xF3, 0xAA]); // xor eax, eax; mov ecx, 1; rep stosb
            code.push(0xBF); // restore mov edi, os_world_vaddr
            code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
        }
        let call_sub_vaddr = cur_vaddr(&code);
        emit_call_rel32(&mut code, call_sub_vaddr, os_step_vaddr);
        if m.runtime_xchg_16bit_status {
            // 66 93: xchg ax, bx -> corrupts low 16 bits of SubmitStatus in RAX, MUST invalidate RAX!
            code.extend_from_slice(&[0x66, 0x93]);
        } else if m.runtime_xchg_32bit_status {
            // 93: xchg eax, ebx -> zero-extends RAX/RBX, MUST invalidate RAX!
            code.push(0x93);
        } else if m.runtime_xchg_rex_b_90_status {
            // 41 90: xchg r8d, eax -> NOT a Nop, clobbers RAX, MUST invalidate RAX!
            code.extend_from_slice(&[0x41, 0x90]);
        }

        if m.submit_reuse_saved_status_in_reg_across_call {
            // Save SubmitStatus in callee-saved r12, invoke another `call os_step(event=0)`, then test r12!
            // First discharge? No: even if first call wasn't discharged or was a benign event=0 call:
            // Do a fresh event=0 call first so saved r12 is from BEFORE a second SUBMIT!
            // Actually: test saving SubmitStatus across a SECOND SUBMIT call (first SUBMIT is checked & skipped on nz?
            // Wait: if we do `mov r12, rax`, then do `call os_step(event=3, sub_op=1)` again, `r12` from call #1 MUST be scrubbed!
            // Even cleaner: check `rax == 0` -> jump over or just:
            // 1. Call os_step(SUBMIT) #1 -> test rax, rax; jnz skip1 -> copy SQE + ring SQ1 (valid!)
            // 2. Save r12 = rax (still holds SubmitStatus #1 on the rax==0 path!)
            // 3. Call os_step(SUBMIT) #2 -> test r12, r12 (stale saved token!) -> MUST FAIL CLOSED!
            code.extend_from_slice(&[0x49, 0x89, 0xC4]); // mov r12, rax (save SubmitStatus #1)
            // Discharge SUBMIT #1 cleanly on rax == 0 so call #2 is reached legally!
            code.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
            let jnz_dis1 = code.len();
            code.extend_from_slice(&[0x75, 0x00]); // jnz after_dis1
            code.push(0xBE);
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0x8B, 0x5E, 112]); // mov ebx, [rsi + 112]
            code.extend_from_slice(&[0x89, 0xD8, 0x83, 0xE8, 1, 0x83, 0xE0, 15, 0xC1, 0xE0, 6]);
            code.extend_from_slice(&[0x48, 0x8D, 0xB0]);
            code.extend_from_slice(&((os_world_vaddr + NVME_SQE_RING_OFFSET) as u32).to_le_bytes());
            code.extend_from_slice(&[0x48, 0x8D, 0xB8]);
            code.extend_from_slice(&(nvme_iosq_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0xB9, 8, 0, 0, 0, 0xF3, 0x48, 0xA5]);
            code.extend_from_slice(&[0x48, 0x8B, 0x55, state_off_bar0 as u8]);
            code.extend_from_slice(&[0x48, 0x8B, 0x4D, state_off_db_stride as u8]);
            code.extend_from_slice(&[0x48, 0x8D, 0x94, 0x4A]);
            code.extend_from_slice(&0x1000u32.to_le_bytes());
            code.extend_from_slice(&[0x89, 0x1A]); // mov [rdx], ebx
            let after_dis1 = code.len();
            code[jnz_dis1 + 1] = ((after_dis1 - (jnz_dis1 + 2)) as i8) as u8;
            // Now invoke SUBMIT #2, and try to test stale `r12` instead of fresh `rax`!
            code.push(0xBF);
            code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
            code.push(0xBE);
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0xBA, 3, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 24, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 32, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 56, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 64]);
            code.extend_from_slice(&(runtime_dma_vaddr as u32).to_le_bytes());
            let call_sub2 = cur_vaddr(&code);
            emit_call_rel32(&mut code, call_sub2, os_step_vaddr);
            code.extend_from_slice(&[0x4C, 0x89, 0xE0]); // mov rax, r12 (stale saved status!)
        }

        if m.submit_reuse_saved_status_in_stack_across_call {
            // Spill SubmitStatus #1 on stack (`sub rsp, 16; mov [rsp], rax`), discharge #1, call SUBMIT #2, reload from stack!
            code.extend_from_slice(&[0x48, 0x83, 0xEC, 16]); // sub rsp, 16 (keeps 16B align)
            code.extend_from_slice(&[0x48, 0x89, 0x04, 0x24]); // mov [rsp], rax
            code.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
            let jnz_dis1 = code.len();
            code.extend_from_slice(&[0x75, 0x00]); // jnz after_dis1
            code.push(0xBE);
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0x8B, 0x5E, 112]);
            code.extend_from_slice(&[0x89, 0xD8, 0x83, 0xE8, 1, 0x83, 0xE0, 15, 0xC1, 0xE0, 6]);
            code.extend_from_slice(&[0x48, 0x8D, 0xB0]);
            code.extend_from_slice(&((os_world_vaddr + NVME_SQE_RING_OFFSET) as u32).to_le_bytes());
            code.extend_from_slice(&[0x48, 0x8D, 0xB8]);
            code.extend_from_slice(&(nvme_iosq_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0xB9, 8, 0, 0, 0, 0xF3, 0x48, 0xA5]);
            code.extend_from_slice(&[0x48, 0x8B, 0x55, state_off_bar0 as u8]);
            code.extend_from_slice(&[0x48, 0x8B, 0x4D, state_off_db_stride as u8]);
            code.extend_from_slice(&[0x48, 0x8D, 0x94, 0x4A]);
            code.extend_from_slice(&0x1000u32.to_le_bytes());
            code.extend_from_slice(&[0x89, 0x1A]);
            let after_dis1 = code.len();
            code[jnz_dis1 + 1] = ((after_dis1 - (jnz_dis1 + 2)) as i8) as u8;
            // SUBMIT #2
            code.push(0xBF);
            code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
            code.push(0xBE);
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0xBA, 3, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 24, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 32, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 56, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 64]);
            code.extend_from_slice(&(runtime_dma_vaddr as u32).to_le_bytes());
            let call_sub2 = cur_vaddr(&code);
            emit_call_rel32(&mut code, call_sub2, os_step_vaddr);
            code.extend_from_slice(&[0x48, 0x8B, 0x04, 0x24]); // mov rax, [rsp] (stale stack token!)
            code.extend_from_slice(&[0x48, 0x83, 0xC4, 16]); // add rsp, 16
        }

        if m.submit_reuse_saved_status_across_loop {
            // Save SubmitStatus in r12, discharge SUBMIT #1 cleanly, spin through a loop back-edge,
            // then try to test r12 instead of fresh rax on SUBMIT #2!
            code.extend_from_slice(&[0x49, 0x89, 0xC4]); // mov r12, rax
            code.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
            let jnz_dis1 = code.len();
            code.extend_from_slice(&[0x75, 0x00]); // jnz after_dis1
            code.push(0xBE);
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0x8B, 0x5E, 112]);
            code.extend_from_slice(&[0x89, 0xD8, 0x83, 0xE8, 1, 0x83, 0xE0, 15, 0xC1, 0xE0, 6]);
            code.extend_from_slice(&[0x48, 0x8D, 0xB0]);
            code.extend_from_slice(&((os_world_vaddr + NVME_SQE_RING_OFFSET) as u32).to_le_bytes());
            code.extend_from_slice(&[0x48, 0x8D, 0xB8]);
            code.extend_from_slice(&(nvme_iosq_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0xB9, 8, 0, 0, 0, 0xF3, 0x48, 0xA5]);
            code.extend_from_slice(&[0x48, 0x8B, 0x55, state_off_bar0 as u8]);
            code.extend_from_slice(&[0x48, 0x8B, 0x4D, state_off_db_stride as u8]);
            code.extend_from_slice(&[0x48, 0x8D, 0x94, 0x4A]);
            code.extend_from_slice(&0x1000u32.to_le_bytes());
            code.extend_from_slice(&[0x89, 0x1A]);
            let after_dis1 = code.len();
            code[jnz_dis1 + 1] = ((after_dis1 - (jnz_dis1 + 2)) as i8) as u8;
            // Loop back-edge (`spin: dec r13; jnz spin`) scrubs r12!
            let spin_pos = code.len();
            code.extend_from_slice(&[0x49, 0xFF, 0xCD]); // dec r13
            let rel_spin = (spin_pos as isize - (code.len() as isize + 2)) as i8;
            code.extend_from_slice(&[0x75, rel_spin as u8]); // jnz spin
            // SUBMIT #2 then overwrite rax with stale r12!
            code.push(0xBF);
            code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
            code.push(0xBE);
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0xBA, 3, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 24, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 32, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 56, 1, 0, 0, 0]);
            code.extend_from_slice(&[0x48, 0xC7, 0x46, 64]);
            code.extend_from_slice(&(runtime_dma_vaddr as u32).to_le_bytes());
            let call_sub2 = cur_vaddr(&code);
            emit_call_rel32(&mut code, call_sub2, os_step_vaddr);
            code.extend_from_slice(&[0x4C, 0x89, 0xE0]); // mov rax, r12
        }

        if m.submit_load_tail_before_check {
            // Load new_tail BEFORE checking rax == 0!
            code.push(0xBE); // mov esi, io_buf_vaddr
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0x8B, 0x5E, 112]); // mov ebx, [rsi + 112]
        }

        if m.submit_movzx_al_status {
            // Narrowing zero-extension `movzx rax, al` MUST invalidate 64-bit SubmitStatus token!
            code.extend_from_slice(&[0x48, 0x0F, 0xB6, 0xC0]);
        }
        if m.submit_movsxd_eax_status {
            // Sign-extension `movsxd rax, eax` MUST invalidate 64-bit SubmitStatus token!
            code.extend_from_slice(&[0x48, 0x63, 0xC0]);
        }
        if m.submit_movsx_ax_status {
            // Sign-extension `movsx rax, ax` MUST invalidate 64-bit SubmitStatus token!
            code.extend_from_slice(&[0x48, 0x0F, 0xBF, 0xC0]);
        }

        if m.submit_test_32bit {
            code.extend_from_slice(&[0x85, 0xC0]); // 32-bit test eax, eax (FORBIDDEN!)
        } else {
            code.extend_from_slice(&[0x48, 0x85, 0xC0]); // 64-bit test rax, rax
        }

        let jnz_submit_pos = code.len();
        if m.submit_jnz_to_nop {
            code.extend_from_slice(&[0x90, 0x90]); // nop; nop instead of jnz!
        } else if m.submit_jnz_to_js {
            code.extend_from_slice(&[0x78, 0x00]); // js rel8 (FORBIDDEN!)
        } else {
            code.extend_from_slice(&[0x75, 0x00]); // jnz rel8 (patched to skip_submit)
        }

        let mut jz_skip_sq1_sibling_pos: Option<usize> = None;
        if m.submit_sibling_branch_skips_sq1 {
            // Feasible sibling branch on `rax == 0` that skips SQ1 doorbell while other branch rings it!
            code.extend_from_slice(&[0x4D, 0x85, 0xE4]); // test r12, r12
            jz_skip_sq1_sibling_pos = Some(code.len());
            code.extend_from_slice(&[0x74, 0x00]); // jz skip_submit
        }

        // Strictly on rax == 0:
        if !m.submit_load_tail_before_check {
            code.push(0xBE); // mov esi, io_buf_vaddr
            code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0x8B, 0x5E, 112]); // mov ebx, [rsi + 112] (new_tail)
        }
        code.extend_from_slice(&[0x89, 0xD8]); // mov eax, ebx
        code.extend_from_slice(&[0x83, 0xE8, 1]); // sub eax, 1
        code.extend_from_slice(&[0x83, 0xE0, 15]); // and eax, 15
        code.extend_from_slice(&[0xC1, 0xE0, 6]); // shl eax, 6 (* 64)
        // lea rsi, [rax + os_world_vaddr + 8192 + 64]
        code.extend_from_slice(&[0x48, 0x8D, 0xB0]);
        code.extend_from_slice(&((os_world_vaddr + NVME_SQE_RING_OFFSET) as u32).to_le_bytes());
        // lea rdi, [rax + nvme_iosq_vaddr]
        code.extend_from_slice(&[0x48, 0x8D, 0xB8]);
        code.extend_from_slice(&(nvme_iosq_vaddr as u32).to_le_bytes());
        code.extend_from_slice(&[0xB9, 8, 0, 0, 0]); // mov ecx, 8
        code.extend_from_slice(&[0xF3, 0x48, 0xA5]); // rep movsq (exact 64B SQE copy!)
        // Write SQ1 doorbell ONCE: [bar0 + 0x1000 + 2*db_stride] = ebx (new_tail)
        code.extend_from_slice(&[0x48, 0x8B, 0x55, state_off_bar0 as u8]); // mov rdx, [rbp + 0x08]
        code.extend_from_slice(&[0x48, 0x8B, 0x4D, state_off_db_stride as u8]); // mov rcx, [rbp + 0x10]
        code.extend_from_slice(&[0x48, 0x8D, 0x94, 0x4A]); // lea rdx, [rdx + rcx*2 + 0x1000]
        code.extend_from_slice(&0x1000u32.to_le_bytes());
        code.extend_from_slice(&[0x89, 0x1A]); // mov dword ptr [rdx], ebx

        let skip_submit_pos = code.len();
        if !m.submit_jnz_to_nop {
            let rel = (skip_submit_pos - (jnz_submit_pos + 2)) as i8;
            code[jnz_submit_pos + 1] = rel as u8;
        }
        if let Some(p) = jz_skip_sq1_sibling_pos {
            let rel = (skip_submit_pos - (p + 2)) as i8;
            code[p + 1] = rel as u8;
        }

        // --- CQ1 POLL & ACK TX ---
        let poll_loop_pos = code.len();
        if !m.poll_skip_cqe_copy {
            // mov eax, os_world_vaddr; mov eax, [rax + 8192 + 16] (cq_head)
            code.push(0xB8);
            code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
            code.extend_from_slice(&[0x8B, 0x80]);
            code.extend_from_slice(&(NVME_CQ_HEAD_OFFSET as u32).to_le_bytes());
            code.extend_from_slice(&[0x83, 0xE0, 15]); // and eax, 15
            code.extend_from_slice(&[0xC1, 0xE0, 4]); // shl eax, 4 (* 16)
            // lea rsi, [rax + nvme_iocq_vaddr]
            code.extend_from_slice(&[0x48, 0x8D, 0xB0]);
            code.extend_from_slice(&(nvme_iocq_vaddr as u32).to_le_bytes());
            // lea rdi, [rax + os_world_vaddr + 8192 + 1088]
            code.extend_from_slice(&[0x48, 0x8D, 0xB8]);
            code.extend_from_slice(&((os_world_vaddr + NVME_CQE_RING_OFFSET) as u32).to_le_bytes());
            // movsq; movsq (exact 16B CQE ingress copy!)
            code.extend_from_slice(&[0x48, 0xA5, 0x48, 0xA5]);
            if m.poll_double_cqe_copy {
                // Repeat a third movsq after 16B copy already finished -> MUST FAIL CLOSED!
                code.extend_from_slice(&[0x48, 0xA5]);
            }
            if m.poll_intervening_call_after_cqe_copy {
                let p = cur_vaddr(&code);
                emit_call_rel32(&mut code, p, fn_noop_helper_vaddr);
            }
            if m.poll_intervening_dma_write_after_cqe_copy {
                // Write to runtime_dma_vaddr between CQE copy and POLL -> MUST FAIL CLOSED!
                code.push(0xB8);
                code.extend_from_slice(&(runtime_dma_vaddr as u32).to_le_bytes());
                code.extend_from_slice(&[0x48, 0xC7, 0x00, 0, 0, 0, 0]);
            }
        }

        code.push(0xBF); // mov edi, os_world_vaddr
        code.extend_from_slice(&(os_world_vaddr as u32).to_le_bytes());
        code.push(0xBE); // mov esi, io_buf_vaddr
        code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
        code.extend_from_slice(&[0xBA, 3, 0, 0, 0]); // mov edx, 3 (EVENT_NVME)
        code.extend_from_slice(&[0x48, 0xC7, 0x46, 24, 2, 0, 0, 0]); // mov qword ptr [rsi + 24], 2 (POLL)
        let call_poll_vaddr = cur_vaddr(&code);
        emit_call_rel32(&mut code, call_poll_vaddr, os_step_vaddr);

        // Status check: ring CQ1 doorbell ONLY on rax == 0 || rax == -96 (NEVER 1 or -30)!
        let jz_ack_pos: Option<usize>;
        let mut je_neg96_pos: Option<usize> = None;
        let mut je_one_ack_pos: Option<usize> = None;
        let jmp_done_pos: usize;

        if m.poll_ack_on_stale_one {
            // Bug: acknowledges on rax == 0 || rax == -96 || rax == 1!
            code.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
            jz_ack_pos = Some(code.len());
            code.extend_from_slice(&[0x74, 0x00]); // jz ack_cq1
            code.extend_from_slice(&[0x48, 0x83, 0xF8, (-96i8) as u8]); // cmp rax, -96
            je_neg96_pos = Some(code.len());
            code.extend_from_slice(&[0x74, 0x00]); // je ack_cq1
            code.extend_from_slice(&[0x48, 0x83, 0xF8, 1]); // cmp rax, 1
            je_one_ack_pos = Some(code.len());
            code.extend_from_slice(&[0x74, 0x00]); // je ack_cq1 (FORBIDDEN!)
            jmp_done_pos = code.len();
            code.extend_from_slice(&[0xEB, 0x00]); // jmp poll_done
        } else if m.poll_skip_neg96 {
            // Bug: forgets to ack CQ1 doorbell on rax == -96!
            code.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
            jz_ack_pos = Some(code.len());
            code.extend_from_slice(&[0x74, 0x00]); // jz ack_cq1
            jmp_done_pos = code.len();
            code.extend_from_slice(&[0xEB, 0x00]); // jmp poll_done
        } else {
            code.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
            jz_ack_pos = Some(code.len());
            code.extend_from_slice(&[0x74, 0x00]); // jz ack_cq1
            code.extend_from_slice(&[0x48, 0x83, 0xF8, (-96i8) as u8]); // cmp rax, -96
            je_neg96_pos = Some(code.len());
            code.extend_from_slice(&[0x74, 0x00]); // je ack_cq1
            code.extend_from_slice(&[0x48, 0x83, 0xF8, 1]); // cmp rax, 1
            let rel_loop = (poll_loop_pos as isize - (code.len() as isize + 2)) as i8;
            code.extend_from_slice(&[0x74, rel_loop as u8]); // je poll_loop
            jmp_done_pos = code.len();
            code.extend_from_slice(&[0xEB, 0x00]); // jmp poll_done (e.g. -30 denied -> no doorbell)
        }

        let ack_cq1_pos = code.len();
        if let Some(p) = jz_ack_pos {
            code[p + 1] = ((ack_cq1_pos - (p + 2)) as i8) as u8;
        }
        if let Some(p) = je_neg96_pos {
            code[p + 1] = ((ack_cq1_pos - (p + 2)) as i8) as u8;
        }
        if let Some(p) = je_one_ack_pos {
            code[p + 1] = ((ack_cq1_pos - (p + 2)) as i8) as u8;
        }
        let mut jz_skip_cq1_sibling_pos: Option<usize> = None;
        if m.poll_sibling_branch_skips_cq1 {
            // Feasible sibling branch on ack path that skips CQ1 doorbell while other rings it!
            code.extend_from_slice(&[0x4D, 0x85, 0xE4]); // test r12, r12
            jz_skip_cq1_sibling_pos = Some(code.len());
            code.extend_from_slice(&[0x74, 0x00]); // jz poll_done
        }
        // Load [io_buf + 104], write [bar0 + 0x1000 + 3*db_stride] ONCE!
        code.push(0xBE); // mov esi, io_buf_vaddr
        code.extend_from_slice(&(io_buf_vaddr as u32).to_le_bytes());
        code.extend_from_slice(&[0x8B, 0x46, 104]); // mov eax, [rsi + 104]
        code.extend_from_slice(&[0x48, 0x8B, 0x55, state_off_bar0 as u8]); // mov rdx, [rbp + 0x08]
        code.extend_from_slice(&[0x48, 0x8B, 0x4D, state_off_db_stride as u8]); // mov rcx, [rbp + 0x10]
        code.extend_from_slice(&[0x48, 0x8D, 0x0C, 0x49]); // lea rcx, [rcx + rcx*2] (3 * db_stride)
        code.extend_from_slice(&[0x48, 0x8D, 0x94, 0x0A]); // lea rdx, [rdx + rcx + 0x1000]
        code.extend_from_slice(&0x1000u32.to_le_bytes());
        code.extend_from_slice(&[0x89, 0x02]); // mov dword ptr [rdx], eax

        let poll_done_pos = code.len();
        code[jmp_done_pos + 1] = ((poll_done_pos - (jmp_done_pos + 2)) as i8) as u8;
        if let Some(p) = jz_skip_cq1_sibling_pos {
            code[p + 1] = ((poll_done_pos - (p + 2)) as i8) as u8;
        }

        if m.misaligned_rsp_at_os_step {
            code.push(0x58); // pop rax (balances stack for helper audit so misalignment test hits os_step!)
        }
        if !m.helper_unbalanced_ret {
            code.push(0x5B); // pop rbx
        }
        code.push(0xC3); // ret

        // 6. Terminal poweroff & 32-vector IDT fault handler stub
        let poweroff_vaddr = cur_vaddr(&code);
        code.extend_from_slice(&[0xFA, 0xF4, 0xEB, 0xFC]); // cli; hlt; jmp -4

        let idt_handler_vaddr = cur_vaddr(&code);
        if m.idt_uses_iretq {
            code.extend_from_slice(&[0x48, 0xCF]); // iretq (FORBIDDEN!)
        } else {
            let p = cur_vaddr(&code);
            emit_jmp_rel32(&mut code, p, poweroff_vaddr);
        }

        // Patch forward call/jmp targets inside bridge code.
        let patch_rel32 = |buf: &mut [u8], pos: usize, target: u64| {
            let insn_next = rx_base + (pos as u64) + 5;
            let disp = i32::try_from((target as i64) - (insn_next as i64)).expect("rel32 fits");
            buf[pos + 1..pos + 5].copy_from_slice(&disp.to_le_bytes());
        };
        patch_rel32(&mut code, boot_call_mmio_pos, fn_map_mmio_vaddr);
        patch_rel32(&mut code, rt_call_exec_pos, fn_nvme_exec_vaddr);
        patch_rel32(&mut code, rt_jmp_poweroff_pos, poweroff_vaddr);
        if let Some(p) = rt_call_mmio_pos {
            patch_rel32(&mut code, p, fn_map_mmio_vaddr);
        }

        // Assemble ELF64 with PT_LOAD[0] (RX) + PT_LOAD[1] (RW with static W^X PTs + GDT + IDT).
        let rx_file_off: u64 = PAGE_SIZE;
        let rw_file_off: u64 = rx_file_off + rx_size;
        let total_file_len = (rw_file_off + rw_filesz) as usize;
        let mut elf = vec![0u8; total_file_len];

        // ELF64 header
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        elf[24..32].copy_from_slice(&rx_base.to_le_bytes()); // e_entry
        elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&2u16.to_le_bytes());

        // PHDR 0: RX PT_LOAD
        let ph0 = ELF64_EHDR_SIZE;
        elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
        elf[ph0 + 8..ph0 + 16].copy_from_slice(&rx_file_off.to_le_bytes());
        elf[ph0 + 16..ph0 + 24].copy_from_slice(&rx_base.to_le_bytes());
        elf[ph0 + 24..ph0 + 32].copy_from_slice(&rx_base.to_le_bytes());
        elf[ph0 + 32..ph0 + 40].copy_from_slice(&rx_size.to_le_bytes());
        elf[ph0 + 40..ph0 + 48].copy_from_slice(&rx_size.to_le_bytes());
        elf[ph0 + 48..ph0 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        // PHDR 1: RW PT_LOAD (static PTs + GDT/IDT file-backed, runtime buffers/stack in BSS)
        let ph1 = ph0 + usize::from(ELF64_PHENTSIZE);
        elf[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
        elf[ph1 + 8..ph1 + 16].copy_from_slice(&rw_file_off.to_le_bytes());
        elf[ph1 + 16..ph1 + 24].copy_from_slice(&rw_base.to_le_bytes());
        elf[ph1 + 24..ph1 + 32].copy_from_slice(&rw_base.to_le_bytes());
        elf[ph1 + 32..ph1 + 40].copy_from_slice(&rw_filesz.to_le_bytes());
        elf[ph1 + 40..ph1 + 48].copy_from_slice(&rw_memsz.to_le_bytes());
        elf[ph1 + 48..ph1 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        // Fill RX segment with 0xCC trap sled, then write bridge + linked root (caller + embedded child)
        let rx_start = rx_file_off as usize;
        elf[rx_start..rx_start + rx_size as usize].fill(0xCC);
        elf[rx_start..rx_start + code.len()].copy_from_slice(&code);

        let root_caller_code = [0x48u8, 0x31, 0xC0, 0xC3]; // xor rax, rax; ret
        let cap_child_code = [0x48u8, 0x31, 0xC0, 0xC3];
        let os_step_off = rx_start + (os_step_vaddr - rx_base) as usize;
        elf[os_step_off..os_step_off + root_caller_code.len()].copy_from_slice(&root_caller_code);
        let cap_off = rx_start + (cap_child_vaddr - rx_base) as usize;
        elf[cap_off..cap_off + cap_child_code.len()].copy_from_slice(&cap_child_code);

        // Populate 4-level static W^X page tables at rw_file_off
        let write_rw_u64 = |buf: &mut [u8], vaddr: u64, val: u64| {
            let off = rw_file_off as usize + (vaddr - rw_base) as usize;
            buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
        };
        let write_rw_u16 = |buf: &mut [u8], vaddr: u64, val: u16| {
            let off = rw_file_off as usize + (vaddr - rw_base) as usize;
            buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
        };
        let write_rw_u32 = |buf: &mut [u8], vaddr: u64, val: u32| {
            let off = rw_file_off as usize + (vaddr - rw_base) as usize;
            buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
        };

        // PML4[0] -> PDPT, PDPT[0] -> PD, PD[1] (0x0020_0000..0x0040_0000) -> PT
        write_rw_u64(&mut elf, pml4_vaddr, pdpt_vaddr | PTE_PRESENT_BIT | PTE_WRITABLE_BIT);
        write_rw_u64(&mut elf, pdpt_vaddr, pd_vaddr | PTE_PRESENT_BIT | PTE_WRITABLE_BIT);
        write_rw_u64(&mut elf, pd_vaddr + 8, pt_vaddr | PTE_PRESENT_BIT | PTE_WRITABLE_BIT);

        // PT[0..512] covers 0x0020_0000..0x0040_0000 in 4 KiB pages
        let total_pages = ((stack_top - rx_base) / PAGE_SIZE) as usize;
        for p_idx in 0..total_pages {
            let page_va = rx_base + (p_idx as u64) * PAGE_SIZE;
            if page_va == stack_guard_vaddr {
                // Unmapped P=0 stack guard!
                write_rw_u64(&mut elf, pt_vaddr + (p_idx as u64) * 8, 0);
            } else if page_va < rw_base {
                // Strictly RX: P=1, RW=0, NX=0
                write_rw_u64(&mut elf, pt_vaddr + (p_idx as u64) * 8, page_va | PTE_PRESENT_BIT);
            } else if page_va == gdt_idt_page && m.non_identity_mapped_idt_page {
                // Non-identity physical backing (`paddr != page_va`) on GDT/IDT page -> MUST FAIL CLOSED!
                write_rw_u64(
                    &mut elf,
                    pt_vaddr + (p_idx as u64) * 8,
                    (page_va + PAGE_SIZE) | PTE_PRESENT_BIT | PTE_WRITABLE_BIT | PTE_NX_BIT,
                );
            } else {
                // Strictly RW+NX: P=1, RW=1, NX=1
                write_rw_u64(
                    &mut elf,
                    pt_vaddr + (p_idx as u64) * 8,
                    page_va | PTE_PRESENT_BIT | PTE_WRITABLE_BIT | PTE_NX_BIT,
                );
            }
        }

        // Populate GDT, GDTR, IDTR, and 32 IDT descriptors
        write_rw_u64(&mut elf, gdt_vaddr, 0); // null
        write_rw_u64(&mut elf, gdt_vaddr + 8, 0x00AF_9A00_0000_FFFF); // 0x0008: 64-bit Ring-0 code
        write_rw_u64(&mut elf, gdt_vaddr + 16, 0x00CF_9200_0000_FFFF); // 0x0010: Ring-0 writable data
        write_rw_u16(&mut elf, gdtr_vaddr, 23);
        write_rw_u64(&mut elf, gdtr_vaddr + 2, gdt_vaddr);
        write_rw_u16(&mut elf, idtr_vaddr, (IDT_ARCH_VECTOR_COUNT * 16 - 1) as u16);
        write_rw_u64(&mut elf, idtr_vaddr + 2, idt_vaddr);

        for vec_idx in 0..IDT_ARCH_VECTOR_COUNT {
            let d = idt_vaddr + (vec_idx as u64) * 16;
            write_rw_u16(&mut elf, d, (idt_handler_vaddr & 0xFFFF) as u16);
            write_rw_u16(&mut elf, d + 2, 0x0008);
            let off = rw_file_off as usize + (d + 4 - rw_base) as usize;
            elf[off] = 0x00; // ist = 0
            elf[off + 1] = 0x8E; // 64-bit interrupt gate, DPL=0, Present=1
            write_rw_u16(&mut elf, d + 6, ((idt_handler_vaddr >> 16) & 0xFFFF) as u16);
            write_rw_u32(&mut elf, d + 8, (idt_handler_vaddr >> 32) as u32);
            write_rw_u32(&mut elf, d + 12, 0);
        }

        let root_linked_len = (cap_child_vaddr + cap_child_code.len() as u64) - os_step_vaddr;
        let spec = ComposedNvmeBridgeSpec {
            bridge_rx_range: VaddrRange::new(rx_base, code.len() as u64),
            os_step_vaddr,
            root_rx_range: VaddrRange::new(os_step_vaddr, root_linked_len),
            admitted_nonroot_ranges: vec![VaddrRange::new(
                cap_child_vaddr,
                cap_child_code.len() as u64,
            )],
            // Non-padding body union strictly excludes 0xCC padding between caller and child!
            proven_body_ranges: vec![
                VaddrRange::new(os_step_vaddr, root_caller_code.len() as u64),
                VaddrRange::new(cap_child_vaddr, cap_child_code.len() as u64),
            ],
            allow_int3_trap_padding: true,
            pml4_vaddr,
            page_tables_range: VaddrRange::new(pml4_vaddr, 4 * PAGE_SIZE),
            gdt_idt_range: VaddrRange::new(gdt_idt_page, PAGE_SIZE),
            mmio_pt_pool_range: VaddrRange::new(mmio_pt_pool_vaddr, 4 * PAGE_SIZE),
            stack_guard_range: VaddrRange::new(stack_guard_vaddr, PAGE_SIZE),
            stack_range: VaddrRange::new(stack_vaddr, stack_len),
            os_world_vaddr,
            io_buf_vaddr,
            io_buf_len: PAGE_SIZE,
            bridge_state_range: VaddrRange::new(bridge_state_vaddr, PAGE_SIZE),
            runtime_dma_ranges: vec![VaddrRange::new(runtime_dma_vaddr, PAGE_SIZE)],
            nvme_iosq_vaddr,
            nvme_iocq_vaddr,
            nvme_admin_queues_range: VaddrRange::new(nvme_admin_vaddr, 2 * PAGE_SIZE),
            runtime_loop_entry_vaddr,
            state_off_nvme_bar0: state_off_bar0,
            state_off_nvme_db_stride: state_off_db_stride,
        };

        ComposedTestFixture {
            elf_bytes: elf,
            spec,
            expected_gdtr: gdtr_vaddr,
            expected_gdt_base: gdt_vaddr,
            expected_idtr: idtr_vaddr,
            expected_idt_base: idt_vaddr,
            expected_mode64_entry: mode64_entry_vaddr,
        }
    }

    #[test]
    fn step2_composed_nvme_bridge_positive_valid_elf_and_independent_ratchets() {
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation::default());
        let receipt = audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
            .expect("valid Step 2 composed NVMe PVH ELF must pass strict bridge audit");

        assert_eq!(receipt.elf_e_entry(), fx.spec.bridge_rx_range.start);
        assert_eq!(receipt.derived_mode64_entry_vaddr(), fx.expected_mode64_entry);
        assert_eq!(
            receipt.derived_pm32_boot_range(),
            VaddrRange::new(
                fx.spec.bridge_rx_range.start,
                fx.expected_mode64_entry - fx.spec.bridge_rx_range.start
            )
        );
        assert_eq!(receipt.derived_cr3_pml4_vaddr(), fx.spec.pml4_vaddr);
        assert_eq!(receipt.derived_gdtr_vaddr(), fx.expected_gdtr);
        assert_eq!(receipt.derived_gdt_base_vaddr(), fx.expected_gdt_base);
        assert_eq!(receipt.derived_idtr_vaddr(), fx.expected_idtr);
        assert_eq!(receipt.derived_idt_base_vaddr(), fx.expected_idt_base);
        assert_eq!(receipt.derived_idt_vector_count(), 32);
        assert_eq!(receipt.derived_idt_handler_vaddrs().len(), 32);
        assert!(receipt.boot_mmio_mapper_audited());
        assert!(receipt.boot_region_unreachable_from_runtime());
        assert_eq!(receipt.verified_submit_tx_count(), 1);
        assert_eq!(receipt.verified_poll_tx_count(), 1);
        assert_eq!(receipt.bridge_to_nonroot_subsystem_edges(), 0);
        assert_eq!(receipt.proven_body_bytes(), 8); // 4B root caller + 4B child (excludes 0xCC padding!)
        assert_eq!(receipt.unverified_rx_bytes(), 4 * PAGE_SIZE - 8);
        assert_eq!(receipt.hardware_assumptions().len(), 4);

        // Deterministic receipt digest
        let receipt_again = audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec).unwrap();
        assert_eq!(receipt.receipt_blake3(), receipt_again.receipt_blake3());

        // Build a larger predecessor ELF (+1 RX page) to test ALL 3 ratchet error codes independently!
        let fx_big = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            extra_rx_pad_pages: 1,
            ..Default::default()
        });
        let receipt_big = audit_composed_nvme_bridge(&fx_big.elf_bytes, &fx_big.spec)
            .expect("larger valid baseline ELF must audit cleanly");
        assert_eq!(
            receipt_big.unverified_rx_bytes(),
            receipt.unverified_rx_bytes() + PAGE_SIZE
        );

        let pred_big = PredecessorBaseline::from_composed_nvme_receipt("r5-step2", &receipt_big);

        // 1. Positive strict reduction: smaller candidate < predecessor <= ceiling
        let verdict = evaluate_composed_nvme_ratchets(
            &receipt,
            &pred_big,
            &RatchetPolicy {
                profile_id: "r5-step2".to_string(),
                frozen_ceiling: receipt_big.unverified_rx_bytes(),
                require_strict_reduction: true,
                expected_predecessor_baseline_blake3: pred_big.baseline_blake3,
            },
        )
        .expect("strict reduction must pass");
        assert!(verdict.strict_reduction_satisfied());
        assert_eq!(verdict.delta_vs_predecessor(), -(PAGE_SIZE as i64));

        // 2. Ceiling exceeded (even though candidate < predecessor!) -> E_RATCHET_CEILING_EXCEEDED
        let err_ceil = evaluate_composed_nvme_ratchets(
            &receipt,
            &pred_big,
            &RatchetPolicy {
                profile_id: "r5-step2".to_string(),
                frozen_ceiling: receipt.unverified_rx_bytes() - 1,
                require_strict_reduction: false,
                expected_predecessor_baseline_blake3: pred_big.baseline_blake3,
            },
        )
        .expect_err("ceiling breach must fail with E_RATCHET_CEILING_EXCEEDED");
        assert_eq!(err_ceil.code, E_RATCHET_CEILING_EXCEEDED);

        // 3. Predecessor regression (even though candidate <= ceiling!) -> E_RATCHET_UNVERIFIED_RX_REGRESSION
        let pred_small = PredecessorBaseline::from_composed_nvme_receipt("r5-step2", &receipt);
        let err_reg = evaluate_composed_nvme_ratchets(
            &receipt_big,
            &pred_small,
            &RatchetPolicy {
                profile_id: "r5-step2".to_string(),
                frozen_ceiling: receipt_big.unverified_rx_bytes() + PAGE_SIZE,
                require_strict_reduction: false,
                expected_predecessor_baseline_blake3: pred_small.baseline_blake3,
            },
        )
        .expect_err("regression above predecessor must fail with E_RATCHET_UNVERIFIED_RX_REGRESSION");
        assert_eq!(err_reg.code, E_RATCHET_UNVERIFIED_RX_REGRESSION);

        // 4. Equal unverified bytes with distinct image & require_strict_reduction -> E_RATCHET_STRICT_REDUCTION_REQUIRED
        let pred_equal_other_img = {
            let mut b = PredecessorBaseline::from_composed_nvme_receipt("r5-step2", &receipt);
            b.predecessor_image_blake3[0] ^= 0xFF;
            b.baseline_blake3 = PredecessorBaseline::compute_digest(
                &b.profile_id,
                &b.predecessor_image_blake3,
                &b.predecessor_witness_blake3,
                b.total_exec_mapped_bytes,
                b.proven_body_bytes,
                b.unverified_rx_bytes,
                b.bridge_to_nonroot_subsystem_edges,
            );
            b
        };
        let err_strict = evaluate_composed_nvme_ratchets(
            &receipt,
            &pred_equal_other_img,
            &RatchetPolicy {
                profile_id: "r5-step2".to_string(),
                frozen_ceiling: receipt.unverified_rx_bytes() + PAGE_SIZE,
                require_strict_reduction: true,
                expected_predecessor_baseline_blake3: pred_equal_other_img.baseline_blake3,
            },
        )
        .expect_err("non-strict equal bytes must fail with E_RATCHET_STRICT_REDUCTION_REQUIRED");
        assert_eq!(err_strict.code, E_RATCHET_STRICT_REDUCTION_REQUIRED);
    }

    #[test]
    fn step2_composed_nvme_bridge_rejects_submit_and_poll_tx_violations() {
        // SUBMIT negative 1: jnz -> nop; nop
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_jnz_to_nop: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("jnz->nop must fail")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        // SUBMIT negative 2: js instead of jnz (allows positive non-zero rc!)
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_jnz_to_js: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("js instead of jnz must fail")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        // SUBMIT negative 3: 32-bit test eax, eax instead of 64-bit test rax, rax
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_test_32bit: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("32-bit test eax,eax must fail")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        // SUBMIT negative 4: loading new_tail = [io_buf + 112] BEFORE status check
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_load_tail_before_check: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("pre-check new_tail load must fail")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        // POLL negative 1: ringing CQ1 doorbell on rax == 1 (stale/no-CQE)
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            poll_ack_on_stale_one: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("CQ1 doorbell on rax==1 must fail")
                .code,
            E_BRIDGE_POLL_TX_VIOLATION
        );

        // POLL negative 2: failing to ack CQ1 doorbell on rax == -96
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            poll_skip_neg96: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("missing CQ1 doorbell ack on rax==-96 must fail")
                .code,
            E_BRIDGE_POLL_TX_VIOLATION
        );

        // POLL negative 3: missing 16-byte CQE ingress copy before POLL call os_step
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            poll_skip_cqe_copy: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("missing CQE ingress copy must fail")
                .code,
            E_BRIDGE_POLL_TX_VIOLATION
        );
    }

    #[test]
    fn step2_composed_nvme_bridge_rejects_subsystem_call_forbidden_writes_and_mmio() {
        // Direct call to non-root child cap_arena -> E_BRIDGE_DIRECT_SUBSYSTEM_CALL
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            direct_call_nonroot: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("direct non-root subsystem call must fail")
                .code,
            E_BRIDGE_DIRECT_SUBSYSTEM_CALL
        );

        // Direct runtime write to cap_arena -> E_BRIDGE_FORBIDDEN_RUNTIME_WRITE
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            runtime_write_cap_arena: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("direct runtime write to cap_arena must fail")
                .code,
            E_BRIDGE_FORBIDDEN_RUNTIME_WRITE
        );

        // Direct runtime write to non-CQE nvme_state (sq_tail at +8) -> E_BRIDGE_FORBIDDEN_RUNTIME_WRITE
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            runtime_write_nvme_sq_tail: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("direct runtime write to non-CQE nvme_state must fail")
                .code,
            E_BRIDGE_FORBIDDEN_RUNTIME_WRITE
        );

        // Direct runtime overwrite of boot-immutable bar0 slot -> E_BRIDGE_FORBIDDEN_RUNTIME_WRITE
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            runtime_write_bar0_slot: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("runtime overwrite of bar0 slot must fail")
                .code,
            E_BRIDGE_FORBIDDEN_RUNTIME_WRITE
        );

        // Unauthorized runtime MMIO write to bar0 + 0x14 (NVMe CC) -> E_BRIDGE_UNAUTHORIZED_MMIO
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            runtime_unauth_mmio_cc: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("unauthorized runtime MMIO write must fail")
                .code,
            E_BRIDGE_UNAUTHORIZED_MMIO
        );
    }

    #[test]
    fn step2_composed_nvme_bridge_rejects_boot_idt_barrier_and_helper_ret_violations() {
        // Wrong CR3
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            wrong_cr3: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("wrong CR3 must fail")
                .code,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION
        );

        // Missing CR0.WP
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            drop_cr0_wp: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("missing CR0.WP must fail")
                .code,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION
        );

        // Missing EFER.NXE
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            drop_efer_nxe: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("missing EFER.NXE must fail")
                .code,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION
        );

        // IDT stub executing iretq
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            idt_uses_iretq: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("IDT iretq must fail")
                .code,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION
        );

        // Boot MMIO mapper missing PTE_NX bit 63
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            mmio_drop_nx: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("boot MMIO mapper without NX must fail")
                .code,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION
        );

        // Boot MMIO mapper reachable from runtime loop
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            runtime_calls_mmio_mapper: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("boot MMIO mapper reachable from runtime must fail")
                .code,
            E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME
        );

        // Recursive helper
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            helper_recursive: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("recursive helper must fail")
                .code,
            E_BRIDGE_UNSAFE_HELPER_RET
        );

        // Unbalanced helper stack on ret
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            helper_unbalanced_ret: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("unbalanced helper ret must fail")
                .code,
            E_BRIDGE_UNSAFE_HELPER_RET
        );

        // Helper overwriting [rsp] return slot
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            helper_overwrite_ret_slot: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                .expect_err("helper overwriting [rsp] return slot must fail")
                .code,
            E_BRIDGE_UNSAFE_HELPER_RET
        );
    }

    #[test]
    fn step2_astra62_blocker2_decoder_movzx_movsx_and_port_io_allowlist() {
        // Positive: allowlisted COM1 8-bit port I/O (`0x03FD` in, `0x03F8` out via `mov dl, 0xF8`) passes!
        let fx_ok = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            runtime_valid_com1_port_io: true,
            ..Default::default()
        });
        audit_composed_nvme_bridge(&fx_ok.elf_bytes, &fx_ok.spec)
            .expect("allowlisted COM1 port I/O must pass");

        // Blocker #2a: `movzx rax, al`, `movsxd rax, eax`, and `movsx rax, ax` MUST invalidate 64-bit SubmitStatus!
        for (name, mut_cfg) in [
            (
                "movzx rax, al",
                ComposedBridgeMutation {
                    submit_movzx_al_status: true,
                    ..Default::default()
                },
            ),
            (
                "movsxd rax, eax",
                ComposedBridgeMutation {
                    submit_movsxd_eax_status: true,
                    ..Default::default()
                },
            ),
            (
                "movsx rax, ax",
                ComposedBridgeMutation {
                    submit_movsx_ax_status: true,
                    ..Default::default()
                },
            ),
        ] {
            let fx = build_composed_nvme_test_fixture(mut_cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                    .expect_err(&format!("{name} must NOT preserve 64-bit SubmitStatus token"))
                    .code,
                E_BRIDGE_SUBMIT_TX_VIOLATION
            );
        }

        // Blocker #2b: `out dx, al` with unknown DX, disallowed port `0x0CF8`, or `mov dh, 0x0C` tamper -> FAIL CLOSED!
        for (name, mut_cfg) in [
            (
                "unknown dx",
                ComposedBridgeMutation {
                    runtime_out_unknown_dx: true,
                    ..Default::default()
                },
            ),
            (
                "disallowed port 0x0CF8",
                ComposedBridgeMutation {
                    runtime_out_disallowed_port: true,
                    ..Default::default()
                },
            ),
            (
                "mov dh tamper to 0x0CF8",
                ComposedBridgeMutation {
                    runtime_out_dh_tamper_to_pci: true,
                    ..Default::default()
                },
            ),
        ] {
            let fx = build_composed_nvme_test_fixture(mut_cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                    .expect_err(&format!("port output with {name} must fail closed"))
                    .code,
                E_BRIDGE_UNAUTHORIZED_MMIO
            );
        }
    }

    #[test]
    fn step2_astra62_blocker3_per_exec_tokens_per_path_notify_and_bound_cqe() {
        // Blocker #3a: saved SubmitStatus in callee-saved reg OR stack slot across second call cannot unlock SQ1!
        let fx_reg = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_reuse_saved_status_in_reg_across_call: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_reg.elf_bytes, &fx_reg.spec)
                .expect_err("saved SubmitStatus in reg across second call must fail")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        let fx_stk = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_reuse_saved_status_in_stack_across_call: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_stk.elf_bytes, &fx_stk.spec)
                .expect_err("saved SubmitStatus in stack slot across second call must fail")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        let fx_loop = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_reuse_saved_status_across_loop: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_loop.elf_bytes, &fx_loop.spec)
                .expect_err("saved SubmitStatus across loop back-edge must fail")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        // Blocker #3b: sibling branch skipping SQ1 on `rax == 0` or skipping CQ1 on ack status -> FAIL CLOSED!
        let fx_sub_skip = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_sibling_branch_skips_sq1: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_sub_skip.elf_bytes, &fx_sub_skip.spec)
                .expect_err("sibling branch skipping SQ1 on rax==0 must fail")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        let fx_poll_skip = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            poll_sibling_branch_skips_cq1: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_poll_skip.elf_bytes, &fx_poll_skip.spec)
                .expect_err("sibling branch skipping CQ1 on ack status must fail")
                .code,
            E_BRIDGE_POLL_TX_VIOLATION
        );

        // Blocker #3c: intervening call, intervening DMA write, or extra/double CQE copy -> FAIL CLOSED!
        for (name, mut_cfg) in [
            (
                "intervening helper call after CQE copy",
                ComposedBridgeMutation {
                    poll_intervening_call_after_cqe_copy: true,
                    ..Default::default()
                },
            ),
            (
                "intervening DMA write after CQE copy",
                ComposedBridgeMutation {
                    poll_intervening_dma_write_after_cqe_copy: true,
                    ..Default::default()
                },
            ),
            (
                "double/extra CQE copy",
                ComposedBridgeMutation {
                    poll_double_cqe_copy: true,
                    ..Default::default()
                },
            ),
        ] {
            let fx = build_composed_nvme_test_fixture(mut_cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                    .expect_err(&format!("{name} must fail closed"))
                    .code,
                E_BRIDGE_POLL_TX_VIOLATION
            );
        }
    }

    #[test]
    fn step2_astra62_blocker4_idt_identity_backing_and_mmio_mapper_dataflow() {
        // Blocker #4B: non-identity-mapped GDT/IDT page rejected BEFORE reading descriptors!
        let fx_idt = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            non_identity_mapped_idt_page: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_idt.elf_bytes, &fx_idt.spec)
                .expect_err("non-identity-mapped IDT page must fail closed")
                .code,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION
        );

        // Blocker #4C: unused pool_end immediate OR decoy `bts r11, 63` without NX on stored PTE -> FAIL CLOSED!
        let fx_pool = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            mmio_unused_pool_end_imm: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_pool.elf_bytes, &fx_pool.spec)
                .expect_err("boot MMIO mapper with unused pool_end immediate must fail closed")
                .code,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION
        );

        let fx_bts = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            mmio_decoy_bts_other_reg: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_bts.elf_bytes, &fx_bts.spec)
                .expect_err("boot MMIO mapper with decoy bts on unrelated reg must fail closed")
                .code,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION
        );
    }

    #[test]
    fn step2_astra62_blocker5_and_6_stack_preconditions_straddle_dma_prp1_and_single_gen() {
        // Blocker #5A: misaligned rsp (`rsp % 16 != 0`) or insufficient headroom into guard page -> FAIL CLOSED!
        let fx_align = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            misaligned_rsp_at_os_step: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_align.elf_bytes, &fx_align.spec)
                .expect_err("misaligned rsp at call os_step must fail closed")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        let fx_headroom = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            insufficient_stack_headroom_at_os_step: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_headroom.elf_bytes, &fx_headroom.spec)
                .expect_err("insufficient stack headroom at call os_step must fail closed")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );

        // Blocker #5B: straddling write `mov qword ptr [rsp + 4], rax` overlapping `[rsp + 8..+16)` -> FAIL CLOSED!
        let fx_straddle = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            helper_straddle_ret_slot: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_straddle.elf_bytes, &fx_straddle.spec)
                .expect_err("straddling write overlapping saved return slot must fail closed")
                .code,
            E_BRIDGE_UNSAFE_HELPER_RET
        );

        // Also directly test Phase 5 `classify_and_apply_runtime_store` full-width overlap detection
        // independently of Phase 4 (`mov [rsp - 4], rax` straddling `SavedRetAddr` at `[-8..0)`):
        let fx_base = build_composed_nvme_test_fixture(ComposedBridgeMutation::default());
        let mut rt_st = RuntimeState::entry(Some(fx_base.spec.bridge_state_range.start));
        rt_st.stack_slots.insert(-8, SymVal::SavedRetAddr);
        let mut tracker = RuntimeTxTracker {
            seen_submit_instances: BTreeSet::new(),
            verified_submit_instances: BTreeSet::new(),
            verified_submit_sites: BTreeSet::new(),
            seen_poll_instances: BTreeSet::new(),
            poll_instance_domains: BTreeMap::new(),
            verified_poll_sites: BTreeSet::new(),
        };
        let err_low_straddle = classify_and_apply_runtime_store(
            SymVal::StackPtr(-12),
            SymVal::Const(0),
            8,
            &mut rt_st,
            &fx_base.spec,
            &mut tracker,
            0x200100,
        )
        .expect_err("Phase 5 straddling store [-12..-4) overlapping [-8..0) must fail closed");
        assert_eq!(err_low_straddle.code, E_BRIDGE_UNSAFE_HELPER_RET);
        let err_inner_byte = classify_and_apply_runtime_store(
            SymVal::StackPtr(-5),
            SymVal::Const(0),
            1,
            &mut rt_st,
            &fx_base.spec,
            &mut tracker,
            0x200104,
        )
        .expect_err("Phase 5 partial 1-byte store [-5..-4) inside [-8..0) must fail closed");
        assert_eq!(err_inner_byte.code, E_BRIDGE_UNSAFE_HELPER_RET);

        // Blocker #5C: DMA PRP1 containment (unknown, unaligned, out-of-bounds, or nlb*4096 overflow) -> FAIL CLOSED!
        for (name, mut_cfg) in [
            (
                "unknown prp1",
                ComposedBridgeMutation {
                    submit_unknown_prp1: true,
                    ..Default::default()
                },
            ),
            (
                "unaligned prp1",
                ComposedBridgeMutation {
                    submit_unaligned_prp1: true,
                    ..Default::default()
                },
            ),
            (
                "out-of-bounds prp1 targeting os_world",
                ComposedBridgeMutation {
                    submit_oob_prp1: true,
                    ..Default::default()
                },
            ),
            (
                "nlb*4096 exceeding runtime_dma_ranges",
                ComposedBridgeMutation {
                    submit_nlb_overflows_dma_range: true,
                    ..Default::default()
                },
            ),
        ] {
            let fx = build_composed_nvme_test_fixture(mut_cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                    .expect_err(&format!("SUBMIT with {name} must fail closed"))
                    .code,
                E_BRIDGE_SUBMIT_TX_VIOLATION
            );
        }

        // Blocker #6: single-generation `audit_composed_nvme_bridge_for_image` propagates `image_generation()`
        // into BOTH `ComposedNvmeBridgeReceipt` and `RatchetVerdict` and binds it into digests!
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation::default());
        let img_gen1 = LoaderImage::<StaticPvh>::from_bytes(fx.elf_bytes.clone(), 1).expect("gen 1");
        let img_gen42 =
            LoaderImage::<StaticPvh>::from_bytes(fx.elf_bytes.clone(), 42).expect("gen 42");
        let r1 = audit_composed_nvme_bridge_for_image(&img_gen1, &fx.spec).expect("gen 1 audit");
        let r42 = audit_composed_nvme_bridge_for_image(&img_gen42, &fx.spec).expect("gen 42 audit");
        assert_eq!(r1.image_generation(), 1);
        assert_eq!(r42.image_generation(), 42);
        assert_ne!(
            r1.receipt_blake3(),
            r42.receipt_blake3(),
            "receipt digest must bind image_generation"
        );

        let fx_big = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            extra_rx_pad_pages: 1,
            ..Default::default()
        });
        let r_big = audit_composed_nvme_bridge(&fx_big.elf_bytes, &fx_big.spec).expect("big audit");
        let pred_big = PredecessorBaseline::from_composed_nvme_receipt("r5-step2-gen42", &r_big);
        let verdict = evaluate_composed_nvme_ratchets(
            &r42,
            &pred_big,
            &RatchetPolicy {
                profile_id: "r5-step2-gen42".to_string(),
                frozen_ceiling: r_big.unverified_rx_bytes(),
                require_strict_reduction: true,
                expected_predecessor_baseline_blake3: pred_big.baseline_blake3,
            },
        )
        .expect("ratchet verdict for gen 42 must succeed");
        assert_eq!(verdict.image_generation(), 42);
    }

    #[test]
    fn step2_final6_polish_xchg_rdx_tx_id_mmio_push16_and_partial_stos() {
        // Item #2: 8-bit/16-bit/32-bit XCHG & REX.B 0x90 / F3 41 90 soundness
        let fx_xchg_port = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            runtime_xchg_8bit_dh_al_port: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_xchg_port.elf_bytes, &fx_xchg_port.spec)
                .expect_err("8-bit xchg dh, al before out dx, al must fail closed")
                .code,
            E_BRIDGE_UNAUTHORIZED_MMIO
        );

        for (label, cfg) in [
            (
                "16-bit xchg ax, bx",
                ComposedBridgeMutation {
                    runtime_xchg_16bit_status: true,
                    ..Default::default()
                },
            ),
            (
                "32-bit xchg eax, ebx",
                ComposedBridgeMutation {
                    runtime_xchg_32bit_status: true,
                    ..Default::default()
                },
            ),
            (
                "REX.B 0x90 (xchg r8d, eax)",
                ComposedBridgeMutation {
                    runtime_xchg_rex_b_90_status: true,
                    ..Default::default()
                },
            ),
        ] {
            let fx = build_composed_nvme_test_fixture(cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                    .expect_err(&format!("{label} on SubmitStatus must fail closed"))
                    .code,
                E_BRIDGE_SUBMIT_TX_VIOLATION
            );
        }

        let fx_f3_90 = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            runtime_f3_rex_b_90: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_f3_90.elf_bytes, &fx_f3_90.spec)
                .expect_err("F3 41 90 must fail closed")
                .code,
            E_BRIDGE_UNCLASSIFIED_INSTRUCTION
        );

        // Item #3: unknown / out-of-range RDX at `call os_step` & monotonic tx_id epochs
        for (label, cfg) in [
            (
                "unknown RDX",
                ComposedBridgeMutation {
                    runtime_unknown_rdx_os_step: true,
                    ..Default::default()
                },
            ),
            (
                "out-of-range RDX=5",
                ComposedBridgeMutation {
                    runtime_oob_rdx_os_step: true,
                    ..Default::default()
                },
            ),
        ] {
            let fx = build_composed_nvme_test_fixture(cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                    .expect_err(&format!("call os_step with {label} must fail closed"))
                    .code,
                E_BRIDGE_SUBMIT_TX_VIOLATION
            );
        }
        let tx_e1 = compute_tx_instance_id(&[0x200100], 0x200200, 1);
        let tx_e2 = compute_tx_instance_id(&[0x200100], 0x200200, 2);
        assert_ne!(
            tx_e1, tx_e2,
            "monotonic tx_exec_epoch must produce distinct tx_instance_ids for identical (call_stack, pc)"
        );

        // Item #4: boot BAR0 MMIO mapper cursor ALU & PTE destination/level soundness
        for (label, cfg) in [
            (
                "or rcx, 0x1000 on PoolCursorBounded",
                ComposedBridgeMutation {
                    mmio_cursor_or_0x1000: true,
                    ..Default::default()
                },
            ),
            (
                "add rcx, 0x1000 on PoolCursorBounded",
                ComposedBridgeMutation {
                    mmio_cursor_add_0x1000: true,
                    ..Default::default()
                },
            ),
            (
                "bts rcx, 12 on PoolCursorBounded",
                ComposedBridgeMutation {
                    mmio_cursor_bts_12: true,
                    ..Default::default()
                },
            ),
            (
                "btr rcx, 12 on PoolCursorBounded",
                ComposedBridgeMutation {
                    mmio_cursor_btr_12: true,
                    ..Default::default()
                },
            ),
            (
                "32-bit zero-extending or ecx, 3 on PoolCursorBounded",
                ComposedBridgeMutation {
                    mmio_cursor_or_32bit: true,
                    ..Default::default()
                },
            ),
            (
                "non-zero displacement [r8 + rdx*8 + 8]",
                ComposedBridgeMutation {
                    mmio_store_nonzero_disp: true,
                    ..Default::default()
                },
            ),
            (
                "unmasked index [r8 + rsi*8]",
                ComposedBridgeMutation {
                    mmio_store_unmasked_index: true,
                    ..Default::default()
                },
            ),
            (
                "missing index [r8]",
                ComposedBridgeMutation {
                    mmio_store_missing_index: true,
                    ..Default::default()
                },
            ),
            (
                "2 MiB leaf PTE stored at PML4 level",
                ComposedBridgeMutation {
                    mmio_leaf_at_pml4: true,
                    ..Default::default()
                },
            ),
            (
                "2 MiB leaf PTE stored at PDPT level",
                ComposedBridgeMutation {
                    mmio_leaf_at_pdpt: true,
                    ..Default::default()
                },
            ),
        ] {
            let fx = build_composed_nvme_test_fixture(cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                    .expect_err(&format!("boot MMIO mapper with {label} must fail closed"))
                    .code,
                E_BRIDGE_BOOT_INVARIANT_VIOLATION
            );
        }

        // Item #5A: 16-bit PUSH/POP (0x66 0x50..0x5F and 0x66 0xFF /6) fail closed
        for (label, cfg) in [
            (
                "0x66 0x50 (push ax)",
                ComposedBridgeMutation {
                    runtime_push16_reg: true,
                    ..Default::default()
                },
            ),
            (
                "0x66 0xFF /6 (push ax)",
                ComposedBridgeMutation {
                    runtime_push16_ff6: true,
                    ..Default::default()
                },
            ),
        ] {
            let fx = build_composed_nvme_test_fixture(cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec)
                    .expect_err(&format!("{label} must fail closed"))
                    .code,
                E_BRIDGE_UNCLASSIFIED_INSTRUCTION
            );
        }

        // Item #5B: partial 1-byte `rep stosb` of 0 into `io[24]` invalidates `io[24]` to Unknown
        let fx_partial_stos = build_composed_nvme_test_fixture(ComposedBridgeMutation {
            submit_partial_stosb_io24: true,
            ..Default::default()
        });
        assert_eq!(
            audit_composed_nvme_bridge(&fx_partial_stos.elf_bytes, &fx_partial_stos.spec)
                .expect_err("partial 1-byte zero stosb into io[24] must invalidate io[24] and fail closed")
                .code,
            E_BRIDGE_SUBMIT_TX_VIOLATION
        );
    }

    #[test]
    fn step2_reaudit3_shift32_bar0_or16_and_boot64_std_rejected() {
        let fx = build_composed_nvme_test_fixture(ComposedBridgeMutation::default());
        assert!(
            audit_composed_nvme_bridge(&fx.elf_bytes, &fx.spec).is_ok(),
            "baseline composed bridge fixture must pass tightened Re-Audit #3 checks"
        );

        // 1. 32-bit x86 shifts mask the shift count to 5 bits (& 31), NOT 6 bits:
        //    `shl edx, 32` on Const(3) evaluates to Const(3), NEVER Const(0)!
        assert_eq!(
            apply_alu_imm(AluOp::Shl, SymVal::Const(3), 32, 4, &fx.spec),
            SymVal::Const(3),
            "32-bit SHL by 32 must mask count & 31 == 0 and preserve event 3"
        );
        assert_eq!(
            apply_alu_imm(AluOp::Shr, SymVal::Const(3), 32, 4, &fx.spec),
            SymVal::Const(3),
            "32-bit SHR by 32 must mask count & 31 == 0 and preserve event 3"
        );
        assert_eq!(
            apply_alu_imm(AluOp::Shl, SymVal::Const(3), 32, 8, &fx.spec),
            SymVal::Const(3u64 << 32),
            "64-bit SHL by 32 must use 6-bit mask (& 63)"
        );

        // 2. BAR0 mapper: Bar0Arg -> `and r, ~0x1fffff` -> Bar0Frame2M -> `or al, 0x9b` -> `bts r, 63`
        //    preserves Bar0Frame2M, while arbitrary constant `0x8000_0000_0000_009B` does NOT!
        let aligned = apply_mmio_alu_imm(MmioSym::Bar0Arg, AluOp::And, 0xFFFF_FFFF_FFE0_0000u64 as i64, 8, false);
        assert_eq!(aligned, MmioSym::Bar0Frame2M { flags: 0 });
        let with_low = apply_mmio_alu_imm(aligned, AluOp::Or, 0x9B, 1, false);
        let with_nx = apply_mmio_alu_imm(with_low, AluOp::Bts, 63, 8, false);
        assert_eq!(
            with_nx,
            MmioSym::Bar0Frame2M {
                flags: PTE_PRESENT_BIT | PTE_WRITABLE_BIT | 0x18 | PTE_PS_BIT | PTE_NX_BIT
            }
        );
        // Any non-flag OR on Bar0Frame2M (e.g. modifying physical frame bit 21) invalidates it:
        assert_eq!(
            apply_mmio_alu_imm(aligned, AluOp::Or, 0x0020_0000, 8, false),
            MmioSym::Unknown
        );
        // 32-bit OR on Bar0Frame2M zeros upper 32 bits -> must invalidate:
        assert_eq!(
            apply_mmio_alu_imm(aligned, AluOp::Or, 0x9B, 4, false),
            MmioSym::Unknown
        );

        // 3. End-to-end negative ELF controls for ALL THREE Astra Re-Audit #3 findings:
        for (label, cfg) in [
            (
                "STD (0xFD) in 64-bit boot prologue",
                ComposedBridgeMutation {
                    boot64_emit_std: true,
                    ..Default::default()
                },
            ),
            (
                "16-bit OR reg-reg laundering PoolCursorBounded into intermediate PTE",
                ComposedBridgeMutation {
                    mmio_cursor_or16_reg: true,
                    ..Default::default()
                },
            ),
            (
                "Pd 2 MiB leaf PTE unbound to Bar0Arg & ~0x1fffff",
                ComposedBridgeMutation {
                    mmio_leaf_unbound_const: true,
                    ..Default::default()
                },
            ),
        ] {
            let bad = build_composed_nvme_test_fixture(cfg);
            assert_eq!(
                audit_composed_nvme_bridge(&bad.elf_bytes, &bad.spec)
                    .expect_err(&format!("{label} must fail closed"))
                    .code,
                E_BRIDGE_BOOT_INVARIANT_VIOLATION
            );
        }
    }
}
