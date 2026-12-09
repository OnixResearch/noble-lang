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
        Self { code, message: message.into(), offending_vaddr: None, offending_target: None }
    }
    pub fn with_addrs(
        code: &'static str,
        message: impl Into<String>,
        offending_vaddr: Option<u64>,
        offending_target: Option<u64>,
    ) -> Self {
        Self { code, message: message.into(), offending_vaddr, offending_target }
    }
    fn at(code: &'static str, vaddr: u64, message: impl Into<String>) -> Self {
        Self::with_addrs(code, message, Some(vaddr), None)
    }
    fn edge(code: &'static str, vaddr: u64, target: u64, message: impl Into<String>) -> Self {
        Self::with_addrs(code, message, Some(vaddr), Some(target))
    }
}

macro_rules! bail_new {
    ($code:expr, $($arg:tt)+) => { return Err(BridgeAuditError::new($code, format!($($arg)+))) };
}
macro_rules! bail_at {
    ($code:expr, $v:expr, $($arg:tt)+) => { return Err(BridgeAuditError::at($code, $v, format!($($arg)+))) };
}
macro_rules! bail_edge {
    ($code:expr, $v:expr, $t:expr, $($arg:tt)+) => { return Err(BridgeAuditError::edge($code, $v, $t, format!($($arg)+))) };
}
macro_rules! ensure_new {
    ($cond:expr, $code:expr, $($arg:tt)+) => { if !($cond) { bail_new!($code, $($arg)+); } };
}
macro_rules! ensure_at {
    ($cond:expr, $code:expr, $v:expr, $($arg:tt)+) => { if !($cond) { bail_at!($code, $v, $($arg)+); } };
}
macro_rules! ensure_edge {
    ($cond:expr, $code:expr, $v:expr, $t:expr, $($arg:tt)+) => { if !($cond) { bail_edge!($code, $v, $t, $($arg)+); } };
}
macro_rules! impl_getters {
    ($ty:ty; copy { $($cf:ident : $ct:ty),* $(,)? } ref { $($rf:ident : $rt:ty),* $(,)? }) => {
        impl $ty {
            $(pub fn $cf(&self) -> $ct { self.$cf })*
            $(pub fn $rf(&self) -> &$rt { &self.$rf })*
        }
    };
}

fn hash_domain(domain: &str) -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    h
}
fn hash_u64(h: &mut blake3::Hasher, v: u64) { h.update(&v.to_le_bytes()); }
fn hash_str(h: &mut blake3::Hasher, s: &str) {
    hash_u64(h, s.len() as u64);
    h.update(s.as_bytes());
    h.update(&[0u8]);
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
    pub const fn new(start: u64, len: u64) -> Self { Self { start, len } }
    pub fn checked_end(&self) -> Option<u64> { range_end_checked(self.start, self.len) }
    pub fn contains_addr(&self, addr: u64) -> bool {
        self.checked_end().is_some_and(|end| self.len > 0 && self.start <= addr && addr < end)
    }
    fn to_half_open(self) -> Result<HalfOpenInterval, BridgeAuditError> {
        ensure_new!(self.len > 0, E_BRIDGE_INVALID_POLICY, "zero-length range at 0x{:x}", self.start);
        let hi = self.checked_end().ok_or_else(|| {
            BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("range [0x{:x}..+0x{:x}) overflowed u64", self.start, self.len))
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

impl_getters!(BridgeAuditWitness;
    copy {
        image_blake3: [u8; 32], image_generation: u64, pvh_boot_entry_vaddr: u64,
        os_step_vaddr: u64, decoded_bridge_insns: usize, reachable_bridge_insns: usize,
        bridge_to_root_edges: usize, bridge_to_nonroot_subsystem_edges: usize,
        total_exec_mapped_bytes: u64, total_exec_memsz_bytes: u64, total_exec_filesz_bytes: u64,
        proven_body_bytes: u64, unverified_rx_bytes: u64, witness_blake3: [u8; 32],
    }
    ref { bridge_rx_range: RxRange }
);

impl BridgeAuditWitness {
    fn compute_digest(&self) -> [u8; 32] {
        // Exhaustive destructuring (ZERO `..` wildcards!).
        let Self {
            image_blake3, image_generation, pvh_boot_entry_vaddr, os_step_vaddr,
            bridge_rx_range, decoded_bridge_insns, reachable_bridge_insns, bridge_to_root_edges,
            bridge_to_nonroot_subsystem_edges, total_exec_mapped_bytes, total_exec_memsz_bytes,
            total_exec_filesz_bytes, proven_body_bytes, unverified_rx_bytes,
            witness_blake3: _, _sealed: (),
        } = self;
        let mut h = hash_domain(BRIDGE_WITNESS_DOMAIN);
        h.update(image_blake3);
        for v in [
            *image_generation, *pvh_boot_entry_vaddr, *os_step_vaddr,
            bridge_rx_range.vaddr(), bridge_rx_range.len(),
        ] {
            hash_u64(&mut h, v);
        }
        h.update(&bridge_rx_range.range_blake3());
        for v in [
            *decoded_bridge_insns as u64, *reachable_bridge_insns as u64,
            *bridge_to_root_edges as u64, *bridge_to_nonroot_subsystem_edges as u64,
            *total_exec_mapped_bytes, *total_exec_memsz_bytes, *total_exec_filesz_bytes,
            *proven_body_bytes, *unverified_rx_bytes,
        ] {
            hash_u64(&mut h, v);
        }
        *h.finalize().as_bytes()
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
        let mut h = hash_domain(PREDECESSOR_BASELINE_DOMAIN);
        hash_str(&mut h, profile_id);
        h.update(predecessor_image_blake3);
        h.update(predecessor_witness_blake3);
        for v in [
            total_exec_mapped_bytes, proven_body_bytes, unverified_rx_bytes,
            bridge_to_nonroot_subsystem_edges as u64,
        ] {
            hash_u64(&mut h, v);
        }
        *h.finalize().as_bytes()
    }

    fn from_fields(
        profile_id: impl Into<String>,
        predecessor_image_blake3: [u8; 32],
        predecessor_witness_blake3: [u8; 32],
        total_exec_mapped_bytes: u64,
        proven_body_bytes: u64,
        unverified_rx_bytes: u64,
        bridge_to_nonroot_subsystem_edges: usize,
    ) -> Self {
        let profile_id = profile_id.into();
        let baseline_blake3 = Self::compute_digest(
            &profile_id, &predecessor_image_blake3, &predecessor_witness_blake3,
            total_exec_mapped_bytes, proven_body_bytes, unverified_rx_bytes,
            bridge_to_nonroot_subsystem_edges,
        );
        Self {
            profile_id, predecessor_image_blake3, predecessor_witness_blake3,
            total_exec_mapped_bytes, proven_body_bytes, unverified_rx_bytes,
            bridge_to_nonroot_subsystem_edges, baseline_blake3,
        }
    }

    /// Construct a `PredecessorBaseline` directly from a prior admitted [`BridgeAuditWitness`].
    pub fn from_witness(profile_id: impl Into<String>, witness: &BridgeAuditWitness) -> Self {
        Self::from_fields(
            profile_id, witness.image_blake3(), witness.witness_blake3(),
            witness.total_exec_mapped_bytes(), witness.proven_body_bytes(),
            witness.unverified_rx_bytes(), witness.bridge_to_nonroot_subsystem_edges(),
        )
    }

    /// Construct an authenticated [`PredecessorBaseline`] directly from a prior
    /// [`ComposedNvmeBridgeReceipt`].
    pub fn from_composed_nvme_receipt(
        profile_id: impl Into<String>,
        receipt: &ComposedNvmeBridgeReceipt,
    ) -> Self {
        Self::from_fields(
            profile_id, receipt.image_blake3(), receipt.receipt_blake3(),
            receipt.total_exec_mapped_bytes(), receipt.proven_body_bytes(),
            receipt.unverified_rx_bytes(), receipt.bridge_to_nonroot_subsystem_edges(),
        )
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

impl_getters!(RatchetVerdict;
    copy {
        image_generation: u64, candidate_image_blake3: [u8; 32], candidate_witness_blake3: [u8; 32],
        predecessor_baseline_blake3: [u8; 32], bridge_to_nonroot_subsystem_edges: usize,
        total_exec_mapped_bytes: u64, proven_body_bytes: u64, unverified_rx_bytes: u64,
        predecessor_unverified_rx_bytes: u64, frozen_ceiling: u64, delta_vs_predecessor: i64,
        strict_reduction_satisfied: bool, verdict_blake3: [u8; 32],
    }
    ref { profile_id: str }
);

impl RatchetVerdict {
    fn compute_digest(&self) -> [u8; 32] {
        // Exhaustive destructuring (ZERO `..` wildcards!).
        let Self {
            profile_id, image_generation, candidate_image_blake3, candidate_witness_blake3,
            predecessor_baseline_blake3, bridge_to_nonroot_subsystem_edges,
            total_exec_mapped_bytes, proven_body_bytes, unverified_rx_bytes,
            predecessor_unverified_rx_bytes, frozen_ceiling, delta_vs_predecessor,
            strict_reduction_satisfied, verdict_blake3: _, _sealed: (),
        } = self;
        let mut h = hash_domain(RATCHET_VERDICT_DOMAIN);
        hash_str(&mut h, profile_id);
        hash_u64(&mut h, *image_generation);
        h.update(candidate_image_blake3);
        h.update(candidate_witness_blake3);
        h.update(predecessor_baseline_blake3);
        for v in [
            *bridge_to_nonroot_subsystem_edges as u64, *total_exec_mapped_bytes,
            *proven_body_bytes, *unverified_rx_bytes, *predecessor_unverified_rx_bytes,
            *frozen_ceiling, *delta_vs_predecessor as u64,
        ] {
            hash_u64(&mut h, v);
        }
        h.update(&[u8::from(*strict_reduction_satisfied)]);
        *h.finalize().as_bytes()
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
    Fallthrough,
    DirectCall { disp32: i32, target: u64 },
    DirectJump { target: u64 },
    ConditionalBranch { target: u64 },
    FarJump32To64 { target: u64, selector: u16 },
    Terminator,
}

fn read_i8(bytes: &[u8], off: usize, vaddr: u64) -> Result<i8, BridgeAuditError> {
    read_byte_checked(bytes, off, vaddr, "rel8/imm8 operand").map(|b| b as i8)
}

fn read_i32_le_checked(bytes: &[u8], off: usize, vaddr: u64) -> Result<i32, BridgeAuditError> {
    read_u32_le(bytes, off)
        .map(|raw| raw as i32)
        .ok_or_else(|| BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated rel32/imm32 operand at 0x{vaddr:x}")))
}

fn checked_rel_target(insn_vaddr: u64, insn_len: usize, rel: i64) -> Result<u64, BridgeAuditError> {
    let next = insn_vaddr.checked_add(insn_len as u64).ok_or_else(|| {
        BridgeAuditError::at(E_BRIDGE_UNAPPROVED_EXIT_TARGET, insn_vaddr, format!("instruction next_vaddr overflow at 0x{insn_vaddr:x}"))
    })?;
    next.checked_add_signed(rel).ok_or_else(|| {
        BridgeAuditError::at(E_BRIDGE_UNAPPROVED_EXIT_TARGET, insn_vaddr, format!("relative branch target wraparound at 0x{insn_vaddr:x} (next=0x{next:x}, rel={rel})"))
    })
}

fn imm16_or_32_size(has_66: bool, rex_w: bool) -> usize {
    if has_66 && !rex_w { 2 } else { 4 }
}

fn slice_for_rx_range<'a>(image: &'a LoaderImage<StaticPvh>, range: &RxRange) -> Result<&'a [u8], BridgeAuditError> {
    ensure_new!(
        range.image_blake3() == image.image_blake3() && range.image_generation() == image.image_generation(),
        E_BRIDGE_INVALID_POLICY, "RxRange does not belong to the supplied LoaderImage<StaticPvh>"
    );
    let start = usize::try_from(range.file_offset()).map_err(|_| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "RxRange file_offset exceeds usize"))?;
    let len = usize::try_from(range.len()).map_err(|_| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "RxRange len exceeds usize"))?;
    let end = start.checked_add(len).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "RxRange file slice end overflow"))?;
    let slice = image.bytes().get(start..end).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "RxRange out of ELF file bounds"))?;
    ensure_new!(*blake3::hash(slice).as_bytes() == range.range_blake3(), E_BRIDGE_INVALID_POLICY, "RxRange BLAKE3 digest disagrees with LoaderImage bytes");
    Ok(slice)
}

/// Decode all x86-64 instructions inside `range` of `image` on exact instruction boundaries and
/// return every direct near `call rel32` (`0xE8`) instruction in exact PC order.
pub fn decode_direct_call_rel32_sites(
    image: &LoaderImage<StaticPvh>,
    range: &RxRange,
) -> Result<Vec<DecodedElfCallSite>, BridgeAuditError> {
    let slice = slice_for_rx_range(image, range)?;
    let base = range.vaddr();
    let mut off = 0usize;
    let mut sites = Vec::new();
    while off < slice.len() {
        let vaddr = base.checked_add(off as u64).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "decoded vaddr overflowed u64"))?;
        let insn = decode_detailed_insn(slice, off, vaddr, DecodeMode::Mode64)?;
        if let InsnControl::DirectCall { disp32, target } = insn.control() {
            let next_vaddr = vaddr.checked_add(insn.len as u64).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "call next_vaddr overflowed u64"))?;
            sites.push(DecodedElfCallSite { call_insn_vaddr: vaddr, next_vaddr, disp32, target_vaddr: target });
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
        BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("failed parsing ELF64 header from LoaderImage: {e:?}"))
    })?;
    let mut notes = Vec::new();
    for i in 0..usize::from(hdr.e_phnum) {
        let ph_off = (hdr.e_phoff as usize).checked_add(i * usize::from(ELF64_PHENTSIZE))
            .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "PHDR offset overflow"))?;
        let p_type = read_u32_le(bytes, ph_off).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "truncated PHDR p_type"))?;
        if p_type != PT_NOTE { continue; }
        let read_ph = |delta, name| read_u64_le(bytes, ph_off + delta).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("truncated PT_NOTE {name}")));
        let (p_offset, p_vaddr, p_paddr, p_filesz, p_memsz) = (
            read_ph(8, "p_offset")?, read_ph(16, "p_vaddr")?, read_ph(24, "p_paddr")?,
            read_ph(32, "p_filesz")?, read_ph(40, "p_memsz")?,
        );
        if p_filesz == 0 || p_memsz != p_filesz || p_paddr != p_vaddr { continue; }
        let (Some(vaddr_end), Ok(file_start), Ok(file_len)) = (range_end_checked(p_vaddr, p_filesz), usize::try_from(p_offset), usize::try_from(p_filesz)) else { continue; };
        let Some(note_bytes) = file_start.checked_add(file_len).and_then(|end| bytes.get(file_start..end)) else { continue; };

        let matches_exec_seg = image.pt_loads().iter().any(|seg| {
            (seg.p_flags & PF_X) != 0 && seg.p_filesz > 0
                && range_end_checked(seg.p_vaddr, seg.p_filesz).is_some_and(|seg_end| {
                    p_vaddr >= seg.p_vaddr && vaddr_end <= seg_end
                        && seg.p_offset.checked_add(p_vaddr - seg.p_vaddr) == Some(p_offset)
                })
        });
        if !matches_exec_seg { continue; }

        let mut xen_entries = Vec::new();
        let mut cur = 0usize;
        while cur + 12 <= note_bytes.len() {
            let namesz = read_u32_le(note_bytes, cur).unwrap_or(0) as usize;
            let descsz = read_u32_le(note_bytes, cur + 4).unwrap_or(0) as usize;
            let ntype = read_u32_le(note_bytes, cur + 8).unwrap_or(0);
            let Some((na, da)) = namesz.checked_add(3).map(|v| v & !3).zip(descsz.checked_add(3).map(|v| v & !3)) else { break; };
            let Some(name_start) = cur.checked_add(12) else { break; };
            let Some(desc_start) = name_start.checked_add(na) else { break; };
            let Some(next_cur) = desc_start.checked_add(da) else { break; };
            if next_cur > note_bytes.len() { break; }
            if ntype == XEN_ELFNOTE_PHYS32_ENTRY && namesz == 4 && descsz == 4 && &note_bytes[name_start..name_start + 4] == XEN_NOTE_OWNER {
                if let Some(entry32) = read_u32_le(note_bytes, desc_start) {
                    xen_entries.push(u64::from(entry32));
                }
            }
            cur = next_cur;
        }
        notes.push(VerifiedElfNoteSpan { vaddr_start: p_vaddr, vaddr_end, xen_phys32_entries: xen_entries });
    }
    Ok((hdr.e_entry, notes))
}

fn page_mapped_span(p_vaddr: u64, p_memsz: u64) -> Result<(u64, u64), BridgeAuditError> {
    ensure_new!(p_memsz > 0, E_BRIDGE_INVALID_POLICY, "cannot compute page-mapped span of empty segment");
    let vend = range_end_checked(p_vaddr, p_memsz).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "PT_LOAD p_vaddr + p_memsz overflow"))?;
    let page_start = (p_vaddr / PAGE_SIZE) * PAGE_SIZE;
    let page_end = ((vend - 1) / PAGE_SIZE).checked_add(1).and_then(|p| p.checked_mul(PAGE_SIZE))
        .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "PT_LOAD page_end overflowed u64"))?;
    Ok((page_start, page_end))
}

fn compute_canonical_union(mut intervals: Vec<HalfOpenInterval>) -> Result<(Vec<HalfOpenInterval>, u64), BridgeAuditError> {
    if intervals.is_empty() { return Ok((Vec::new(), 0)); }
    intervals.sort_by_key(|iv| (iv.lo, iv.hi));
    let out_len = merge_sorted_intervals_in_place(&mut intervals)
        .map_err(|e| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("interval merge failed: {e:?}")))?;
    intervals.truncate(out_len);
    let total = validate_canonical_intervals(&intervals)
        .map_err(|e| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("canonical interval validation failed: {e:?}")))?;
    Ok((intervals, total))
}

// ---------------------------------------------------------------------------
// Shared RX Layout, Coverage & Linear CFG Closure Helpers
// ---------------------------------------------------------------------------

struct ValidatedRxLayout {
    bridge_rx: RxRange,
    total_exec_filesz_bytes: u64,
    total_exec_memsz_bytes: u64,
    total_exec_mapped_bytes: u64,
    proven_body_bytes: u64,
    unverified_rx_bytes: u64,
    exec_mapped_spans: Vec<(&'static str, u64, u64)>,
}

fn verify_elf_entry_and_notes(
    image: &LoaderImage<StaticPvh>,
    expected_entry: u64,
    expected_label: &str,
) -> Result<(u64, Vec<VerifiedElfNoteSpan>), BridgeAuditError> {
    let (elf_e_entry, elf_notes) = parse_elf_notes_and_entry(image)?;
    ensure_edge!(
        elf_e_entry == expected_entry,
        E_BRIDGE_ENTRY_MISMATCH, elf_e_entry, expected_entry,
        "ELF e_entry 0x{elf_e_entry:x} disagrees with {expected_label} 0x{expected_entry:x}"
    );
    for note in &elf_notes {
        for &xen_entry in &note.xen_phys32_entries {
            ensure_edge!(
                xen_entry == expected_entry,
                E_BRIDGE_ENTRY_MISMATCH, xen_entry, expected_entry,
                "Xen PHYS32_ENTRY 0x{xen_entry:x} disagrees with {expected_label} 0x{expected_entry:x}"
            );
        }
    }
    Ok((elf_e_entry, elf_notes))
}

struct RxLayoutInput<'a> {
    bridge_rx_range: VaddrRange,
    os_step_vaddr: u64,
    root_rx_range: VaddrRange,
    admitted_nonroot_ranges: &'a [VaddrRange],
    proven_body_ranges: &'a [VaddrRange],
    allow_int3_trap_padding: bool,
    elf_notes: &'a [VerifiedElfNoteSpan],
}

fn validate_rx_layout_and_coverage(
    image: &LoaderImage<StaticPvh>,
    inp: &RxLayoutInput<'_>,
) -> Result<ValidatedRxLayout, BridgeAuditError> {
    let RxLayoutInput {
        bridge_rx_range, os_step_vaddr, root_rx_range, admitted_nonroot_ranges,
        proven_body_ranges, allow_int3_trap_padding, elf_notes,
    } = *inp;
    let bridge_rx = image.rx_range(bridge_rx_range.start, bridge_rx_range.len)
        .map_err(|e| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("bridge_rx_range invalid in LoaderImage: {e}")))?;
    let root_rx = image.rx_range(root_rx_range.start, root_rx_range.len)
        .map_err(|e| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("root_rx_range invalid in LoaderImage: {e}")))?;
    ensure_edge!(
        os_step_vaddr == root_rx.vaddr(),
        E_BRIDGE_INVALID_POLICY, os_step_vaddr, root_rx.vaddr(),
        "os_step_vaddr 0x{os_step_vaddr:x} must equal exact root_rx_range.start 0x{:x}", root_rx.vaddr()
    );
    ensure_ranges_disjoint(bridge_rx.vaddr(), bridge_rx.len(), root_rx.vaddr(), root_rx.len())
        .map_err(|e| BridgeAuditError::new(E_BRIDGE_OVERLAPPING_REGIONS, format!("bridge_rx_range overlaps root_rx_range: {e:?}")))?;
    let root_end = root_rx_range.checked_end()
        .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "root_rx_range end overflow"))?;

    let mut nonroot_rx_list: Vec<RxRange> = Vec::with_capacity(admitted_nonroot_ranges.len());
    for (idx, sub) in admitted_nonroot_ranges.iter().enumerate() {
        let sub_rx = image.rx_range(sub.start, sub.len)
            .map_err(|e| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("admitted_nonroot_ranges[{idx}] invalid in LoaderImage: {e}")))?;
        ensure_ranges_disjoint(bridge_rx.vaddr(), bridge_rx.len(), sub_rx.vaddr(), sub_rx.len())
            .map_err(|e| BridgeAuditError::new(E_BRIDGE_OVERLAPPING_REGIONS, format!("bridge_rx_range overlaps admitted_nonroot_ranges[{idx}]: {e:?}")))?;
        let sub_end = sub.checked_end()
            .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "nonroot range end overflow"))?;
        let disjoint_from_root = ensure_ranges_disjoint(root_rx.vaddr(), root_rx.len(), sub_rx.vaddr(), sub_rx.len()).is_ok();
        let strictly_embedded = sub.start > os_step_vaddr && sub_end <= root_end;
        ensure_new!(
            disjoint_from_root || strictly_embedded, E_BRIDGE_OVERLAPPING_REGIONS,
            "admitted_nonroot_ranges[{idx}] [0x{:x}..0x{sub_end:x}) improperly overlaps root_rx_range [0x{:x}..0x{root_end:x})",
            sub.start, root_rx.vaddr()
        );
        for (prev_idx, prev_rx) in nonroot_rx_list.iter().enumerate() {
            ensure_ranges_disjoint(prev_rx.vaddr(), prev_rx.len(), sub_rx.vaddr(), sub_rx.len())
                .map_err(|e| BridgeAuditError::new(E_BRIDGE_OVERLAPPING_REGIONS, format!("admitted_nonroot_ranges[{prev_idx}] overlaps admitted_nonroot_ranges[{idx}]: {e:?}")))?;
        }
        nonroot_rx_list.push(sub_rx);
    }

    ensure_new!(!proven_body_ranges.is_empty(), E_BRIDGE_INVALID_POLICY, "proven_body_ranges must include at least the certified root body");
    let mut graph_intervals = Vec::with_capacity(1 + admitted_nonroot_ranges.len());
    graph_intervals.push(root_rx_range.to_half_open()?);
    for sub in admitted_nonroot_ranges { graph_intervals.push(sub.to_half_open()?); }
    let (canonical_graph_union, _) = compute_canonical_union(graph_intervals)?;

    let mut proven_intervals = Vec::with_capacity(proven_body_ranges.len());
    for (idx, pr) in proven_body_ranges.iter().enumerate() {
        let pr_rx = image.rx_range(pr.start, pr.len)
            .map_err(|e| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("proven_body_ranges[{idx}] invalid in LoaderImage: {e}")))?;
        ensure_ranges_disjoint(bridge_rx.vaddr(), bridge_rx.len(), pr_rx.vaddr(), pr_rx.len())
            .map_err(|e| BridgeAuditError::new(E_BRIDGE_OVERLAPPING_REGIONS, format!("proven_body_ranges[{idx}] overlaps unverified bridge_rx_range: {e:?}")))?;
        let iv = pr.to_half_open()?;
        ensure_new!(
            interval_contained_in_canonical(iv.lo, iv.hi, &canonical_graph_union), E_BRIDGE_INVALID_POLICY,
            "proven_body_ranges[{idx}] [0x{:x}..0x{:x}) lies outside root_rx_range U admitted_nonroot_ranges", iv.lo, iv.hi
        );
        proven_intervals.push(iv);
    }
    let (_, proven_body_bytes) = compute_canonical_union(proven_intervals)?;

    let mut classified_code_intervals = Vec::with_capacity(2 + admitted_nonroot_ranges.len());
    classified_code_intervals.push(bridge_rx_range.to_half_open()?);
    classified_code_intervals.push(root_rx_range.to_half_open()?);
    for sub in admitted_nonroot_ranges { classified_code_intervals.push(sub.to_half_open()?); }
    let (canonical_code_union, _) = compute_canonical_union(classified_code_intervals)?;

    let mut classified_with_notes = canonical_code_union.clone();
    for note in elf_notes {
        for iv in &canonical_code_union {
            ensure_ranges_disjoint(iv.lo, iv.hi - iv.lo, note.vaddr_start, note.vaddr_end - note.vaddr_start)
                .map_err(|e| BridgeAuditError::new(E_BRIDGE_OVERLAPPING_REGIONS, format!("PT_NOTE [0x{:x}..0x{:x}) overlaps classified RX code [0x{:x}..0x{:x}): {e:?}", note.vaddr_start, note.vaddr_end, iv.lo, iv.hi)))?;
        }
        classified_with_notes.push(HalfOpenInterval { lo: note.vaddr_start, hi: note.vaddr_end });
    }
    let (canonical_classified_union, _) = compute_canonical_union(classified_with_notes)?;

    let (mut total_exec_filesz_bytes, mut total_exec_memsz_bytes, mut total_exec_mapped_bytes) = (0u64, 0u64, 0u64);
    let mut exec_mapped_spans = Vec::new();
    let elf_bytes = image.bytes();

    for seg in image.pt_loads() {
        if (seg.p_flags & PF_X) == 0 || seg.p_memsz == 0 { continue; }
        ensure_at!(
            seg.p_memsz <= seg.p_filesz, E_BRIDGE_UNCLASSIFIED_RX_BYTES, seg.p_vaddr + seg.p_filesz,
            "PF_X PT_LOAD at 0x{:x} has non-file-backed executable tail (p_memsz=0x{:x} > p_filesz=0x{:x})",
            seg.p_vaddr, seg.p_memsz, seg.p_filesz
        );
        let (page_lo, page_hi) = page_mapped_span(seg.p_vaddr, seg.p_memsz)?;
        let mapped_len = page_hi - page_lo;
        exec_mapped_spans.push(("pf_x_segment", page_lo, mapped_len));
        total_exec_filesz_bytes = total_exec_filesz_bytes.checked_add(seg.p_filesz).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec filesz sum overflow"))?;
        total_exec_memsz_bytes = total_exec_memsz_bytes.checked_add(seg.p_memsz).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec memsz sum overflow"))?;
        total_exec_mapped_bytes = total_exec_mapped_bytes.checked_add(mapped_len).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec mapped bytes sum overflow"))?;

        let seg_start = seg.p_vaddr;
        let seg_end = range_end_checked(seg.p_vaddr, seg.p_filesz).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "exec seg end overflow"))?;
        let seg_classified: Vec<HalfOpenInterval> = canonical_classified_union.iter().copied().filter(|iv| iv.lo >= seg_start && iv.hi <= seg_end).collect();
        ensure_at!(!seg_classified.is_empty(), E_BRIDGE_UNCLASSIFIED_RX_BYTES, seg_start, "PF_X PT_LOAD segment [0x{seg_start:x}..0x{seg_end:x}) contains zero classified ranges");

        let mut cursor = seg_start;
        for iv in &seg_classified {
            if iv.lo > cursor { check_rx_gap(elf_bytes, seg.p_offset, seg.p_vaddr, cursor, iv.lo, allow_int3_trap_padding)?; }
            cursor = iv.hi;
        }
        if cursor < seg_end { check_rx_gap(elf_bytes, seg.p_offset, seg.p_vaddr, cursor, seg_end, allow_int3_trap_padding)?; }
    }

    ensure_new!(total_exec_mapped_bytes > 0, E_BRIDGE_INVALID_POLICY, "LoaderImage contains zero executable PF_X PT_LOAD segments");
    let unverified_rx_bytes = total_exec_mapped_bytes.checked_sub(proven_body_bytes)
        .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "proven_body_bytes exceeds total executable mapped bytes"))?;
    Ok(ValidatedRxLayout {
        bridge_rx, total_exec_filesz_bytes, total_exec_memsz_bytes,
        total_exec_mapped_bytes, proven_body_bytes, unverified_rx_bytes, exec_mapped_spans,
    })
}

struct BridgeCfgConfig<'a> {
    bridge_start: u64,
    mode64_start_vaddr: u64,
    bridge_end: u64,
    os_step_vaddr: u64,
    admitted_nonroot_ranges: &'a [VaddrRange],
    forbid_sti_and_iretq: bool,
    require_call_for_root: bool,
    separate_internal_calls: bool,
    far_jmp_err_code: &'static str,
}

struct BridgeCfg {
    succs: BTreeMap<u64, Vec<u64>>,
    internal_call_targets: BTreeMap<u64, u64>,
    root_exit_insns: BTreeSet<u64>,
}

fn build_bridge_cfg(
    insns: &BTreeMap<u64, DetailedInsn>,
    cfg: &BridgeCfgConfig<'_>,
) -> Result<BridgeCfg, BridgeAuditError> {
    let mut succs_map: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let mut internal_call_targets: BTreeMap<u64, u64> = BTreeMap::new();
    let mut root_exit_insns: BTreeSet<u64> = BTreeSet::new();

    for (&vaddr, insn) in insns {
        if cfg.forbid_sti_and_iretq {
            ensure_at!(insn.op != DetailedOp::Sti, E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, "forbidden STI (IF=1) instruction at 0x{vaddr:x}");
            ensure_at!(insn.op != DetailedOp::Iretq, E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, "forbidden iretq instruction at 0x{vaddr:x} (all IDT handlers must be terminal)");
        }
        let next_vaddr = vaddr.checked_add(insn.len as u64).ok_or_else(|| {
            BridgeAuditError::at(E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS, vaddr, format!("next_vaddr overflow at 0x{vaddr:x}"))
        })?;
        let (mode_lo, mode_hi) = if insn.mode == DecodeMode::Mode32Boot {
            (cfg.bridge_start, cfg.mode64_start_vaddr)
        } else {
            (cfg.mode64_start_vaddr, cfg.bridge_end)
        };

        let check_fall = |succs: &mut Vec<u64>| -> Result<(), BridgeAuditError> {
            ensure_edge!(
                next_vaddr < mode_hi && insns.contains_key(&next_vaddr),
                E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS, vaddr, next_vaddr,
                "instruction at 0x{vaddr:x} falls through to 0x{next_vaddr:x} outside bridge bounds [0x{mode_lo:x}..0x{mode_hi:x})"
            );
            succs.push(next_vaddr);
            Ok(())
        };

        let mut check_target = |target: u64, is_call: bool, succs: &mut Vec<u64>| -> Result<(), BridgeAuditError> {
            if target >= cfg.bridge_start && target < cfg.bridge_end {
                ensure_edge!(
                    target >= mode_lo && target < mode_hi && insns.contains_key(&target),
                    E_BRIDGE_UNALIGNED_TARGET, vaddr, target,
                    "internal bridge branch at 0x{vaddr:x} targets unaligned/wrong-mode address 0x{target:x}"
                );
                if is_call && cfg.separate_internal_calls {
                    internal_call_targets.insert(vaddr, target);
                } else {
                    succs.push(target);
                }
                return Ok(());
            }
            ensure_edge!(
                insn.mode != DecodeMode::Mode32Boot, E_BRIDGE_UNAPPROVED_EXIT_TARGET, vaddr, target,
                "32-bit boot instruction at 0x{vaddr:x} transfers outside bridge to 0x{target:x}"
            );
            for sub in cfg.admitted_nonroot_ranges {
                ensure_edge!(
                    !sub.contains_addr(target), E_BRIDGE_DIRECT_SUBSYSTEM_CALL, vaddr, target,
                    "bridge instruction at 0x{vaddr:x} directly targets non-root subsystem address 0x{target:x} inside [0x{:x}..+0x{:x}); all subsystem dispatch MUST go through os_step at 0x{:x}",
                    sub.start, sub.len, cfg.os_step_vaddr
                );
            }
            if target == cfg.os_step_vaddr {
                ensure_edge!(
                    !cfg.require_call_for_root || is_call, E_BRIDGE_UNAPPROVED_EXIT_TARGET, vaddr, target,
                    "bridge must invoke os_step_vaddr 0x{:x} via direct call rel32, not jump at 0x{vaddr:x}", cfg.os_step_vaddr
                );
                root_exit_insns.insert(vaddr);
                return Ok(());
            }
            bail_edge!(
                E_BRIDGE_UNAPPROVED_EXIT_TARGET, vaddr, target,
                "bridge instruction at 0x{vaddr:x} transfers to unapproved target 0x{target:x} (ONLY exact os_step_vaddr 0x{:x} is permitted)",
                cfg.os_step_vaddr
            );
        };

        let mut succs = Vec::new();
        match insn.control() {
            InsnControl::Fallthrough => check_fall(&mut succs)?,
            InsnControl::DirectCall { disp32: _, target } => { check_target(target, true, &mut succs)?; check_fall(&mut succs)?; }
            InsnControl::DirectJump { target } => check_target(target, false, &mut succs)?,
            InsnControl::ConditionalBranch { target } => { check_target(target, false, &mut succs)?; check_fall(&mut succs)?; }
            InsnControl::FarJump32To64 { target, selector } => {
                ensure_edge!(
                    selector == 0x0008 && target == cfg.mode64_start_vaddr && insns.contains_key(&target),
                    cfg.far_jmp_err_code, vaddr, target,
                    "unexpected 32-to-64 far jump at 0x{vaddr:x} -> 0x{selector:04x}:0x{target:x}"
                );
                succs.push(target);
            }
            InsnControl::Terminator => {}
        }
        succs_map.insert(vaddr, succs);
    }

    Ok(BridgeCfg { succs: succs_map, internal_call_targets, root_exit_insns })
}

// ---------------------------------------------------------------------------
// Core Final-ELF Hardware-Bridge Closure Auditor
// ---------------------------------------------------------------------------

/// Audit final-ELF hardware-bridge control-flow closure and RX-byte classification directly
/// against immutable `&LoaderImage<StaticPvh>`.
pub fn audit_bridge_closure(
    image: &LoaderImage<StaticPvh>,
    policy: &BridgePolicy,
) -> Result<BridgeAuditWitness, BridgeAuditError> {
    // Exhaustive destructuring of BridgePolicy (ZERO `..` wildcards!).
    let BridgePolicy {
        pvh_boot_entry_vaddr, pm32_boot_range, ref idt_entry_vaddrs, bridge_rx_range,
        os_step_vaddr, root_rx_range, ref admitted_nonroot_ranges, ref proven_body_ranges,
        allow_int3_trap_padding,
    } = *policy;

    let (_, elf_notes) = verify_elf_entry_and_notes(image, pvh_boot_entry_vaddr, "policy.pvh_boot_entry_vaddr")?;
    let rx_layout = validate_rx_layout_and_coverage(image, &RxLayoutInput {
        bridge_rx_range, os_step_vaddr, root_rx_range,
        admitted_nonroot_ranges, proven_body_ranges, allow_int3_trap_padding, elf_notes: &elf_notes,
    })?;

    let bridge_bytes = slice_for_rx_range(image, &rx_layout.bridge_rx)?;
    let bridge_start = rx_layout.bridge_rx.vaddr();
    let bridge_end = bridge_rx_range.checked_end()
        .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "bridge_rx_range end overflow"))?;

    let mode64_start_off: usize = if let Some(pm32) = pm32_boot_range {
        let pm32_end = pm32.checked_end().ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "pm32_boot_range end overflow"))?;
        ensure_new!(
            pm32.len > 0 && pm32.start == bridge_start && pm32_end < bridge_end, E_BRIDGE_INVALID_POLICY,
            "pm32_boot_range [0x{:x}..0x{pm32_end:x}) must be a non-empty strict prefix of bridge_rx_range [0x{bridge_start:x}..0x{bridge_end:x})", pm32.start
        );
        ensure_edge!(
            pvh_boot_entry_vaddr == pm32.start, E_BRIDGE_ENTRY_MISMATCH, pvh_boot_entry_vaddr, pm32.start,
            "pvh_boot_entry_vaddr 0x{pvh_boot_entry_vaddr:x} must equal pm32_boot_range.start 0x{:x}", pm32.start
        );
        usize::try_from(pm32.len).map_err(|_| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "pm32_boot_range len exceeds usize"))?
    } else {
        0
    };

    let mut insns: BTreeMap<u64, DetailedInsn> = BTreeMap::new();
    let mode64_start_vaddr = bridge_start + mode64_start_off as u64;
    if mode64_start_off > 0 {
        let pm32_slice = &bridge_bytes[..mode64_start_off];
        let mut off = 0usize;
        let mut last_ctrl: Option<InsnControl> = None;
        while off < pm32_slice.len() {
            let vaddr = bridge_start + off as u64;
            let insn = decode_detailed_insn(pm32_slice, off, vaddr, DecodeMode::Mode32Boot)?;
            last_ctrl = Some(insn.control());
            insns.insert(vaddr, insn);
            off += insn.len;
        }
        match last_ctrl {
            Some(InsnControl::FarJump32To64 { target, selector }) => {
                ensure_edge!(
                    selector == 0x0008 && target == mode64_start_vaddr,
                    E_BRIDGE_UNAPPROVED_EXIT_TARGET, bridge_start, target,
                    "32-bit PVH far jump targets 0x{selector:04x}:0x{target:x}, expected 0x0008:0x{mode64_start_vaddr:x}"
                );
            }
            _ => bail_at!(E_BRIDGE_FALLTHROUGH_OUT_OF_BOUNDS, mode64_start_vaddr, "pm32_boot_range must terminate with a direct 0xEA far jump into 64-bit bridge code"),
        }
    }
    let mut off = mode64_start_off;
    while off < bridge_bytes.len() {
        let vaddr = bridge_start + off as u64;
        let insn = decode_detailed_insn(bridge_bytes, off, vaddr, DecodeMode::Mode64)?;
        insns.insert(vaddr, insn);
        off += insn.len;
    }

    ensure_at!(insns.contains_key(&pvh_boot_entry_vaddr), E_BRIDGE_ENTRY_MISMATCH, pvh_boot_entry_vaddr, "pvh_boot_entry_vaddr 0x{pvh_boot_entry_vaddr:x} is not a decoded instruction boundary in bridge_rx_range");
    for &idt_vaddr in idt_entry_vaddrs {
        ensure_at!(idt_vaddr >= mode64_start_vaddr && insns.contains_key(&idt_vaddr), E_BRIDGE_UNALIGNED_TARGET, idt_vaddr, "IDT entry 0x{idt_vaddr:x} is not a decoded 64-bit instruction boundary in bridge_rx_range");
    }

    let cfg = build_bridge_cfg(&insns, &BridgeCfgConfig {
        bridge_start, mode64_start_vaddr, bridge_end, os_step_vaddr, admitted_nonroot_ranges,
        forbid_sti_and_iretq: false, require_call_for_root: false, separate_internal_calls: false,
        far_jmp_err_code: E_BRIDGE_UNAPPROVED_EXIT_TARGET,
    })?;

    let boot_visited = bfs_intra([pvh_boot_entry_vaddr], &cfg.succs, None);
    let boot_reachable_root_exits = cfg.root_exit_insns.iter().filter(|a| boot_visited.contains(a)).count();
    ensure_edge!(
        boot_reachable_root_exits > 0, E_BRIDGE_ROOT_UNREACHABLE, pvh_boot_entry_vaddr, os_step_vaddr,
        "no reachable path from PVH boot entry 0x{pvh_boot_entry_vaddr:x} enters certified root os_step_vaddr 0x{os_step_vaddr:x}"
    );
    let all_visited = bfs_intra(
        std::iter::once(pvh_boot_entry_vaddr).chain(idt_entry_vaddrs.iter().copied()),
        &cfg.succs, None,
    );
    let bridge_to_root_edges = cfg.root_exit_insns.iter().filter(|a| all_visited.contains(a)).count();

    let mut witness = BridgeAuditWitness {
        image_blake3: image.image_blake3(),
        image_generation: image.image_generation(),
        pvh_boot_entry_vaddr, os_step_vaddr,
        bridge_rx_range: rx_layout.bridge_rx,
        decoded_bridge_insns: insns.len(),
        reachable_bridge_insns: all_visited.len(),
        bridge_to_root_edges,
        bridge_to_nonroot_subsystem_edges: 0,
        total_exec_mapped_bytes: rx_layout.total_exec_mapped_bytes,
        total_exec_memsz_bytes: rx_layout.total_exec_memsz_bytes,
        total_exec_filesz_bytes: rx_layout.total_exec_filesz_bytes,
        proven_body_bytes: rx_layout.proven_body_bytes,
        unverified_rx_bytes: rx_layout.unverified_rx_bytes,
        witness_blake3: [0u8; 32],
        _sealed: (),
    };
    witness.witness_blake3 = witness.compute_digest();
    Ok(witness)
}

fn check_rx_gap(
    elf_bytes: &[u8],
    seg_p_offset: u64,
    seg_p_vaddr: u64,
    gap_lo: u64,
    gap_hi: u64,
    allow_int3_trap_padding: bool,
) -> Result<(), BridgeAuditError> {
    ensure_at!(allow_int3_trap_padding, E_BRIDGE_UNCLASSIFIED_RX_BYTES, gap_lo, "unclassified executable RX gap [0x{gap_lo:x}..0x{gap_hi:x}) ({} bytes)", gap_hi - gap_lo);
    let fstart = usize::try_from(seg_p_offset.checked_add(gap_lo - seg_p_vaddr).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap file offset overflow"))?)
        .map_err(|_| BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap file offset exceeds usize"))?;
    let flen = usize::try_from(gap_hi - gap_lo).map_err(|_| BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap len exceeds usize"))?;
    let fend = fstart.checked_add(flen).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap file end overflow"))?;
    let gap_slice = elf_bytes.get(fstart..fend).ok_or_else(|| BridgeAuditError::new(E_BRIDGE_UNCLASSIFIED_RX_BYTES, "gap exceeds ELF file bounds"))?;
    for (idx, &b) in gap_slice.iter().enumerate() {
        ensure_at!(b == 0xCC, E_BRIDGE_UNCLASSIFIED_RX_BYTES, gap_lo + idx as u64, "unclassified non-int3 executable byte 0x{b:02x} at 0x{:x} inside RX gap [0x{gap_lo:x}..0x{gap_hi:x})", gap_lo + idx as u64);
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
        pvh_boot_entry_vaddr, pm32_boot_range, ref idt_entry_vaddrs, bridge_rx_range, allow_int3_trap_padding,
    } = *entry;
    ensure_new!(
        graph.image_blake3() == image.image_blake3() && graph.image_generation() == image.image_generation(),
        E_BRIDGE_INVALID_POLICY, "CertifiedRootGraph does not belong to the supplied LoaderImage<StaticPvh>"
    );
    let root_rx = graph.root_linked_range();
    let policy = BridgePolicy {
        pvh_boot_entry_vaddr, pm32_boot_range, idt_entry_vaddrs: idt_entry_vaddrs.clone(),
        bridge_rx_range, os_step_vaddr: graph.root_entry_vaddr(),
        root_rx_range: VaddrRange::new(root_rx.vaddr(), root_rx.len()),
        admitted_nonroot_ranges: graph.nonroot_rx_ranges().iter().map(|r| VaddrRange::new(r.vaddr(), r.len())).collect(),
        proven_body_ranges: graph.proven_body_ranges().iter().map(|r| VaddrRange::new(r.vaddr(), r.len())).collect(),
        allow_int3_trap_padding,
    };
    audit_bridge_closure(image, &policy)
}

// ---------------------------------------------------------------------------
// Two Independent Monotonic Ratchets
// ---------------------------------------------------------------------------

struct CandidateRatchetMetrics {
    image_generation: u64,
    candidate_image_blake3: [u8; 32],
    candidate_witness_blake3: [u8; 32],
    bridge_to_nonroot_subsystem_edges: usize,
    total_exec_mapped_bytes: u64,
    proven_body_bytes: u64,
    unverified_rx_bytes: u64,
}

fn evaluate_ratchets_inner(
    cand: CandidateRatchetMetrics,
    predecessor: &PredecessorBaseline,
    ratchet_policy: &RatchetPolicy,
) -> Result<RatchetVerdict, BridgeAuditError> {
    // Exhaustive destructuring with ZERO `..` wildcards!
    let PredecessorBaseline {
        ref profile_id, predecessor_image_blake3, predecessor_witness_blake3,
        total_exec_mapped_bytes: pred_mapped, proven_body_bytes: pred_proven,
        unverified_rx_bytes: pred_unverified, bridge_to_nonroot_subsystem_edges: pred_nonroot_edges,
        baseline_blake3: pred_digest,
    } = *predecessor;
    let RatchetPolicy {
        profile_id: ref expected_profile_id, frozen_ceiling,
        require_strict_reduction, expected_predecessor_baseline_blake3,
    } = *ratchet_policy;

    let recomputed_pred = PredecessorBaseline::compute_digest(
        profile_id, &predecessor_image_blake3, &predecessor_witness_blake3,
        pred_mapped, pred_proven, pred_unverified, pred_nonroot_edges,
    );
    ensure_new!(recomputed_pred == pred_digest, E_RATCHET_PREDECESSOR_TAMPERED, "predecessor baseline_blake3 disagrees with recomputed digest over predecessor fields");
    ensure_new!(pred_digest == expected_predecessor_baseline_blake3, E_RATCHET_UNAUTHENTICATED_PREDECESSOR, "predecessor baseline_blake3 does not match policy.expected_predecessor_baseline_blake3");
    ensure_new!(profile_id == expected_profile_id, E_RATCHET_PROFILE_MISMATCH, "predecessor profile_id `{profile_id}` disagrees with policy profile_id `{expected_profile_id}`");
    ensure_new!(!require_strict_reduction || predecessor_image_blake3 != cand.candidate_image_blake3, E_RATCHET_SELF_BASELINE_FORBIDDEN, "cannot claim strict reduction against candidate's own image_blake3");
    ensure_new!(cand.bridge_to_nonroot_subsystem_edges == 0, E_BRIDGE_DIRECT_SUBSYSTEM_CALL, "bridge_to_nonroot_subsystem_edges={} != 0", cand.bridge_to_nonroot_subsystem_edges);
    ensure_new!(cand.unverified_rx_bytes <= frozen_ceiling, E_RATCHET_CEILING_EXCEEDED, "candidate unverified_rx_bytes={} exceeds frozen_ceiling={frozen_ceiling}", cand.unverified_rx_bytes);
    ensure_new!(cand.unverified_rx_bytes <= pred_unverified, E_RATCHET_UNVERIFIED_RX_REGRESSION, "candidate unverified_rx_bytes={} regressed above predecessor {pred_unverified}", cand.unverified_rx_bytes);
    ensure_new!(!require_strict_reduction || cand.unverified_rx_bytes < pred_unverified, E_RATCHET_STRICT_REDUCTION_REQUIRED, "strict reduction required: candidate unverified_rx_bytes={} is not strictly < predecessor {pred_unverified}", cand.unverified_rx_bytes);

    let mut verdict = RatchetVerdict {
        profile_id: expected_profile_id.clone(),
        image_generation: cand.image_generation,
        candidate_image_blake3: cand.candidate_image_blake3,
        candidate_witness_blake3: cand.candidate_witness_blake3,
        predecessor_baseline_blake3: pred_digest,
        bridge_to_nonroot_subsystem_edges: cand.bridge_to_nonroot_subsystem_edges,
        total_exec_mapped_bytes: cand.total_exec_mapped_bytes,
        proven_body_bytes: cand.proven_body_bytes,
        unverified_rx_bytes: cand.unverified_rx_bytes,
        predecessor_unverified_rx_bytes: pred_unverified,
        frozen_ceiling,
        delta_vs_predecessor: (cand.unverified_rx_bytes as i128 - pred_unverified as i128) as i64,
        strict_reduction_satisfied: cand.unverified_rx_bytes < pred_unverified,
        verdict_blake3: [0u8; 32],
        _sealed: (),
    };
    verdict.verdict_blake3 = verdict.compute_digest();
    Ok(verdict)
}

/// Evaluate BOTH independent monotonic ratchets against an immutable ELF.
pub fn evaluate_bridge_and_coverage_ratchets(
    image: &LoaderImage<StaticPvh>,
    bridge_policy: &BridgePolicy,
    predecessor: &PredecessorBaseline,
    ratchet_policy: &RatchetPolicy,
) -> Result<RatchetVerdict, BridgeAuditError> {
    let witness = audit_bridge_closure(image, bridge_policy)?;
    evaluate_ratchets_from_witness(&witness, predecessor, ratchet_policy)
}

/// Evaluate BOTH independent monotonic ratchets from an already-minted [`BridgeAuditWitness`].
pub fn evaluate_ratchets_from_witness(
    witness: &BridgeAuditWitness,
    predecessor: &PredecessorBaseline,
    ratchet_policy: &RatchetPolicy,
) -> Result<RatchetVerdict, BridgeAuditError> {
    evaluate_ratchets_inner(
        CandidateRatchetMetrics {
            image_generation: witness.image_generation(),
            candidate_image_blake3: witness.image_blake3(),
            candidate_witness_blake3: witness.witness_blake3(),
            bridge_to_nonroot_subsystem_edges: witness.bridge_to_nonroot_subsystem_edges(),
            total_exec_mapped_bytes: witness.total_exec_mapped_bytes(),
            proven_body_bytes: witness.proven_body_bytes(),
            unverified_rx_bytes: witness.unverified_rx_bytes(),
        },
        predecessor,
        ratchet_policy,
    )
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

impl_getters!(ComposedNvmeBridgeReceipt;
    copy {
        image_blake3: [u8; 32], image_generation: u64, elf_e_entry: u64,
        derived_pm32_boot_range: VaddrRange, derived_mode64_entry_vaddr: u64,
        derived_cr3_pml4_vaddr: u64, derived_gdtr_vaddr: u64, derived_gdt_base_vaddr: u64,
        derived_idtr_vaddr: u64, derived_idt_base_vaddr: u64, derived_idt_vector_count: usize,
        boot_mmio_mapper_audited: bool, boot_region_unreachable_from_runtime: bool,
        runtime_loop_entry_vaddr: u64, os_step_vaddr: u64, decoded_bridge_insns: usize,
        boot_insns: usize, runtime_insns: usize, idt_handler_insns: usize,
        verified_helper_count: usize, verified_submit_tx_count: usize, verified_poll_tx_count: usize,
        bridge_to_root_edges: usize, bridge_to_nonroot_subsystem_edges: usize,
        total_exec_mapped_bytes: u64, total_exec_memsz_bytes: u64, total_exec_filesz_bytes: u64,
        proven_body_bytes: u64, unverified_rx_bytes: u64, receipt_blake3: [u8; 32],
    }
    ref {
        derived_idt_handler_vaddrs: [u64],
        bridge_rx_range: RxRange,
        hardware_assumptions: [HardwareAssumptionEntry],
    }
);

impl ComposedNvmeBridgeReceipt {
    fn compute_digest(&self) -> [u8; 32] {
        // Exhaustive destructuring (ZERO `..` wildcards!).
        let Self {
            image_blake3, image_generation, elf_e_entry, derived_pm32_boot_range,
            derived_mode64_entry_vaddr, derived_cr3_pml4_vaddr, derived_gdtr_vaddr,
            derived_gdt_base_vaddr, derived_idtr_vaddr, derived_idt_base_vaddr,
            derived_idt_vector_count, derived_idt_handler_vaddrs, boot_mmio_mapper_audited,
            boot_region_unreachable_from_runtime, runtime_loop_entry_vaddr, os_step_vaddr,
            bridge_rx_range, decoded_bridge_insns, boot_insns, runtime_insns, idt_handler_insns,
            verified_helper_count, verified_submit_tx_count, verified_poll_tx_count,
            bridge_to_root_edges, bridge_to_nonroot_subsystem_edges, total_exec_mapped_bytes,
            total_exec_memsz_bytes, total_exec_filesz_bytes, proven_body_bytes,
            unverified_rx_bytes, hardware_assumptions, receipt_blake3: _, _sealed: (),
        } = self;
        let mut h = hash_domain(COMPOSED_NVME_BRIDGE_RECEIPT_DOMAIN);
        h.update(image_blake3);
        for v in [
            *image_generation, *elf_e_entry, derived_pm32_boot_range.start, derived_pm32_boot_range.len,
            *derived_mode64_entry_vaddr, *derived_cr3_pml4_vaddr, *derived_gdtr_vaddr,
            *derived_gdt_base_vaddr, *derived_idtr_vaddr, *derived_idt_base_vaddr,
            *derived_idt_vector_count as u64, derived_idt_handler_vaddrs.len() as u64,
        ] {
            hash_u64(&mut h, v);
        }
        for &v in derived_idt_handler_vaddrs { hash_u64(&mut h, v); }
        h.update(&[u8::from(*boot_mmio_mapper_audited)]);
        h.update(&[u8::from(*boot_region_unreachable_from_runtime)]);
        for v in [
            *runtime_loop_entry_vaddr, *os_step_vaddr,
            bridge_rx_range.vaddr(), bridge_rx_range.len(), bridge_rx_range.file_offset(),
        ] {
            hash_u64(&mut h, v);
        }
        h.update(&bridge_rx_range.range_blake3());
        for v in [
            *decoded_bridge_insns as u64, *boot_insns as u64, *runtime_insns as u64,
            *idt_handler_insns as u64, *verified_helper_count as u64,
            *verified_submit_tx_count as u64, *verified_poll_tx_count as u64,
            *bridge_to_root_edges as u64, *bridge_to_nonroot_subsystem_edges as u64,
            *total_exec_mapped_bytes, *total_exec_memsz_bytes, *total_exec_filesz_bytes,
            *proven_body_bytes, *unverified_rx_bytes, hardware_assumptions.len() as u64,
        ] {
            hash_u64(&mut h, v);
        }
        for HardwareAssumptionEntry { id, category, statement } in hardware_assumptions {
            hash_str(&mut h, id);
            hash_str(&mut h, category);
            hash_str(&mut h, statement);
        }
        *h.finalize().as_bytes()
    }
}

/// Evaluate BOTH independent monotonic ratchets against a strict [`ComposedNvmeBridgeReceipt`].
pub fn evaluate_composed_nvme_ratchets(
    receipt: &ComposedNvmeBridgeReceipt,
    predecessor: &PredecessorBaseline,
    ratchet_policy: &RatchetPolicy,
) -> Result<RatchetVerdict, BridgeAuditError> {
    evaluate_ratchets_inner(
        CandidateRatchetMetrics {
            image_generation: receipt.image_generation(),
            candidate_image_blake3: receipt.image_blake3(),
            candidate_witness_blake3: receipt.receipt_blake3(),
            bridge_to_nonroot_subsystem_edges: receipt.bridge_to_nonroot_subsystem_edges(),
            total_exec_mapped_bytes: receipt.total_exec_mapped_bytes(),
            proven_body_bytes: receipt.proven_body_bytes(),
            unverified_rx_bytes: receipt.unverified_rx_bytes(),
        },
        predecessor,
        ratchet_policy,
    )
}

fn canonical_composed_nvme_hardware_assumptions() -> Vec<HardwareAssumptionEntry> {
    [
        ("HW_PVH_LOADER_INTEGRITY", "vmm_boot", "PVH ELF64 loader (Cloud Hypervisor / QEMU KVM) maps every PT_LOAD verbatim at p_paddr == p_vaddr with zero unverified overlay and begins execution at e_entry."),
        ("HW_X86_MMU_WX_ENFORCEMENT", "cpu_mmu", "x86-64 CPU/VMM faithfully enforces CR0.PG|WP, EFER.LME|NXE, 4 KiB W^X PTEs, unmapped P=0 stack guard page, and 2 MiB RW+NX MMIO mappings."),
        ("HW_SINGLE_CORE_IF0_POLL_MODE", "concurrency", "Single-core Ring-0 poll-mode execution with IF=0 (cli) across bridge and os_step transactions; all 32 IDT exception vectors are terminal."),
        ("HW_NVME_PCI_DMA_BOUNDARY", "device_dma", "PCIe NVMe controller honors submitted IOSQ/IOCQ/PRP1 DMA descriptors and BAR0 MMIO doorbell semantics without rogue DMA outside approved DMA buffers."),
    ]
    .into_iter()
    .map(|(id, category, statement)| HardwareAssumptionEntry {
        id: id.to_string(), category: category.to_string(), statement: statement.to_string(),
    })
    .collect()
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
const CALLER_SAVED_REGS: [u8; 9] = [REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RDI, 8, 9, 10, 11];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MemAddr { rip_relative: bool, base: Option<u8>, index: Option<u8>, scale: u8, disp: i64 }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum JccCond { O, No, B, Ae, E, Ne, Be, A, S, Ns, P, Np, L, Ge, Le, G }

impl JccCond {
    fn from_low_nibble(n: u8) -> Self {
        const TABLE: [JccCond; 16] = [
            JccCond::O, JccCond::No, JccCond::B, JccCond::Ae, JccCond::E, JccCond::Ne,
            JccCond::Be, JccCond::A, JccCond::S, JccCond::Ns, JccCond::P, JccCond::Np,
            JccCond::L, JccCond::Ge, JccCond::Le, JccCond::G,
        ];
        TABLE[usize::from(n & 0x0F)]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AluOp { Add, Or, Adc, Sbb, And, Sub, Xor, Shl, Shr, Sar, Rol, Ror, Imul, Bts, Btr, Btc, Bt, Other }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExtendKind { ZeroExtend, SignExtend }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DetailedOp {
    Nop, Cli, Sti, Cld, Std, Hlt, Ret, Iretq, Rdmsr, Wrmsr, Rdtsc, Fence, MulDiv,
    CallRel32 { disp32: i32, target: u64 },
    JmpRel { target: u64 },
    Jcc { cond: JccCond, target: u64 },
    FarJmp32To64 { target: u64, selector: u16 },
    MovFromCr { cr: u8, dst: u8 },
    MovToCr { cr: u8, src: u8 },
    Lgdt { mem: MemAddr },
    Lidt { mem: MemAddr },
    Invlpg { mem: MemAddr },
    MovSreg { src: u8 },
    PortIn { port_imm: Option<u8>, width: u8 },
    PortOut { port_imm: Option<u8>, width: u8 },
    MovRegImm { dst: u8, imm: u64, width: u8, high8: bool },
    MovRegReg { dst: u8, src: u8, width: u8 },
    MovExtendRegReg { dst: u8, src: u8, dst_width: u8, src_width: u8, extend: ExtendKind, src_high8: bool },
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
    CmpTestRegReg { is_test: bool, a: u8, b: u8, width: u8 },
    CmpTestRegImm { is_test: bool, a: u8, imm: i64, width: u8, high8: bool },
    CmpTestMem { mem: MemAddr },
    CmovReg { dst: u8 },
    SetccReg { dst: u8 },
    SetccMem { mem: MemAddr },
    XchgRegReg { a: u8, b: u8, width: u8, a_high8: bool, b_high8: bool },
    XchgMemReg { mem: MemAddr, reg: u8, width: u8 },
    LoopRel8 { target: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DetailedInsn { vaddr: u64, len: usize, mode: DecodeMode, op: DetailedOp }

impl DetailedInsn {
    fn next_vaddr(self) -> u64 { self.vaddr.wrapping_add(self.len as u64) }
    fn control(self) -> InsnControl {
        match self.op {
            DetailedOp::CallRel32 { disp32, target } => InsnControl::DirectCall { disp32, target },
            DetailedOp::JmpRel { target } => InsnControl::DirectJump { target },
            DetailedOp::Jcc { cond: _, target } | DetailedOp::LoopRel8 { target } => InsnControl::ConditionalBranch { target },
            DetailedOp::FarJmp32To64 { target, selector } => InsnControl::FarJump32To64 { target, selector },
            DetailedOp::Ret | DetailedOp::Iretq | DetailedOp::Hlt => InsnControl::Terminator,
            _ => InsnControl::Fallthrough,
        }
    }
}

struct ModRmDetailed { reg_raw: u8, reg_full: u8, rm_reg: Option<u8>, mem: Option<MemAddr>, next_off: usize }

fn read_modrm_disp(bytes: &[u8], cur: &mut usize, mod_bits: u8, vaddr: u64) -> Result<i64, BridgeAuditError> {
    match mod_bits {
        0 => Ok(0),
        1 => { let d = i64::from(read_i8(bytes, *cur, vaddr)?); *cur += 1; Ok(d) }
        2 => { let d = i64::from(read_i32_le_checked(bytes, *cur, vaddr)?); *cur += 4; Ok(d) }
        _ => unreachable!(),
    }
}

fn decode_modrm_detailed(
    bytes: &[u8], off: usize, vaddr: u64, mode: DecodeMode, rex: Option<u8>,
) -> Result<ModRmDetailed, BridgeAuditError> {
    let modrm = read_byte_checked(bytes, off, vaddr, "ModRM byte")?;
    let (rex_r, rex_x, rex_b) = (rex.map_or(0u8, |r| (r >> 2) & 1), rex.map_or(0u8, |r| (r >> 1) & 1), rex.map_or(0u8, |r| r & 1));
    let (mod_bits, reg_raw, rm_raw) = ((modrm >> 6) & 0x03, (modrm >> 3) & 0x07, modrm & 0x07);
    let reg_full = (rex_r << 3) | reg_raw;
    let mut cur = off + 1;

    if mod_bits == 3 {
        return Ok(ModRmDetailed { reg_raw, reg_full, rm_reg: Some((rex_b << 3) | rm_raw), mem: None, next_off: cur });
    }

    let (mut rip_relative, base, index, scale, disp);
    rip_relative = false;
    if rm_raw == 4 {
        let sib = read_byte_checked(bytes, cur, vaddr, "SIB byte")?;
        cur += 1;
        scale = 1u8 << ((sib >> 6) & 0x03);
        let idx_full = (rex_x << 3) | ((sib >> 3) & 0x07);
        index = (idx_full != 4).then_some(idx_full);
        let base_raw = sib & 0x07;
        if mod_bits == 0 && base_raw == 5 {
            base = None;
            let raw = read_u32_le(bytes, cur).ok_or_else(|| BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated SIB disp32 at 0x{vaddr:x}")))?;
            cur += 4;
            disp = if mode == DecodeMode::Mode32Boot { i64::from(raw) } else { i64::from(raw as i32) };
        } else {
            base = Some((rex_b << 3) | base_raw);
            disp = read_modrm_disp(bytes, &mut cur, mod_bits, vaddr)?;
        }
    } else if mod_bits == 0 && rm_raw == 5 {
        (base, index, scale) = (None, None, 1);
        if mode == DecodeMode::Mode32Boot {
            let raw = read_u32_le(bytes, cur).ok_or_else(|| BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated Mode32 disp32 at 0x{vaddr:x}")))?;
            cur += 4;
            disp = i64::from(raw);
        } else {
            rip_relative = true;
            disp = i64::from(read_i32_le_checked(bytes, cur, vaddr)?);
            cur += 4;
        }
    } else {
        (base, index, scale) = (Some((rex_b << 3) | rm_raw), None, 1);
        disp = read_modrm_disp(bytes, &mut cur, mod_bits, vaddr)?;
    }
    Ok(ModRmDetailed { reg_raw, reg_full, rm_reg: None, mem: Some(MemAddr { rip_relative, base, index, scale, disp }), next_off: cur })
}

fn alu_op_from_ext(ext: u8) -> Option<AluOp> {
    const OPS: [AluOp; 7] = [AluOp::Add, AluOp::Or, AluOp::Adc, AluOp::Sbb, AluOp::And, AluOp::Sub, AluOp::Xor];
    OPS.get(usize::from(ext)).copied()
}

fn shift_op_from_ext(ext: u8) -> Option<AluOp> {
    match ext { 0 => Some(AluOp::Rol), 1 => Some(AluOp::Ror), 4 => Some(AluOp::Shl), 5 => Some(AluOp::Shr), 7 => Some(AluOp::Sar), _ => None }
}

fn read_signed_imm(bytes: &[u8], off: usize, sz: usize, vaddr: u64) -> Result<(i64, usize), BridgeAuditError> {
    match sz {
        1 => Ok((i64::from(read_i8(bytes, off, vaddr)?), off + 1)),
        2 => {
            let v = read_u16_le(bytes, off).ok_or_else(|| BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated imm16 at 0x{vaddr:x}")))?;
            Ok((i64::from(v as i16), off + 2))
        }
        4 => Ok((i64::from(read_i32_le_checked(bytes, off, vaddr)?), off + 4)),
        _ => bail_at!(E_BRIDGE_UNCLASSIFIED_INSTRUCTION, vaddr, "unsupported imm width {sz} at 0x{vaddr:x}"),
    }
}

fn normalize_reg_for_width(reg: u8, width: u8, rex: Option<u8>) -> (u8, bool) {
    if width == 1 && rex.is_none() && (4..=7).contains(&reg) { (reg - 4, true) } else { (reg, false) }
}

fn reject_unclassified(cond: bool, vaddr: u64, msg: &str) -> Result<(), BridgeAuditError> {
    ensure_at!(!cond, E_BRIDGE_UNCLASSIFIED_INSTRUCTION, vaddr, "{msg} at 0x{vaddr:x}");
    Ok(())
}

fn read_byte_checked(bytes: &[u8], off: usize, vaddr: u64, what: &str) -> Result<u8, BridgeAuditError> {
    bytes.get(off).copied().ok_or_else(|| BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated {what} at 0x{vaddr:x}")))
}

fn decode_detailed_insn(
    bytes: &[u8],
    start: usize,
    vaddr: u64,
    mode: DecodeMode,
) -> Result<DetailedInsn, BridgeAuditError> {
    let mut cur = start;
    let mut has_66 = false;
    let mut has_f3 = false;
    loop {
        let b = read_byte_checked(bytes, cur, vaddr, "prefix")?;
        match b {
            0x66 => {
                reject_unclassified(has_66, vaddr, "duplicate 0x66 prefix")?;
                has_66 = true;
                cur += 1;
            }
            0xF3 => {
                reject_unclassified(has_f3, vaddr, "duplicate 0xF3 prefix")?;
                has_f3 = true;
                cur += 1;
            }
            0x26 | 0x2E | 0x36 | 0x3E | 0x64 | 0x65 | 0x67 | 0xF0 | 0xF2 => {
                return Err(BridgeAuditError::at(
                    E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                    vaddr,
                    format!("forbidden legacy prefix 0x{b:02x} at 0x{vaddr:x}"),
                ));
            }
            _ => break,
        }
    }

    let mut rex: Option<u8> = None;
    if mode == DecodeMode::Mode64 {
        let b = read_byte_checked(bytes, cur, vaddr, "opcode after prefix")?;
        if (0x40..=0x4F).contains(&b) {
            rex = Some(b);
            cur += 1;
        }
    }
    let rex_w = rex.is_some_and(|r| (r & 0x08) != 0);
    let rex_b = rex.map_or(0u8, |r| r & 1);
    reject_unclassified(has_66 && rex_w, vaddr, "ambiguous combined 0x66 + REX.W prefix")?;

    let op_width: u8 = if rex_w { 8 } else if has_66 { 2 } else { 4 };
    let imm_sz = imm16_or_32_size(has_66, rex_w);
    let any_pfx = has_66 || has_f3 || rex.is_some();

    let opcode = read_byte_checked(bytes, cur, vaddr, "primary opcode")?;
    cur += 1;

    let (end, op) = match opcode {
        0x9A | 0xC2 | 0xCA | 0xCB | 0xCD | 0xCE => {
            return Err(BridgeAuditError::at(
                E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN,
                vaddr,
                format!("forbidden indirect/far/interrupt transfer opcode 0x{opcode:02x} at 0x{vaddr:x}"),
            ));
        }
        0xE8 => {
            reject_unclassified(any_pfx, vaddr, "forbidden prefix on CALL rel32")?;
            let disp32 = read_i32_le_checked(bytes, cur, vaddr)?;
            let end = cur + 4;
            let target = checked_rel_target(vaddr, end - start, i64::from(disp32))?;
            (end, DetailedOp::CallRel32 { disp32, target })
        }
        0xE9 => {
            reject_unclassified(any_pfx, vaddr, "forbidden prefix on JMP rel32")?;
            let disp32 = read_i32_le_checked(bytes, cur, vaddr)?;
            let end = cur + 4;
            let target = checked_rel_target(vaddr, end - start, i64::from(disp32))?;
            (end, DetailedOp::JmpRel { target })
        }
        0xEA => {
            if mode != DecodeMode::Mode32Boot || any_pfx {
                return Err(BridgeAuditError::at(
                    E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN,
                    vaddr,
                    format!("far jump 0xEA forbidden outside 32-bit PVH boot prefix at 0x{vaddr:x}"),
                ));
            }
            let off32 = read_u32_le(bytes, cur).ok_or_else(|| {
                BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated 0xEA offset at 0x{vaddr:x}"))
            })?;
            let sel = read_u16_le(bytes, cur + 4).ok_or_else(|| {
                BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated 0xEA selector at 0x{vaddr:x}"))
            })?;
            (cur + 6, DetailedOp::FarJmp32To64 { target: u64::from(off32), selector: sel })
        }
        0xEB => {
            reject_unclassified(any_pfx, vaddr, "forbidden prefix on JMP rel8")?;
            let rel8 = read_i8(bytes, cur, vaddr)?;
            let end = cur + 1;
            let target = checked_rel_target(vaddr, end - start, i64::from(rel8))?;
            (end, DetailedOp::JmpRel { target })
        }
        0x70..=0x7F | 0xE0..=0xE3 => {
            reject_unclassified(any_pfx, vaddr, "forbidden prefix on short branch")?;
            let rel8 = read_i8(bytes, cur, vaddr)?;
            let end = cur + 1;
            let target = checked_rel_target(vaddr, end - start, i64::from(rel8))?;
            let dop = if opcode <= 0x7F {
                DetailedOp::Jcc { cond: JccCond::from_low_nibble(opcode), target }
            } else {
                DetailedOp::LoopRel8 { target }
            };
            (end, dop)
        }
        0xC3 => {
            reject_unclassified(any_pfx, vaddr, "forbidden prefix on RET")?;
            (cur, DetailedOp::Ret)
        }
        0xCF => {
            reject_unclassified(mode != DecodeMode::Mode64 || has_66 || has_f3 || rex != Some(0x48), vaddr, "0xCF requires exact 64-bit iretq (`0x48 0xCF`)")?;
            (cur, DetailedOp::Iretq)
        }
        0xF4 => {
            reject_unclassified(any_pfx, vaddr, "forbidden prefix on HLT")?;
            (cur, DetailedOp::Hlt)
        }
        0x90 => {
            reject_unclassified(rex_b != 0 && has_f3, vaddr, "forbidden 0xF3 prefix on REX.B XCHG 0x90")?;
            let dop = if rex_b == 0 {
                DetailedOp::Nop
            } else {
                DetailedOp::XchgRegReg { a: REG_RAX, b: rex_b << 3, width: op_width, a_high8: false, b_high8: false }
            };
            (cur, dop)
        }
        0xFA..=0xFD => {
            reject_unclassified(any_pfx, vaddr, "forbidden prefix on flag op")?;
            let dop = match opcode {
                0xFA => DetailedOp::Cli,
                0xFB => DetailedOp::Sti,
                0xFC => DetailedOp::Cld,
                _ => DetailedOp::Std,
            };
            (cur, dop)
        }
        0x50..=0x5F => {
            reject_unclassified(has_66 || has_f3, vaddr, "forbidden 0x66/0xF3 prefix on push/pop")?;
            let reg = (rex_b << 3) | (opcode & 0x07);
            let dop = if opcode < 0x58 { DetailedOp::PushReg { src: reg } } else { DetailedOp::PopReg { dst: reg } };
            (cur, dop)
        }
        0x63 if mode == DecodeMode::Mode64 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on MOVSXD")?;
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let dop = match (m.rm_reg, m.mem) {
                (Some(r), None) => DetailedOp::MovExtendRegReg { dst: m.reg_full, src: r, dst_width: op_width, src_width: 4, extend: ExtendKind::SignExtend, src_high8: false },
                (None, Some(mem)) => DetailedOp::LoadMem { dst: m.reg_full, mem, width: 4, sign_extend: true },
                _ => unreachable!(),
            };
            (m.next_off, dop)
        }
        0x68 | 0x6A => {
            reject_unclassified(has_66 || has_f3, vaddr, "forbidden prefix on PUSH imm")?;
            let (imm, end) = read_signed_imm(bytes, cur, if opcode == 0x6A { 1 } else { 4 }, vaddr)?;
            (end, DetailedOp::PushImm { imm })
        }
        0x91..=0x97 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on XCHG")?;
            (cur, DetailedOp::XchgRegReg { a: REG_RAX, b: (rex_b << 3) | (opcode - 0x90), width: op_width, a_high8: false, b_high8: false })
        }
        0x99 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on CDQ/CQO")?;
            (cur, DetailedOp::UnaryReg { dst: REG_RDX })
        }
        0xA4 | 0xA5 | 0xAA | 0xAB | 0xAC | 0xAD => {
            let w = if matches!(opcode, 0xA4 | 0xAA | 0xAC) { 1 } else { op_width };
            let dop = match opcode {
                0xA4 | 0xA5 => DetailedOp::RepMovs { width: w, rep: has_f3 },
                0xAA | 0xAB => DetailedOp::RepStos { width: w, rep: has_f3 },
                _ => DetailedOp::Lods { width: w, rep: has_f3 },
            };
            (cur, dop)
        }
        0xB0..=0xB7 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on MOV r8, imm8")?;
            let imm = read_byte_checked(bytes, cur, vaddr, "mov imm8")?;
            let (dst, high8) = normalize_reg_for_width((rex_b << 3) | (opcode - 0xB0), 1, rex);
            (cur + 1, DetailedOp::MovRegImm { dst, imm: u64::from(imm), width: 1, high8 })
        }
        0xB8..=0xBF => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on MOV r, imm")?;
            let dst = (rex_b << 3) | (opcode - 0xB8);
            let (imm, end) = if rex_w {
                (read_u64_le(bytes, cur).ok_or_else(|| BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated mov imm64 at 0x{vaddr:x}")))?, cur + 8)
            } else if has_66 {
                (u64::from(read_u16_le(bytes, cur).ok_or_else(|| BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated mov imm16 at 0x{vaddr:x}")))?), cur + 2)
            } else {
                (u64::from(read_u32_le(bytes, cur).ok_or_else(|| BridgeAuditError::at(E_BRIDGE_TRUNCATED_INSTRUCTION, vaddr, format!("truncated mov imm32 at 0x{vaddr:x}")))?), cur + 4)
            };
            (end, DetailedOp::MovRegImm { dst, imm, width: op_width, high8: false })
        }
        0xE4..=0xE7 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on port I/O")?;
            let port = read_byte_checked(bytes, cur, vaddr, "port imm8")?;
            let w = if matches!(opcode, 0xE4 | 0xE6) { 1 } else if has_66 { 2 } else { 4 };
            let dop = if opcode <= 0xE5 { DetailedOp::PortIn { port_imm: Some(port), width: w } } else { DetailedOp::PortOut { port_imm: Some(port), width: w } };
            (cur + 1, dop)
        }
        0xEC..=0xEF => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on port I/O")?;
            let w = if matches!(opcode, 0xEC | 0xEE) { 1 } else if has_66 { 2 } else { 4 };
            let dop = if opcode <= 0xED { DetailedOp::PortIn { port_imm: None, width: w } } else { DetailedOp::PortOut { port_imm: None, width: w } };
            (cur, dop)
        }
        0x00..=0x05 | 0x08..=0x0D | 0x10..=0x15 | 0x18..=0x1D | 0x20..=0x25 | 0x28..=0x2D | 0x30..=0x35 | 0x38..=0x3D => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on ALU")?;
            let group = opcode >> 3;
            let sub = opcode & 0x07;
            let w = if matches!(sub, 0 | 2 | 4) { 1 } else { op_width };
            match sub {
                0..=3 => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let (reg_norm, _) = normalize_reg_for_width(m.reg_full, w, rex);
                    let rm_is_dst = sub <= 1;
                    let dop = match (m.rm_reg, m.mem) {
                        (Some(r), None) => {
                            let (r_norm, _) = normalize_reg_for_width(r, w, rex);
                            let (dst, src) = if rm_is_dst { (r_norm, reg_norm) } else { (reg_norm, r_norm) };
                            if group == 7 {
                                DetailedOp::CmpTestRegReg { is_test: false, a: dst, b: src, width: w }
                            } else {
                                DetailedOp::AluRegReg { op: alu_op_from_ext(group).unwrap_or(AluOp::Add), dst, src, width: w }
                            }
                        }
                        (None, Some(mem)) if group == 7 => DetailedOp::CmpTestMem { mem },
                        (None, Some(mem)) if rm_is_dst => DetailedOp::AluMemReg { op: alu_op_from_ext(group).unwrap_or(AluOp::Add), mem, src: reg_norm, width: w },
                        (None, Some(mem)) => DetailedOp::AluRegMem { op: alu_op_from_ext(group).unwrap_or(AluOp::Add), dst: reg_norm, mem, width: w },
                        _ => unreachable!(),
                    };
                    (m.next_off, dop)
                }
                4 | 5 => {
                    let (imm, end) = read_signed_imm(bytes, cur, if sub == 4 { 1 } else { imm_sz }, vaddr)?;
                    let dop = if group == 7 {
                        DetailedOp::CmpTestRegImm { is_test: false, a: REG_RAX, imm, width: w, high8: false }
                    } else {
                        DetailedOp::AluRegImm { op: alu_op_from_ext(group).unwrap_or(AluOp::Add), dst: REG_RAX, imm, width: w, high8: false }
                    };
                    (end, dop)
                }
                _ => unreachable!(),
            }
        }
        0x69 | 0x6B => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on IMUL")?;
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let (imm, end) = read_signed_imm(bytes, m.next_off, if opcode == 0x6B { 1 } else { imm_sz }, vaddr)?;
            let dop = match (m.rm_reg, m.mem) {
                (Some(r), None) if r == m.reg_full => DetailedOp::AluRegImm { op: AluOp::Imul, dst: m.reg_full, imm, width: op_width, high8: false },
                (Some(_), None) => DetailedOp::UnaryReg { dst: m.reg_full },
                (None, Some(mem)) => DetailedOp::AluRegMem { op: AluOp::Imul, dst: m.reg_full, mem, width: op_width },
                _ => unreachable!(),
            };
            (end, dop)
        }
        0x80 | 0x81 | 0x83 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on Group 1 ALU")?;
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let w = if opcode == 0x80 { 1 } else { op_width };
            let (imm, end) = read_signed_imm(bytes, m.next_off, if opcode == 0x81 { imm_sz } else { 1 }, vaddr)?;
            let dop = match (m.rm_reg, m.mem) {
                (Some(r), None) => {
                    let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                    if m.reg_raw == 7 {
                        DetailedOp::CmpTestRegImm { is_test: false, a: r_norm, imm, width: w, high8 }
                    } else {
                        DetailedOp::AluRegImm { op: alu_op_from_ext(m.reg_raw).unwrap_or(AluOp::Add), dst: r_norm, imm, width: w, high8 }
                    }
                }
                (None, Some(mem)) if m.reg_raw == 7 => DetailedOp::CmpTestMem { mem },
                (None, Some(mem)) => DetailedOp::AluMemImm { op: alu_op_from_ext(m.reg_raw).unwrap_or(AluOp::Add), mem, imm, width: w },
                _ => unreachable!(),
            };
            (end, dop)
        }
        0x84..=0x8B => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on TEST/XCHG/MOV")?;
            let w = if (opcode & 1) == 0 { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let (reg_norm, reg_high8) = normalize_reg_for_width(m.reg_full, w, rex);
            let dop = match (opcode, m.rm_reg, m.mem) {
                (0x84 | 0x85, Some(r), None) => DetailedOp::CmpTestRegReg { is_test: true, a: normalize_reg_for_width(r, w, rex).0, b: reg_norm, width: w },
                (0x84 | 0x85, None, Some(mem)) => DetailedOp::CmpTestMem { mem },
                (0x86 | 0x87, Some(r), None) => {
                    let (r_norm, r_high8) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::XchgRegReg { a: r_norm, b: reg_norm, width: w, a_high8: r_high8, b_high8: reg_high8 }
                }
                (0x86 | 0x87, None, Some(mem)) => DetailedOp::XchgMemReg { mem, reg: reg_norm, width: w },
                (0x88 | 0x89, Some(r), None) => DetailedOp::MovRegReg { dst: normalize_reg_for_width(r, w, rex).0, src: reg_norm, width: w },
                (0x88 | 0x89, None, Some(mem)) => DetailedOp::StoreMemReg { mem, src: reg_norm, width: w },
                (0x8A | 0x8B, Some(r), None) => DetailedOp::MovRegReg { dst: reg_norm, src: normalize_reg_for_width(r, w, rex).0, width: w },
                (0x8A | 0x8B, None, Some(mem)) => DetailedOp::LoadMem { dst: reg_norm, mem, width: w, sign_extend: false },
                _ => unreachable!(),
            };
            (m.next_off, dop)
        }
        0x8D => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on LEA")?;
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            let mem = m.mem.ok_or_else(|| BridgeAuditError::at(E_BRIDGE_UNCLASSIFIED_INSTRUCTION, vaddr, format!("LEA requires memory operand at 0x{vaddr:x}")))?;
            (m.next_off, DetailedOp::Lea { dst: m.reg_full, mem, width: op_width })
        }
        0x8E => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on 0x8E")?;
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            reject_unclassified(m.reg_raw == 1 || m.reg_raw >= 6, vaddr, "invalid MOV Sreg encoding")?;
            (m.next_off, DetailedOp::MovSreg { src: m.rm_reg.unwrap_or(REG_RAX) })
        }
        0xA8 | 0xA9 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on TEST rAX, imm")?;
            let w = if opcode == 0xA8 { 1 } else { op_width };
            let (imm, end) = read_signed_imm(bytes, cur, if opcode == 0xA8 { 1 } else { imm_sz }, vaddr)?;
            (end, DetailedOp::CmpTestRegImm { is_test: true, a: REG_RAX, imm, width: w, high8: false })
        }
        0xC0 | 0xC1 | 0xD0..=0xD3 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on shift")?;
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            reject_unclassified(m.reg_raw == 6, vaddr, "undefined shift /6")?;
            let w = if matches!(opcode, 0xC0 | 0xD0 | 0xD2) { 1 } else { op_width };
            let aop = shift_op_from_ext(m.reg_raw).unwrap_or(AluOp::Other);
            let (by_cl, imm_opt, end) = match opcode {
                0xC0 | 0xC1 => (false, Some(i64::from(read_byte_checked(bytes, m.next_off, vaddr, "shift imm8")?)), m.next_off + 1),
                0xD0 | 0xD1 => (false, Some(1), m.next_off),
                _ => (true, None, m.next_off),
            };
            let dop = match (m.rm_reg, m.mem) {
                (Some(r), None) if !by_cl => {
                    let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::AluRegImm { op: aop, dst: r_norm, imm: imm_opt.unwrap_or(1), width: w, high8 }
                }
                (Some(r), None) => DetailedOp::AluRegReg { op: aop, dst: normalize_reg_for_width(r, w, rex).0, src: REG_RCX, width: w },
                (None, Some(mem)) if !by_cl => DetailedOp::AluMemImm { op: aop, mem, imm: imm_opt.unwrap_or(1), width: w },
                (None, Some(mem)) => DetailedOp::AluMemReg { op: aop, mem, src: REG_RCX, width: w },
                _ => unreachable!(),
            };
            (end, dop)
        }
        0xC6 | 0xC7 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on MOV r/m, imm")?;
            let w = if opcode == 0xC6 { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            reject_unclassified(m.reg_raw != 0, vaddr, "unsupported 0xC6/0xC7 non-zero /reg")?;
            let (imm, end) = read_signed_imm(bytes, m.next_off, if opcode == 0xC6 { 1 } else { imm_sz }, vaddr)?;
            let dop = match (m.rm_reg, m.mem) {
                (Some(r), None) => {
                    let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                    DetailedOp::MovRegImm { dst: r_norm, imm: imm as u64, width: w, high8 }
                }
                (None, Some(mem)) => DetailedOp::StoreMemImm { mem, imm, width: w },
                _ => unreachable!(),
            };
            (end, dop)
        }
        0xF6 | 0xF7 => {
            reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on Group 3")?;
            let w = if opcode == 0xF6 { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            if m.reg_raw <= 1 {
                let (imm, end) = read_signed_imm(bytes, m.next_off, if opcode == 0xF6 { 1 } else { imm_sz }, vaddr)?;
                let dop = match (m.rm_reg, m.mem) {
                    (Some(r), None) => {
                        let (r_norm, high8) = normalize_reg_for_width(r, w, rex);
                        DetailedOp::CmpTestRegImm { is_test: true, a: r_norm, imm, width: w, high8 }
                    }
                    (None, Some(mem)) => DetailedOp::CmpTestMem { mem },
                    _ => unreachable!(),
                };
                (end, dop)
            } else if matches!(m.reg_raw, 2 | 3) {
                let dop = match (m.rm_reg, m.mem) {
                    (Some(r), None) => DetailedOp::UnaryReg { dst: normalize_reg_for_width(r, w, rex).0 },
                    (None, Some(mem)) => DetailedOp::UnaryMem { mem, width: w },
                    _ => unreachable!(),
                };
                (m.next_off, dop)
            } else {
                (m.next_off, DetailedOp::MulDiv)
            }
        }
        0xFE | 0xFF => {
            reject_unclassified(has_f3 || (opcode == 0xFE && has_66), vaddr, "forbidden prefix on 0xFE/0xFF")?;
            let w = if opcode == 0xFE { 1 } else { op_width };
            let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
            match (opcode, m.reg_raw) {
                (_, 0 | 1) => {
                    let delta = if m.reg_raw == 0 { 1 } else { -1 };
                    let dop = match (m.rm_reg, m.mem) {
                        (Some(r), None) => DetailedOp::IncDecReg { dst: normalize_reg_for_width(r, w, rex).0, delta, width: w },
                        (None, Some(mem)) => DetailedOp::IncDecMem { mem, width: w },
                        _ => unreachable!(),
                    };
                    (m.next_off, dop)
                }
                (0xFF, 6) => {
                    reject_unclassified(has_66, vaddr, "forbidden 0x66 16-bit prefix on 0xFF /6 push")?;
                    let dop = match (m.rm_reg, m.mem) {
                        (Some(r), None) => DetailedOp::PushReg { src: r },
                        (None, Some(mem)) => DetailedOp::PushMem { mem },
                        _ => unreachable!(),
                    };
                    (m.next_off, dop)
                }
                (0xFF, 2..=5) => {
                    return Err(BridgeAuditError::at(
                        E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN,
                        vaddr,
                        format!("forbidden indirect control transfer `0xFF /{}` at 0x{vaddr:x}", m.reg_raw),
                    ));
                }
                _ => {
                    return Err(BridgeAuditError::at(
                        E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                        vaddr,
                        format!("undefined 0x{opcode:02x} /{} opcode at 0x{vaddr:x}", m.reg_raw),
                    ));
                }
            }
        }
        0x0F => {
            let op2 = read_byte_checked(bytes, cur, vaddr, "0x0F second opcode byte")?;
            cur += 1;
            match op2 {
                0x05 | 0x07 | 0x34 | 0x35 => {
                    return Err(BridgeAuditError::at(
                        E_BRIDGE_INDIRECT_TRANSFER_FORBIDDEN,
                        vaddr,
                        format!("forbidden syscall/sysenter transfer `0x0F 0x{op2:02x}` at 0x{vaddr:x}"),
                    ));
                }
                0x80..=0x8F => {
                    reject_unclassified(any_pfx, vaddr, "forbidden prefix on Jcc rel32")?;
                    let disp32 = read_i32_le_checked(bytes, cur, vaddr)?;
                    let end = cur + 4;
                    let target = checked_rel_target(vaddr, end - start, i64::from(disp32))?;
                    (end, DetailedOp::Jcc { cond: JccCond::from_low_nibble(op2), target })
                }
                0x01 => {
                    reject_unclassified(has_66 || has_f3, vaddr, "forbidden prefix on 0x0F 0x01")?;
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let Some(mem) = m.mem else {
                        return Err(BridgeAuditError::at(E_BRIDGE_UNCLASSIFIED_INSTRUCTION, vaddr, format!("forbidden 0x0F 0x01 reg variant at 0x{vaddr:x}")));
                    };
                    let dop = match m.reg_raw {
                        2 => DetailedOp::Lgdt { mem },
                        3 => DetailedOp::Lidt { mem },
                        7 => DetailedOp::Invlpg { mem },
                        _ => return Err(BridgeAuditError::at(E_BRIDGE_UNCLASSIFIED_INSTRUCTION, vaddr, format!("forbidden 0x0F 0x01 /{} at 0x{vaddr:x}", m.reg_raw))),
                    };
                    (m.next_off, dop)
                }
                0x1F => {
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    (m.next_off, DetailedOp::Nop)
                }
                0x20 | 0x22 => {
                    reject_unclassified(has_66 || has_f3, vaddr, "forbidden prefix on CR move")?;
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let Some(r) = m.rm_reg else {
                        return Err(BridgeAuditError::at(E_BRIDGE_UNCLASSIFIED_INSTRUCTION, vaddr, format!("invalid CR move mem operand at 0x{vaddr:x}")));
                    };
                    reject_unclassified(!matches!(m.reg_raw, 0 | 2 | 3 | 4), vaddr, "invalid CR number")?;
                    let dop = if op2 == 0x20 { DetailedOp::MovFromCr { cr: m.reg_raw, dst: r } } else { DetailedOp::MovToCr { cr: m.reg_raw, src: r } };
                    (m.next_off, dop)
                }
                0x30..=0x32 => {
                    reject_unclassified(any_pfx, vaddr, "forbidden prefix on MSR/RDTSC")?;
                    let dop = match op2 { 0x30 => DetailedOp::Wrmsr, 0x31 => DetailedOp::Rdtsc, _ => DetailedOp::Rdmsr };
                    (cur, dop)
                }
                0xAE => {
                    reject_unclassified(any_pfx, vaddr, "forbidden prefix on fence 0x0F 0xAE")?;
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    reject_unclassified(m.rm_reg.is_none() || !matches!(m.reg_raw, 5..=7), vaddr, "forbidden 0x0F 0xAE variant")?;
                    (m.next_off, DetailedOp::Fence)
                }
                0x40..=0x4F | 0x90..=0x9F | 0xAF | 0xB6 | 0xB7 | 0xBE | 0xBF => {
                    reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on 0x0F opcode")?;
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let dop = match op2 {
                        0x40..=0x4F => DetailedOp::CmovReg { dst: m.reg_full },
                        0x90..=0x9F => match (m.rm_reg, m.mem) {
                            (Some(r), None) => DetailedOp::SetccReg { dst: r },
                            (None, Some(mem)) => DetailedOp::SetccMem { mem },
                            _ => unreachable!(),
                        },
                        0xAF => match (m.rm_reg, m.mem) {
                            (Some(r), None) => DetailedOp::AluRegReg { op: AluOp::Imul, dst: m.reg_full, src: r, width: op_width },
                            (None, Some(mem)) => DetailedOp::AluRegMem { op: AluOp::Imul, dst: m.reg_full, mem, width: op_width },
                            _ => unreachable!(),
                        },
                        _ => {
                            let src_w = if matches!(op2, 0xB6 | 0xBE) { 1 } else { 2 };
                            let sign_extend = matches!(op2, 0xBE | 0xBF);
                            let extend = if sign_extend { ExtendKind::SignExtend } else { ExtendKind::ZeroExtend };
                            match (m.rm_reg, m.mem) {
                                (Some(r), None) => {
                                    let (src_norm, src_high8) = normalize_reg_for_width(r, src_w, rex);
                                    DetailedOp::MovExtendRegReg { dst: m.reg_full, src: src_norm, dst_width: op_width, src_width: src_w, extend, src_high8 }
                                }
                                (None, Some(mem)) => DetailedOp::LoadMem { dst: m.reg_full, mem, width: src_w, sign_extend },
                                _ => unreachable!(),
                            }
                        }
                    };
                    (m.next_off, dop)
                }
                0xBA => {
                    reject_unclassified(has_f3, vaddr, "forbidden 0xF3 prefix on 0x0F 0xBA")?;
                    let m = decode_modrm_detailed(bytes, cur, vaddr, mode, rex)?;
                    let aop = match m.reg_raw {
                        4 => AluOp::Bt,
                        5 => AluOp::Bts,
                        6 => AluOp::Btr,
                        7 => AluOp::Btc,
                        _ => return Err(BridgeAuditError::at(E_BRIDGE_UNCLASSIFIED_INSTRUCTION, vaddr, format!("undefined 0x0F 0xBA /{} at 0x{vaddr:x}", m.reg_raw))),
                    };
                    let bit = i64::from(read_byte_checked(bytes, m.next_off, vaddr, "bt imm8")?);
                    let dop = match (m.rm_reg, m.mem) {
                        (Some(r), None) => DetailedOp::AluRegImm { op: aop, dst: r, imm: bit, width: op_width, high8: false },
                        (None, Some(mem)) if aop == AluOp::Bt => DetailedOp::CmpTestMem { mem },
                        (None, Some(mem)) => DetailedOp::AluMemImm { op: aop, mem, imm: bit, width: op_width },
                        _ => unreachable!(),
                    };
                    (m.next_off + 1, dop)
                }
                0xC8..=0xCF => {
                    reject_unclassified(has_66 || has_f3, vaddr, "forbidden prefix on BSWAP")?;
                    (cur, DetailedOp::UnaryReg { dst: (rex_b << 3) | (op2 - 0xC8) })
                }
                other => {
                    return Err(BridgeAuditError::at(
                        E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                        vaddr,
                        format!("unclassified two-byte opcode `0x0F 0x{other:02x}` at 0x{vaddr:x}"),
                    ));
                }
            }
        }
        other => {
            return Err(BridgeAuditError::at(
                E_BRIDGE_UNCLASSIFIED_INSTRUCTION,
                vaddr,
                format!("unclassified opcode `0x{other:02x}` at 0x{vaddr:x}"),
            ));
        }
    };

    Ok(DetailedInsn { vaddr, len: end - start, mode, op })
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

fn read_elf_vaddr_bytes(image: &LoaderImage<StaticPvh>, vaddr: u64, len: usize) -> Result<&[u8], BridgeAuditError> {
    let end = range_end_checked(vaddr, len as u64).ok_or_else(|| {
        BridgeAuditError::at(E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, format!("ELF memory read [0x{vaddr:x}..+0x{len:x}) overflowed u64"))
    })?;
    for seg in image.pt_loads() {
        if seg.p_filesz == 0 { continue; }
        let Some(seg_end) = range_end_checked(seg.p_vaddr, seg.p_filesz) else { continue; };
        if vaddr >= seg.p_vaddr && end <= seg_end {
            ensure_edge!(
                seg.p_paddr == seg.p_vaddr, E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, seg.p_paddr,
                "PT_LOAD covering [0x{vaddr:x}..0x{end:x}) has non-identity p_paddr=0x{:x} != p_vaddr=0x{:x}", seg.p_paddr, seg.p_vaddr
            );
            let file_off = seg.p_offset.checked_add(vaddr - seg.p_vaddr).and_then(|o| usize::try_from(o).ok())
                .ok_or_else(|| BridgeAuditError::at(E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, format!("ELF file offset overflow for 0x{vaddr:x}")))?;
            let file_end = file_off.checked_add(len)
                .ok_or_else(|| BridgeAuditError::at(E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, format!("ELF slice end overflow for 0x{vaddr:x}")))?;
            return image.bytes().get(file_off..file_end)
                .ok_or_else(|| BridgeAuditError::at(E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, format!("ELF file truncated for virtual range [0x{vaddr:x}..0x{end:x})")));
        }
    }
    bail_at!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, "virtual range [0x{vaddr:x}..0x{end:x}) is not file-backed in any PT_LOAD")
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
    Ok(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
}

fn range_contains_span(outer: VaddrRange, start: u64, len: u64) -> bool {
    outer.checked_end().zip(range_end_checked(start, len))
        .is_some_and(|(outer_end, inner_end)| len > 0 && start >= outer.start && inner_end <= outer_end)
}

fn spans_overlap(a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> bool {
    if a_len == 0 || b_len == 0 { return false; }
    match (range_end_checked(a_start, a_len), range_end_checked(b_start, b_len)) {
        (Some(a_end), Some(b_end)) => a_start < b_end && b_start < a_end,
        _ => true,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pm32RegKind { Cr0, Cr4, Efer }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pm32Val {
    Unknown,
    Const(u32),
    CtrlBits { kind: Pm32RegKind, must_set: u32, must_clear: u32 },
}

impl Pm32Val {
    fn has_bits_set(self, mask: u32, expected_kind: Option<Pm32RegKind>) -> bool {
        match self {
            Self::Const(c) => (c & mask) == mask,
            Self::CtrlBits { kind, must_set, must_clear } => {
                expected_kind.is_none_or(|k| k == kind) && (must_set & mask) == mask && (must_clear & mask) == 0
            }
            Self::Unknown => false,
        }
    }
}

struct DerivedPm32Boot { cr3_pml4_vaddr: u64, gdtr_vaddr: u64, saw_cld: bool }

fn eval_pm32_addr(mem: MemAddr, regs: &[Pm32Val; 16]) -> Option<u64> {
    if mem.rip_relative { return None; }
    let mut acc: i128 = i128::from(mem.disp);
    if let Some(b) = mem.base {
        let Pm32Val::Const(v) = regs[usize::from(b)] else { return None; };
        acc += i128::from(v);
    }
    if let Some(ix) = mem.index {
        let Pm32Val::Const(v) = regs[usize::from(ix)] else { return None; };
        acc += i128::from(v) * i128::from(mem.scale);
    }
    u32::try_from(acc).ok().map(u64::from)
}

fn audit_pm32_boot_prefix(pm32_insns: &[DetailedInsn], spec: &ComposedNvmeBridgeSpec) -> Result<DerivedPm32Boot, BridgeAuditError> {
    let mut regs = [Pm32Val::Unknown; 16];
    let (mut saw_cli, mut saw_cld, mut cr4_pae_set, mut efer_lme_nxe_set, mut cr0_pg_wp_set) = (false, false, false, false, false);
    let (mut derived_cr3, mut derived_gdtr): (Option<u64>, Option<u64>) = (None, None);

    for insn in pm32_insns {
        let pc = insn.vaddr;
        match insn.op {
            DetailedOp::Nop | DetailedOp::Fence => {}
            DetailedOp::Cli => saw_cli = true,
            DetailedOp::Cld => saw_cld = true,
            DetailedOp::Sti => bail_at!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "forbidden STI (IF=1) in PM32 boot prefix at 0x{pc:x}"),
            DetailedOp::Std => bail_at!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "forbidden STD (DF=1) in PM32 boot prefix at 0x{pc:x}"),
            DetailedOp::MovRegImm { dst, imm, width: _, high8: _ } => regs[usize::from(dst)] = Pm32Val::Const(imm as u32),
            DetailedOp::MovRegReg { dst, src, width: _ } => regs[usize::from(dst)] = regs[usize::from(src)],
            DetailedOp::MovFromCr { cr, dst } => {
                regs[usize::from(dst)] = match cr {
                    0 => Pm32Val::CtrlBits { kind: Pm32RegKind::Cr0, must_set: 0, must_clear: 0 },
                    4 => Pm32Val::CtrlBits { kind: Pm32RegKind::Cr4, must_set: 0, must_clear: 0 },
                    3 => derived_cr3.and_then(|v| u32::try_from(v).ok()).map_or(Pm32Val::Unknown, Pm32Val::Const),
                    _ => Pm32Val::Unknown,
                };
            }
            DetailedOp::MovToCr { cr, src } => {
                let val = regs[usize::from(src)];
                match cr {
                    4 => {
                        ensure_at!(val.has_bits_set(CR4_PAE, Some(Pm32RegKind::Cr4)), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "PM32 mov cr4 at 0x{pc:x} fails to statically set CR4.PAE (0x20)");
                        cr4_pae_set = true;
                    }
                    3 => match val {
                        Pm32Val::Const(c) => {
                            let cr3_val = u64::from(c);
                            ensure_edge!(cr3_val == spec.pml4_vaddr, E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, cr3_val, "PM32 mov cr3 at 0x{pc:x} installs 0x{cr3_val:x}, expected spec.pml4_vaddr 0x{:x}", spec.pml4_vaddr);
                            derived_cr3 = Some(cr3_val);
                        }
                        _ => bail_at!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "PM32 mov cr3 at 0x{pc:x} installs non-constant PML4 address"),
                    },
                    0 => {
                        ensure_at!(val.has_bits_set(CR0_PG | CR0_WP, Some(Pm32RegKind::Cr0)), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "PM32 mov cr0 at 0x{pc:x} fails to statically set CR0.PG|WP (0x80010000)");
                        cr0_pg_wp_set = true;
                    }
                    other => bail_at!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "unexpected CR{other} write in PM32 boot at 0x{pc:x}"),
                }
            }
            DetailedOp::Rdmsr => {
                ensure_at!(regs[usize::from(REG_RCX)] == Pm32Val::Const(MSR_IA32_EFER), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "PM32 rdmsr at 0x{pc:x} targets MSR other than IA32_EFER (0xC0000080)");
                regs[usize::from(REG_RAX)] = Pm32Val::CtrlBits { kind: Pm32RegKind::Efer, must_set: 0, must_clear: 0 };
                regs[usize::from(REG_RDX)] = Pm32Val::Unknown;
            }
            DetailedOp::Wrmsr => {
                ensure_at!(regs[usize::from(REG_RCX)] == Pm32Val::Const(MSR_IA32_EFER), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "PM32 wrmsr at 0x{pc:x} writes non-IA32_EFER MSR");
                ensure_at!(regs[usize::from(REG_RAX)].has_bits_set(EFER_LME | EFER_NXE, Some(Pm32RegKind::Efer)), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "PM32 wrmsr(EFER) at 0x{pc:x} fails to statically set EFER.LME|NXE (0x900)");
                efer_lme_nxe_set = true;
            }
            DetailedOp::AluRegImm { op, dst, imm, width: _, high8: _ } => {
                let imm32 = imm as u32;
                regs[usize::from(dst)] = match (op, regs[usize::from(dst)]) {
                    (AluOp::Or, Pm32Val::Const(v)) => Pm32Val::Const(v | imm32),
                    (AluOp::Or, Pm32Val::CtrlBits { kind, must_set, must_clear }) => Pm32Val::CtrlBits { kind, must_set: must_set | imm32, must_clear: must_clear & !imm32 },
                    (AluOp::And, Pm32Val::Const(v)) => Pm32Val::Const(v & imm32),
                    (AluOp::And, Pm32Val::CtrlBits { kind, must_set, must_clear }) => Pm32Val::CtrlBits { kind, must_set: must_set & imm32, must_clear: must_clear | !imm32 },
                    (AluOp::Add, Pm32Val::Const(v)) => Pm32Val::Const(v.wrapping_add(imm32)),
                    (AluOp::Sub, Pm32Val::Const(v)) => Pm32Val::Const(v.wrapping_sub(imm32)),
                    (AluOp::Xor, Pm32Val::Const(v)) => Pm32Val::Const(v ^ imm32),
                    _ => Pm32Val::Unknown,
                };
            }
            DetailedOp::AluRegReg { op, dst, src, width: _ } => {
                regs[usize::from(dst)] = if op == AluOp::Xor && dst == src {
                    Pm32Val::Const(0)
                } else if let (Pm32Val::Const(a), Pm32Val::Const(b)) = (regs[usize::from(dst)], regs[usize::from(src)]) {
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
                    BridgeAuditError::at(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, format!("PM32 lgdt at 0x{pc:x} does not resolve to a constant GDTR address"))
                })?;
                ensure_edge!(
                    range_contains_span(spec.gdt_idt_range, gdtr, 10), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, gdtr,
                    "PM32 lgdt at 0x{pc:x} loads GDTR 0x{gdtr:x} outside gdt_idt_range [0x{:x}..+0x{:x})", spec.gdt_idt_range.start, spec.gdt_idt_range.len
                );
                derived_gdtr = Some(gdtr);
            }
            DetailedOp::FarJmp32To64 { target: _, selector: _ } => break,
            _ => bail_at!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "unexpected instruction {:?} in PM32 boot prefix at 0x{pc:x}", insn.op),
        }
    }

    ensure_new!(saw_cli, E_BRIDGE_BOOT_INVARIANT_VIOLATION, "PM32 boot prefix must execute `cli` (IF=0) before entering long mode");
    ensure_new!(cr4_pae_set, E_BRIDGE_BOOT_INVARIANT_VIOLATION, "PM32 boot prefix did not enable CR4.PAE");
    let cr3_pml4_vaddr = derived_cr3.ok_or_else(|| BridgeAuditError::new(E_BRIDGE_BOOT_INVARIANT_VIOLATION, "PM32 boot prefix did not install CR3 = spec.pml4_vaddr"))?;
    ensure_new!(efer_lme_nxe_set, E_BRIDGE_BOOT_INVARIANT_VIOLATION, "PM32 boot prefix did not enable IA32_EFER.LME|NXE");
    ensure_new!(cr0_pg_wp_set, E_BRIDGE_BOOT_INVARIANT_VIOLATION, "PM32 boot prefix did not enable CR0.PG|WP");
    let gdtr_vaddr = derived_gdtr.ok_or_else(|| BridgeAuditError::new(E_BRIDGE_BOOT_INVARIANT_VIOLATION, "PM32 boot prefix did not install GDT via lgdt"))?;
    Ok(DerivedPm32Boot { cr3_pml4_vaddr, gdtr_vaddr, saw_cld })
}

fn check_identity_nx_pages(
    image: &LoaderImage<StaticPvh>,
    pml4_vaddr: u64,
    page_tables_range: VaddrRange,
    range: VaddrRange,
    label: &str,
) -> Result<(), BridgeAuditError> {
    let (lo, hi) = page_mapped_span(range.start, range.len)?;
    let mut page = lo;
    while page < hi {
        let perms = walk_static_page_table(image, pml4_vaddr, page_tables_range, page)?;
        ensure_edge!(
            perms.present && !perms.user && perms.nx && perms.paddr == page,
            E_BRIDGE_BOOT_INVARIANT_VIOLATION, page, perms.paddr,
            "{label} page 0x{page:x} must be identity-mapped Ring-0 NX=1 (got present={} user={} nx={} paddr=0x{:x})",
            perms.present, perms.user, perms.nx, perms.paddr
        );
        page += PAGE_SIZE;
    }
    Ok(())
}

/// Proves EVERY 4 KiB page covering `[vaddr, vaddr + len)` is file-backed (`p_paddr == p_vaddr`)
/// AND identity-mapped (`phys == virt`, `P = 1`, `U/S = 0`, `NX = 1`) in the static 4-level PT.
fn verify_identity_mapped_file_backed_span(
    image: &LoaderImage<StaticPvh>,
    pml4_vaddr: u64,
    page_tables_range: VaddrRange,
    vaddr: u64,
    len: u64,
    label: &str,
) -> Result<(), BridgeAuditError> {
    let len_usize = usize::try_from(len).map_err(|_| BridgeAuditError::at(E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, format!("{label} span length {len} exceeds usize")))?;
    let _ = read_elf_vaddr_bytes(image, vaddr, len_usize)?;
    check_identity_nx_pages(image, pml4_vaddr, page_tables_range, VaddrRange::new(vaddr, len), label)
}

fn audit_elf_gdt(
    image: &LoaderImage<StaticPvh>,
    pml4_vaddr: u64,
    page_tables_range: VaddrRange,
    gdtr_vaddr: u64,
    gdt_idt_range: VaddrRange,
) -> Result<u64, BridgeAuditError> {
    verify_identity_mapped_file_backed_span(image, pml4_vaddr, page_tables_range, gdtr_vaddr, 10, "GDTR")?;
    let limit = read_elf_u16(image, gdtr_vaddr)?;
    let gdt_base = read_elf_u64(image, gdtr_vaddr + 2)?;
    let table_len = u64::from(limit) + 1;
    ensure_edge!(table_len >= 24, E_BRIDGE_BOOT_INVARIANT_VIOLATION, gdtr_vaddr, gdt_base, "GDT limit {limit} too small (need >= 23 for null + 0x08 + 0x10)");
    ensure_edge!(
        range_contains_span(gdt_idt_range, gdt_base, table_len), E_BRIDGE_BOOT_INVARIANT_VIOLATION, gdtr_vaddr, gdt_base,
        "GDT [0x{gdt_base:x}..+0x{table_len:x}) lies outside gdt_idt_range [0x{:x}..+0x{:x})", gdt_idt_range.start, gdt_idt_range.len
    );
    verify_identity_mapped_file_backed_span(image, pml4_vaddr, page_tables_range, gdt_base, table_len, "GDT")?;

    let null_desc = read_elf_u64(image, gdt_base)?;
    ensure_at!(null_desc == 0, E_BRIDGE_BOOT_INVARIANT_VIOLATION, gdt_base, "GDT[0] null descriptor must be 0, found 0x{null_desc:016x}");
    let code_desc = read_elf_u64(image, gdt_base + 8)?;
    let (code_acc, code_flags) = (((code_desc >> 40) & 0xFF) as u8, ((code_desc >> 52) & 0x0F) as u8);
    ensure_at!((code_acc & 0xF8) == 0x98 && (code_flags & 0x06) == 0x02, E_BRIDGE_BOOT_INVARIANT_VIOLATION, gdt_base + 8, "GDT selector 0x0008 (0x{code_desc:016x}) is not a valid 64-bit Ring-0 code segment");
    let data_desc = read_elf_u64(image, gdt_base + 16)?;
    let data_acc = ((data_desc >> 40) & 0xFF) as u8;
    ensure_at!((data_acc & 0xFA) == 0x92, E_BRIDGE_BOOT_INVARIANT_VIOLATION, gdt_base + 16, "GDT selector 0x0010 (0x{data_desc:016x}) is not a valid Ring-0 writable data segment");
    Ok(gdt_base)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StaticPtePerms { present: bool, writable: bool, user: bool, nx: bool, paddr: u64 }

fn walk_static_page_table(
    image: &LoaderImage<StaticPvh>, pml4_vaddr: u64, page_tables_range: VaddrRange, vaddr: u64,
) -> Result<StaticPtePerms, BridgeAuditError> {
    let indices = [(vaddr >> 39) & 0x1FF, (vaddr >> 30) & 0x1FF, (vaddr >> 21) & 0x1FF, (vaddr >> 12) & 0x1FF];
    let (mut table_addr, mut eff_rw, mut eff_us, mut eff_nx) = (pml4_vaddr, true, true, false);
    for (level, &idx) in indices.iter().enumerate() {
        ensure_edge!(
            range_contains_span(page_tables_range, table_addr, PAGE_SIZE), E_BRIDGE_BOOT_INVARIANT_VIOLATION, vaddr, table_addr,
            "page-table walk for 0x{vaddr:x} level {level} references table 0x{table_addr:x} outside page_tables_range"
        );
        let entry = read_elf_u64(image, table_addr + idx * 8)?;
        if (entry & PTE_PRESENT_BIT) == 0 {
            return Ok(StaticPtePerms { present: false, writable: false, user: false, nx: false, paddr: 0 });
        }
        eff_rw &= (entry & PTE_WRITABLE_BIT) != 0;
        eff_us &= (entry & PTE_USER_BIT) != 0;
        eff_nx |= (entry & PTE_NX_BIT) != 0;
        if level == 3 || ((level == 1 || level == 2) && (entry & PTE_PS_BIT) != 0) {
            let page_base = entry & PTE_ADDR_MASK;
            let paddr = match level {
                1 => (page_base & !0x3FFF_FFFF) | (vaddr & 0x3FFF_FFFF),
                2 => (page_base & !0x1F_FFFF) | (vaddr & 0x1F_FFFF),
                _ => page_base | (vaddr & 0xFFF),
            };
            return Ok(StaticPtePerms { present: true, writable: eff_rw, user: eff_us, nx: eff_nx, paddr });
        }
        table_addr = entry & PTE_ADDR_MASK;
    }
    unreachable!()
}

fn audit_static_wx_page_tables(
    image: &LoaderImage<StaticPvh>, pml4_vaddr: u64, spec: &ComposedNvmeBridgeSpec,
) -> Result<(), BridgeAuditError> {
    let check_pages = |range: VaddrRange, label: &str, expect_present: bool, expect_rw: bool, expect_nx: bool| -> Result<(), BridgeAuditError> {
        let (lo, hi) = page_mapped_span(range.start, range.len)?;
        let mut page = lo;
        while page < hi {
            let perms = walk_static_page_table(image, pml4_vaddr, spec.page_tables_range, page)?;
            if !expect_present {
                ensure_at!(!perms.present, E_BRIDGE_BOOT_INVARIANT_VIOLATION, page, "{label} page 0x{page:x} must be unmapped (P=0) in static page tables");
            } else {
                ensure_at!(perms.present, E_BRIDGE_BOOT_INVARIANT_VIOLATION, page, "{label} page 0x{page:x} is unmapped (P=0) in static page tables");
                ensure_edge!(perms.paddr == page, E_BRIDGE_BOOT_INVARIANT_VIOLATION, page, perms.paddr, "{label} page 0x{page:x} maps to non-identity paddr 0x{:x}", perms.paddr);
                ensure_at!(!perms.user, E_BRIDGE_BOOT_INVARIANT_VIOLATION, page, "{label} page 0x{page:x} has forbidden U/S=1 bit");
                ensure_at!(perms.writable == expect_rw && perms.nx == expect_nx, E_BRIDGE_BOOT_INVARIANT_VIOLATION, page, "{label} page 0x{page:x} W^X mismatch: got RW={} NX={}, expected RW={expect_rw} NX={expect_nx}", perms.writable, perms.nx);
            }
            page += PAGE_SIZE;
        }
        Ok(())
    };

    for seg in image.pt_loads() {
        if (seg.p_flags & PF_X) != 0 && seg.p_memsz > 0 {
            check_pages(VaddrRange::new(seg.p_vaddr, seg.p_memsz), "PF_X segment", true, false, false)?;
        }
    }
    check_pages(spec.stack_guard_range, "stack_guard", false, false, false)?;
    for (range, label) in [
        (spec.stack_range, "stack"),
        (VaddrRange::new(spec.os_world_vaddr, OS_WORLD_LEN), "os_world"),
        (VaddrRange::new(spec.io_buf_vaddr, spec.io_buf_len), "io_buf"),
        (spec.bridge_state_range, "bridge_state"),
        (VaddrRange::new(spec.nvme_iosq_vaddr, NVME_QUEUE_PAGE_LEN), "nvme_iosq"),
        (VaddrRange::new(spec.nvme_iocq_vaddr, NVME_QUEUE_PAGE_LEN), "nvme_iocq"),
        (spec.mmio_pt_pool_range, "mmio_pt_pool"),
    ] {
        check_pages(range, label, true, true, true)?;
    }
    for (idx, dma) in spec.runtime_dma_ranges.iter().enumerate() {
        check_pages(*dma, &format!("runtime_dma[{idx}]"), true, true, true)?;
    }
    for (range, label) in [
        (spec.page_tables_range, "page_tables"),
        (spec.gdt_idt_range, "gdt_idt"),
        (spec.nvme_admin_queues_range, "nvme_admin_queues"),
    ] {
        check_identity_nx_pages(image, pml4_vaddr, spec.page_tables_range, range, label)?;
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
        Self { regs: [None; 16], stack: Vec::new(), rsp_init: false, rsp_offset: None, df_clear: pm32_df_clear }
    }
    fn reset_rsp(&mut self) { self.rsp_init = false; self.rsp_offset = None; }
    fn set_reg(&mut self, dst: u8, val: Option<u64>, stack_top: u64) {
        self.regs[usize::from(dst)] = val;
        if dst == REG_RSP {
            if val == Some(stack_top) { self.rsp_init = true; self.rsp_offset = Some(0); } else { self.reset_rsp(); }
        }
    }
    fn push_val(&mut self, val: Option<u64>) {
        if self.stack.len() < 32 { self.stack.push(val); }
        self.rsp_offset = self.rsp_offset.and_then(|d| d.checked_sub(8));
        self.regs[usize::from(REG_RSP)] = self.regs[usize::from(REG_RSP)].and_then(|r| r.checked_sub(8));
    }
    fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for i in 0..16 {
            if self.regs[i].is_some() && self.regs[i] != other.regs[i] { self.regs[i] = None; changed = true; }
        }
        if self.stack != other.stack { self.stack.clear(); changed = true; }
        if self.rsp_init && !other.rsp_init { self.rsp_init = false; changed = true; }
        if self.rsp_offset.is_some() && self.rsp_offset != other.rsp_offset { self.rsp_offset = None; changed = true; }
        if self.df_clear && !other.df_clear { self.df_clear = false; changed = true; }
        changed
    }
}

fn eval_const_mem_addr(mem: MemAddr, next_vaddr: u64, regs: &[Option<u64>; 16]) -> Option<u64> {
    let mut acc: i128 = i128::from(mem.disp);
    if mem.rip_relative { acc += i128::from(next_vaddr); }
    if let Some(b) = mem.base { acc += i128::from(regs[usize::from(b)]?); }
    if let Some(ix) = mem.index { acc += i128::from(regs[usize::from(ix)]?) * i128::from(mem.scale); }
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
    let stack_top = spec.stack_range.checked_end().ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "stack_range end overflow"))?;
    let mut states: BTreeMap<u64, BootPrologueState> = BTreeMap::from([(derived_mode64_entry_vaddr, BootPrologueState::new(pm32_df_clear))]);
    let mut queue: VecDeque<u64> = VecDeque::from([derived_mode64_entry_vaddr]);

    let (mut idtr_candidates, mut mmio_pt_cursor_offs) = (BTreeSet::new(), BTreeSet::new());
    let mut runtime_rbp_values: Vec<Option<u64>> = Vec::new();
    let (mut runtime_entry_df_clear, mut runtime_entry_reached, mut runtime_entry_rsp_ok) = (true, false, true);

    while let Some(pc) = queue.pop_front() {
        let mut st = states[&pc].clone();
        if pc == spec.runtime_loop_entry_vaddr {
            runtime_entry_reached = true;
            runtime_rbp_values.push(st.regs[usize::from(REG_RBP)]);
            if !st.rsp_init || st.rsp_offset != Some(0) { runtime_entry_rsp_ok = false; }
            if !st.df_clear { runtime_entry_df_clear = false; }
            continue;
        }
        let insn = insns[&pc];
        let next = insn.next_vaddr();

        match insn.op {
            DetailedOp::Cld => st.df_clear = true,
            DetailedOp::Std => bail_at!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "forbidden STD (DF=1) in 64-bit boot prologue at 0x{pc:x}"),
            DetailedOp::MovRegImm { dst, imm, width, high8: _ } => {
                let val = (width >= 4).then_some(if width == 4 { imm & 0xFFFF_FFFF } else { imm });
                st.set_reg(dst, val, stack_top);
            }
            DetailedOp::MovRegReg { dst, src, width } => {
                let val = if width >= 4 { st.regs[usize::from(src)].map(|x| if width == 4 { x & 0xFFFF_FFFF } else { x }) } else { None };
                st.set_reg(dst, val, stack_top);
            }
            DetailedOp::Lea { dst, mem, width } => {
                let addr = eval_const_mem_addr(mem, next, &st.regs).map(|v| if width == 4 { v & 0xFFFF_FFFF } else { v });
                st.set_reg(dst, addr, stack_top);
            }
            DetailedOp::PushImm { imm } => st.push_val(Some(imm as u64)),
            DetailedOp::PushReg { src } => st.push_val(st.regs[usize::from(src)]),
            DetailedOp::PushMem { mem: _ } => st.push_val(None),
            DetailedOp::PopReg { dst } => {
                let val = st.stack.pop().flatten();
                st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_add(8));
                st.regs[usize::from(REG_RSP)] = st.regs[usize::from(REG_RSP)].and_then(|r| r.checked_add(8));
                st.regs[usize::from(dst)] = val;
                if dst == REG_RSP { st.reset_rsp(); }
            }
            DetailedOp::AluRegReg { op: AluOp::Xor, dst, src, width } if dst == src && width >= 4 => {
                st.regs[usize::from(dst)] = Some(0);
                if dst == REG_RSP { st.reset_rsp(); }
            }
            DetailedOp::AluRegImm { op, dst, imm, width, high8: _ } => {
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
                    if width == 8 && op == AluOp::Add { st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_add(imm)); }
                    else if width == 8 && op == AluOp::Sub { st.rsp_offset = st.rsp_offset.and_then(|d| d.checked_sub(imm)); }
                    else { st.reset_rsp(); }
                }
            }
            DetailedOp::StoreMemImm { mem, imm, width } => {
                let stored = if width == 4 { (imm as u64) & 0xFFFF_FFFF } else { imm as u64 };
                if width >= 4 && stored == spec.mmio_pt_pool_range.start {
                    if let Some(addr) = eval_const_mem_addr(mem, next, &st.regs) {
                        if range_contains_span(spec.bridge_state_range, addr, u64::from(width)) {
                            mmio_pt_cursor_offs.insert(addr - spec.bridge_state_range.start);
                        }
                    }
                }
            }
            DetailedOp::StoreMemReg { mem, src, width } => {
                if width >= 4 && st.regs[usize::from(src)] == Some(spec.mmio_pt_pool_range.start) {
                    if let Some(addr) = eval_const_mem_addr(mem, next, &st.regs) {
                        if range_contains_span(spec.bridge_state_range, addr, u64::from(width)) {
                            mmio_pt_cursor_offs.insert(addr - spec.bridge_state_range.start);
                        }
                    }
                }
            }
            DetailedOp::Lidt { mem } => {
                let idtr = eval_const_mem_addr(mem, next, &st.regs).ok_or_else(|| {
                    BridgeAuditError::at(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, format!("Mode64 lidt at 0x{pc:x} does not resolve to a constant IDTR address"))
                })?;
                ensure_edge!(range_contains_span(spec.gdt_idt_range, idtr, 10), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, idtr, "Mode64 lidt at 0x{pc:x} loads IDTR 0x{idtr:x} outside gdt_idt_range");
                idtr_candidates.insert(idtr);
            }
            DetailedOp::CallRel32 { disp32: _, target: _ } => {
                for r in CALLER_SAVED_REGS { st.regs[usize::from(r)] = None; }
            }
            DetailedOp::MovExtendRegReg { dst, src: _, dst_width: _, src_width: _, extend: _, src_high8: _ }
            | DetailedOp::LoadMem { dst, mem: _, width: _, sign_extend: _ }
            | DetailedOp::AluRegReg { op: _, dst, src: _, width: _ }
            | DetailedOp::AluRegMem { op: _, dst, mem: _, width: _ }
            | DetailedOp::IncDecReg { dst, delta: _, width: _ }
            | DetailedOp::UnaryReg { dst }
            | DetailedOp::CmovReg { dst }
            | DetailedOp::SetccReg { dst }
            | DetailedOp::MovFromCr { cr: _, dst }
            | DetailedOp::XchgMemReg { mem: _, reg: dst, width: _ } => {
                st.regs[usize::from(dst)] = None;
                if dst == REG_RSP { st.reset_rsp(); }
            }
            DetailedOp::MulDiv | DetailedOp::Rdmsr | DetailedOp::Rdtsc => {
                st.regs[usize::from(REG_RAX)] = None;
                st.regs[usize::from(REG_RDX)] = None;
            }
            DetailedOp::PortIn { port_imm: _, width: _ } => st.regs[usize::from(REG_RAX)] = None,
            DetailedOp::XchgRegReg { a, b, width, a_high8, b_high8 } => {
                if width == 8 && !a_high8 && !b_high8 { st.regs.swap(usize::from(a), usize::from(b)); }
                else { st.regs[usize::from(a)] = None; st.regs[usize::from(b)] = None; }
                if a == REG_RSP || b == REG_RSP { st.reset_rsp(); }
            }
            DetailedOp::RepMovs { width: _, rep: _ } | DetailedOp::RepStos { width: _, rep: _ } | DetailedOp::Lods { width: _, rep: _ } => {
                for r in [REG_RCX, REG_RSI, REG_RDI] { st.regs[usize::from(r)] = None; }
            }
            DetailedOp::MovSreg { src } => {
                if let Some(sel) = st.regs[usize::from(src)] {
                    ensure_at!((sel & 0xFFFF) == 0x0010, E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "Mode64 mov sreg at 0x{pc:x} loads selector 0x{:04x}, expected 0x0010", sel & 0xFFFF);
                }
            }
            DetailedOp::Nop | DetailedOp::Cli | DetailedOp::Sti | DetailedOp::Hlt | DetailedOp::Ret
            | DetailedOp::Iretq | DetailedOp::JmpRel { target: _ } | DetailedOp::Jcc { cond: _, target: _ }
            | DetailedOp::LoopRel8 { target: _ } | DetailedOp::FarJmp32To64 { target: _, selector: _ }
            | DetailedOp::MovToCr { cr: _, src: _ } | DetailedOp::Wrmsr | DetailedOp::Lgdt { mem: _ }
            | DetailedOp::Invlpg { mem: _ } | DetailedOp::Fence | DetailedOp::PortOut { port_imm: _, width: _ }
            | DetailedOp::AluMemImm { op: _, mem: _, imm: _, width: _ } | DetailedOp::AluMemReg { op: _, mem: _, src: _, width: _ }
            | DetailedOp::IncDecMem { mem: _, width: _ } | DetailedOp::UnaryMem { mem: _, width: _ }
            | DetailedOp::CmpTestRegReg { is_test: _, a: _, b: _, width: _ }
            | DetailedOp::CmpTestRegImm { is_test: _, a: _, imm: _, width: _, high8: _ }
            | DetailedOp::CmpTestMem { mem: _ } | DetailedOp::SetccMem { mem: _ } => {}
        }

        if let Some(succs) = intra_succs.get(&pc) {
            for &succ in succs {
                if let Some(existing) = states.get_mut(&succ) {
                    if existing.join_from(&st) { queue.push_back(succ); }
                } else {
                    states.insert(succ, st.clone());
                    queue.push_back(succ);
                }
            }
        }
    }

    ensure_edge!(runtime_entry_reached, E_BRIDGE_BOOT_INVARIANT_VIOLATION, derived_mode64_entry_vaddr, spec.runtime_loop_entry_vaddr, "runtime_loop_entry_vaddr 0x{:x} is unreachable from Mode64 boot entry 0x{derived_mode64_entry_vaddr:x}", spec.runtime_loop_entry_vaddr);
    ensure_edge!(runtime_entry_rsp_ok, E_BRIDGE_BOOT_INVARIANT_VIOLATION, derived_mode64_entry_vaddr, stack_top, "Mode64 boot prologue does not initialize rsp = stack_top (0x{stack_top:x}) on all paths reaching runtime_loop_entry_vaddr");
    ensure_new!(idtr_candidates.len() == 1, E_BRIDGE_BOOT_INVARIANT_VIOLATION, "Mode64 boot prologue must execute exactly one unique lidt into gdt_idt_range (found {})", idtr_candidates.len());
    let idtr_vaddr = *idtr_candidates.iter().next().unwrap();

    verify_identity_mapped_file_backed_span(image, pml4_vaddr, spec.page_tables_range, idtr_vaddr, 10, "IDTR")?;
    let idt_limit = read_elf_u16(image, idtr_vaddr)?;
    let idt_base_vaddr = read_elf_u64(image, idtr_vaddr + 2)?;
    let idt_len = u64::from(idt_limit) + 1;
    let min_idt_len = (IDT_ARCH_VECTOR_COUNT * 16) as u64;
    ensure_edge!(idt_len >= min_idt_len, E_BRIDGE_BOOT_INVARIANT_VIOLATION, idtr_vaddr, idt_base_vaddr, "IDT limit {idt_limit} covers only {idt_len} bytes, need >= {min_idt_len} for all 32 exception vectors");
    ensure_edge!(range_contains_span(spec.gdt_idt_range, idt_base_vaddr, idt_len), E_BRIDGE_BOOT_INVARIANT_VIOLATION, idtr_vaddr, idt_base_vaddr, "IDT [0x{idt_base_vaddr:x}..+0x{idt_len:x}) lies outside gdt_idt_range");
    verify_identity_mapped_file_backed_span(image, pml4_vaddr, spec.page_tables_range, idt_base_vaddr, idt_len, "IDT")?;

    let mut idt_handler_vaddrs = Vec::with_capacity(IDT_ARCH_VECTOR_COUNT);
    for vec_idx in 0..IDT_ARCH_VECTOR_COUNT {
        let desc_addr = idt_base_vaddr + (vec_idx as u64) * 16;
        let off_lo = read_elf_u16(image, desc_addr)?;
        let selector = read_elf_u16(image, desc_addr + 2)?;
        let ist_type = read_elf_vaddr_bytes(image, desc_addr + 4, 2)?;
        let (ist, type_attr) = (ist_type[0], ist_type[1]);
        let off_mid = read_elf_u16(image, desc_addr + 6)?;
        let off_hi = read_elf_u32(image, desc_addr + 8)?;
        let reserved = read_elf_u32(image, desc_addr + 12)?;
        ensure_at!(selector == 0x0008 && ist == 0 && type_attr == 0x8E && reserved == 0, E_BRIDGE_BOOT_INVARIANT_VIOLATION, desc_addr, "IDT[{vec_idx}] invalid 64-bit interrupt gate: selector=0x{selector:04x} ist={ist} type_attr=0x{type_attr:02x} reserved=0x{reserved:x}");
        let handler_vaddr = u64::from(off_lo) | (u64::from(off_mid) << 16) | (u64::from(off_hi) << 32);
        ensure_edge!(handler_vaddr >= derived_mode64_entry_vaddr && insns.contains_key(&handler_vaddr), E_BRIDGE_BOOT_INVARIANT_VIOLATION, desc_addr, handler_vaddr, "IDT[{vec_idx}] handler 0x{handler_vaddr:x} does not land on a decoded Mode64 instruction boundary inside bridge_rx_range");
        idt_handler_vaddrs.push(handler_vaddr);
    }

    let runtime_entry_rbp = (!runtime_rbp_values.is_empty() && runtime_rbp_values.iter().all(|v| *v == Some(spec.bridge_state_range.start)))
        .then_some(spec.bridge_state_range.start);
    let mmio_pt_cursor_state_off = (mmio_pt_cursor_offs.len() == 1).then(|| mmio_pt_cursor_offs.into_iter().next()).flatten();
    Ok(DerivedBootPrologue {
        idtr_vaddr, idt_base_vaddr, idt_handler_vaddrs, runtime_entry_rbp, mmio_pt_cursor_state_off,
        saw_cld: runtime_entry_reached && runtime_entry_df_clear,
    })
}

fn bfs_intra(seeds: impl IntoIterator<Item = u64>, intra_succs: &BTreeMap<u64, Vec<u64>>, stop_at: Option<u64>) -> BTreeSet<u64> {
    let (mut visited, mut queue) = (BTreeSet::new(), VecDeque::new());
    for s in seeds { if visited.insert(s) { queue.push_back(s); } }
    while let Some(u) = queue.pop_front() {
        if stop_at == Some(u) { continue; }
        if let Some(succs) = intra_succs.get(&u) {
            for &v in succs { if visited.insert(v) { queue.push_back(v); } }
        }
    }
    visited
}

fn bfs_interproc(seeds: impl IntoIterator<Item = u64>, intra_succs: &BTreeMap<u64, Vec<u64>>, internal_call_targets: &BTreeMap<u64, u64>) -> BTreeSet<u64> {
    let (mut visited, mut queue) = (BTreeSet::new(), VecDeque::new());
    for s in seeds { if visited.insert(s) { queue.push_back(s); } }
    while let Some(u) = queue.pop_front() {
        if let Some(succs) = intra_succs.get(&u) {
            for &v in succs { if visited.insert(v) { queue.push_back(v); } }
        }
        if let Some(&callee) = internal_call_targets.get(&u) {
            if visited.insert(callee) { queue.push_back(callee); }
        }
    }
    visited
}

fn nodes_reaching_hlt(
    restrict: Option<&BTreeSet<u64>>,
    insns: &BTreeMap<u64, DetailedInsn>,
    intra_succs: &BTreeMap<u64, Vec<u64>>,
) -> BTreeSet<u64> {
    let allowed = |pc: u64| restrict.is_none_or(|s| s.contains(&pc));
    let mut rev: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for (&u, succs) in intra_succs {
        if !allowed(u) { continue; }
        for &v in succs {
            if allowed(v) { rev.entry(v).or_default().push(u); }
        }
    }
    let (mut reaches, mut q) = (BTreeSet::new(), VecDeque::new());
    for (&pc, insn) in insns {
        if allowed(pc) && insn.op == DetailedOp::Hlt { reaches.insert(pc); q.push_back(pc); }
    }
    while let Some(v) = q.pop_front() {
        if let Some(preds) = rev.get(&v) {
            for &p in preds { if reaches.insert(p) { q.push_back(p); } }
        }
    }
    reaches
}

fn is_privileged_boot_op(op: DetailedOp) -> bool {
    matches!(
        op,
        DetailedOp::MovFromCr { cr: _, dst: _ } | DetailedOp::MovToCr { cr: _, src: _ }
        | DetailedOp::Rdmsr | DetailedOp::Wrmsr | DetailedOp::Lgdt { mem: _ } | DetailedOp::Lidt { mem: _ }
        | DetailedOp::Invlpg { mem: _ } | DetailedOp::MovSreg { src: _ } | DetailedOp::Sti
        | DetailedOp::Iretq | DetailedOp::FarJmp32To64 { target: _, selector: _ }
    )
}

fn op_writes_non_stack_memory(op: DetailedOp) -> bool {
    matches!(
        op,
        DetailedOp::StoreMemReg { mem: _, src: _, width: _ } | DetailedOp::StoreMemImm { mem: _, imm: _, width: _ }
        | DetailedOp::AluMemImm { op: _, mem: _, imm: _, width: _ } | DetailedOp::AluMemReg { op: _, mem: _, src: _, width: _ }
        | DetailedOp::IncDecMem { mem: _, width: _ } | DetailedOp::UnaryMem { mem: _, width: _ }
        | DetailedOp::SetccMem { mem: _ } | DetailedOp::XchgMemReg { mem: _, reg: _, width: _ }
        | DetailedOp::RepMovs { width: _, rep: _ } | DetailedOp::RepStos { width: _, rep: _ }
    )
}

fn compute_terminal_poweroff_nodes(
    insns: &BTreeMap<u64, DetailedInsn>,
    intra_succs: &BTreeMap<u64, Vec<u64>>,
    internal_call_targets: &BTreeMap<u64, u64>,
    root_exit_insns: &BTreeSet<u64>,
) -> BTreeSet<u64> {
    let can_reach_hlt = nodes_reaching_hlt(None, insns, intra_succs);
    can_reach_hlt.iter().copied().filter(|&start| {
        bfs_intra([start], intra_succs, None).iter().all(|&pc| {
            let op = insns[&pc].op;
            !matches!(op, DetailedOp::Ret | DetailedOp::Iretq)
                && !is_privileged_boot_op(op) && !op_writes_non_stack_memory(op)
                && !internal_call_targets.contains_key(&pc) && !root_exit_insns.contains(&pc)
                && can_reach_hlt.contains(&pc)
        })
    }).collect()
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
    let reaches_hlt = nodes_reaching_hlt(Some(&idt_top_nodes), insns, intra_succs);

    let mut idt_called_helpers = BTreeSet::new();
    for &pc in &idt_top_nodes {
        let op = insns[&pc].op;
        ensure_at!(op != DetailedOp::Iretq, E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "IDT fault handler at 0x{pc:x} executes forbidden iretq (must be terminal)");
        ensure_at!(op != DetailedOp::Ret, E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "top-level IDT fault handler at 0x{pc:x} executes forbidden ret");
        ensure_at!(!root_exit_insns.contains(&pc), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "IDT fault handler at 0x{pc:x} calls os_step");
        ensure_at!(!is_privileged_boot_op(op) && !op_writes_non_stack_memory(op), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "IDT fault handler at 0x{pc:x} executes forbidden privileged/memory-write op {op:?}");
        ensure_at!(reaches_hlt.contains(&pc), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "IDT fault handler node 0x{pc:x} cannot reach terminal hlt");
        if let Some(&callee) = internal_call_targets.get(&pc) { idt_called_helpers.insert(callee); }
    }
    for &pc in &bfs_interproc(idt_called_helpers.iter().copied(), intra_succs, internal_call_targets) {
        let op = insns[&pc].op;
        ensure_at!(
            op != DetailedOp::Iretq && !root_exit_insns.contains(&pc) && !is_privileged_boot_op(op) && !op_writes_non_stack_memory(op),
            E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, "helper called from IDT handler executes forbidden op {op:?} at 0x{pc:x}"
        );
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
struct HelperStackState { rsp_delta: i64, reg_rsp_off: [Option<i64>; 16] }

impl HelperStackState {
    fn entry() -> Self {
        let mut reg_rsp_off = [None; 16];
        reg_rsp_off[usize::from(REG_RSP)] = Some(0);
        Self { rsp_delta: 0, reg_rsp_off }
    }
    fn set_rsp(&mut self, new_d: i64, pc: u64, h: u64) -> Result<(), BridgeAuditError> {
        ensure_edge!((-4096..=0).contains(&new_d), E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} rsp_delta={new_d} out of [-4096..0] at 0x{pc:x}");
        self.rsp_delta = new_d;
        self.reg_rsp_off[usize::from(REG_RSP)] = Some(new_d);
        Ok(())
    }
}

fn check_helper_mem_write_not_ret_slot(mem: MemAddr, width: u8, st: &HelperStackState, pc: u64) -> Result<(), BridgeAuditError> {
    ensure_at!(mem.index.is_none_or(|ix| st.reg_rsp_off[usize::from(ix)].is_none()), E_BRIDGE_UNSAFE_HELPER_RET, pc, "helper at 0x{pc:x} performs indexed stack write that may overwrite [rsp] return slot");
    if let Some(b_off) = mem.base.and_then(|b| st.reg_rsp_off[usize::from(b)]) {
        ensure_at!(mem.index.is_none(), E_BRIDGE_UNSAFE_HELPER_RET, pc, "helper at 0x{pc:x} performs indexed write relative to stack pointer");
        let off = b_off.checked_add(mem.disp).ok_or_else(|| BridgeAuditError::at(E_BRIDGE_UNSAFE_HELPER_RET, pc, format!("helper stack write offset overflow at 0x{pc:x}")))?;
        let end = off.checked_add(i64::from(width)).ok_or_else(|| BridgeAuditError::at(E_BRIDGE_UNSAFE_HELPER_RET, pc, format!("helper stack write end overflow at 0x{pc:x}")))?;
        ensure_at!(end <= 0 && off >= st.rsp_delta, E_BRIDGE_UNSAFE_HELPER_RET, pc, "helper write at 0x{pc:x} targets stack offset [{off}..{end}) overlapping return slot [0..8) or outside frame [{}, 0)", st.rsp_delta);
    }
    Ok(())
}

fn audit_internal_helpers(ctx: &HelperAuditCtx<'_>) -> Result<BTreeMap<u64, BTreeSet<u64>>, BridgeAuditError> {
    let idt_entry_set: BTreeSet<u64> = ctx.idt_handler_vaddrs.iter().copied().collect();
    for &pc in ctx.top_level_nodes {
        ensure_at!(ctx.insns[&pc].op != DetailedOp::Ret, E_BRIDGE_UNSAFE_HELPER_RET, pc, "top-level bridge code at 0x{pc:x} executes ret without a valid caller frame");
    }

    let (mut helper_bodies, mut helper_call_graph) = (BTreeMap::new(), BTreeMap::new());
    for &h in ctx.helper_entries {
        ensure_at!(!idt_entry_set.contains(&h) && !ctx.reserved_top_entries.contains(&h), E_BRIDGE_UNSAFE_HELPER_RET, h, "internal call target 0x{h:x} aliases a top-level or IDT fault handler entry");
        let body = bfs_intra([h], ctx.intra_succs, None);
        let mut callees = BTreeSet::new();
        for &pc in &body {
            ensure_edge!(!idt_entry_set.contains(&pc) && !ctx.idt_only_nodes.contains(&pc), E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} body node 0x{pc:x} overlaps terminal IDT fault stub");
            ensure_edge!(ctx.insns[&pc].op != DetailedOp::Iretq, E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} executes forbidden iretq at 0x{pc:x}");
            if let Some(&callee) = ctx.internal_call_targets.get(&pc) { callees.insert(callee); }
        }
        helper_bodies.insert(h, body);
        helper_call_graph.insert(h, callees);
    }

    // Strict call-graph acyclicity (zero direct or mutual recursion) via 3-color DFS.
    let mut color: BTreeMap<u64, u8> = BTreeMap::new();
    for &h in ctx.helper_entries {
        if color.get(&h).copied().unwrap_or(0) != 0 { continue; }
        let mut stack = vec![(h, false)];
        while let Some((node, exiting)) = stack.pop() {
            if exiting { color.insert(node, 2); continue; }
            match color.get(&node).copied().unwrap_or(0) {
                2 => continue,
                1 => bail_at!(E_BRIDGE_UNSAFE_HELPER_RET, node, "recursive helper call cycle detected at 0x{node:x}"),
                _ => {}
            }
            color.insert(node, 1);
            stack.push((node, true));
            if let Some(callees) = helper_call_graph.get(&node) {
                for &callee in callees {
                    match color.get(&callee).copied().unwrap_or(0) {
                        1 => bail_edge!(E_BRIDGE_UNSAFE_HELPER_RET, node, callee, "recursive helper call edge 0x{node:x} -> 0x{callee:x} forbidden"),
                        0 => stack.push((callee, false)),
                        _ => {}
                    }
                }
            }
        }
    }

    // Per-helper stack-balance fixed-point & `[rsp_0 .. rsp_0 + 8)` return-slot non-overwrite.
    for (&h, body) in &helper_bodies {
        let mut states = BTreeMap::from([(h, HelperStackState::entry())]);
        let mut queue = VecDeque::from([h]);
        while let Some(pc) = queue.pop_front() {
            let mut st = states[&pc].clone();
            let insn = ctx.insns[&pc];
            match insn.op {
                DetailedOp::PushReg { src: _ } | DetailedOp::PushImm { imm: _ } | DetailedOp::PushMem { mem: _ } => {
                    st.set_rsp(st.rsp_delta - 8, pc, h)?;
                }
                DetailedOp::PopReg { dst } => {
                    ensure_edge!(dst != REG_RSP, E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} executes forbidden `pop rsp` at 0x{pc:x}");
                    st.set_rsp(st.rsp_delta + 8, pc, h)?;
                    st.reg_rsp_off[usize::from(dst)] = None;
                }
                DetailedOp::AluRegImm { op, dst: REG_RSP, imm, width: 8, high8: false } if matches!(op, AluOp::Add | AluOp::Sub) => {
                    let next_delta = if op == AluOp::Sub { st.rsp_delta.checked_sub(imm) } else { st.rsp_delta.checked_add(imm) }
                        .ok_or_else(|| BridgeAuditError::edge(E_BRIDGE_UNSAFE_HELPER_RET, pc, h, format!("helper 0x{h:x} rsp arithmetic overflow at 0x{pc:x}")))?;
                    st.set_rsp(next_delta, pc, h)?;
                }
                DetailedOp::MovRegReg { dst, src, width } => {
                    let next_off = (width == 8).then(|| st.reg_rsp_off[usize::from(src)]).flatten();
                    if dst == REG_RSP {
                        let Some(new_d) = next_off else { bail_edge!(E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} overwrites rsp with non-tracked value at 0x{pc:x}"); };
                        st.set_rsp(new_d, pc, h)?;
                    } else {
                        st.reg_rsp_off[usize::from(dst)] = next_off;
                    }
                }
                DetailedOp::Lea { dst, mem, width } => {
                    let derived = (width == 8 && !mem.rip_relative && mem.index.is_none())
                        .then(|| mem.base.and_then(|b| st.reg_rsp_off[usize::from(b)]).and_then(|b_off| b_off.checked_add(mem.disp)))
                        .flatten();
                    if dst == REG_RSP {
                        let Some(new_d) = derived else { bail_edge!(E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} computes untracked lea rsp at 0x{pc:x}"); };
                        st.set_rsp(new_d, pc, h)?;
                    } else {
                        st.reg_rsp_off[usize::from(dst)] = derived;
                    }
                }
                DetailedOp::StoreMemReg { mem, src: _, width } | DetailedOp::StoreMemImm { mem, imm: _, width }
                | DetailedOp::AluMemImm { op: _, mem, imm: _, width } | DetailedOp::AluMemReg { op: _, mem, src: _, width }
                | DetailedOp::IncDecMem { mem, width } | DetailedOp::UnaryMem { mem, width } => {
                    check_helper_mem_write_not_ret_slot(mem, width, &st, pc)?;
                }
                DetailedOp::SetccMem { mem } => check_helper_mem_write_not_ret_slot(mem, 1, &st, pc)?,
                DetailedOp::XchgMemReg { mem, reg, width } => {
                    check_helper_mem_write_not_ret_slot(mem, width, &st, pc)?;
                    ensure_edge!(reg != REG_RSP, E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} modifies rsp via xchg at 0x{pc:x}");
                    st.reg_rsp_off[usize::from(reg)] = None;
                }
                DetailedOp::RepMovs { width: _, rep: _ } | DetailedOp::RepStos { width: _, rep: _ } => {
                    ensure_edge!(st.reg_rsp_off[usize::from(REG_RDI)].is_none(), E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} executes rep movs/stos targeting stack at 0x{pc:x}");
                    for r in [REG_RCX, REG_RSI, REG_RDI] { st.reg_rsp_off[usize::from(r)] = None; }
                }
                DetailedOp::CallRel32 { disp32: _, target: _ } => {
                    for r in CALLER_SAVED_REGS { st.reg_rsp_off[usize::from(r)] = None; }
                }
                DetailedOp::Ret => {
                    ensure_edge!(st.rsp_delta == 0, E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} returns with unbalanced stack rsp_delta={} at 0x{pc:x}", st.rsp_delta);
                    continue;
                }
                DetailedOp::XchgRegReg { a, b, width, a_high8, b_high8 } => {
                    ensure_edge!(a != REG_RSP && b != REG_RSP, E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} modifies rsp via xchg at 0x{pc:x}");
                    if width == 8 && !a_high8 && !b_high8 { st.reg_rsp_off.swap(usize::from(a), usize::from(b)); }
                    else { st.reg_rsp_off[usize::from(a)] = None; st.reg_rsp_off[usize::from(b)] = None; }
                }
                DetailedOp::MovRegImm { dst, imm: _, width: _, high8: _ }
                | DetailedOp::MovExtendRegReg { dst, src: _, dst_width: _, src_width: _, extend: _, src_high8: _ }
                | DetailedOp::LoadMem { dst, mem: _, width: _, sign_extend: _ }
                | DetailedOp::AluRegImm { op: _, dst, imm: _, width: _, high8: _ }
                | DetailedOp::AluRegReg { op: _, dst, src: _, width: _ }
                | DetailedOp::AluRegMem { op: _, dst, mem: _, width: _ }
                | DetailedOp::IncDecReg { dst, delta: _, width: _ }
                | DetailedOp::UnaryReg { dst } | DetailedOp::CmovReg { dst }
                | DetailedOp::SetccReg { dst } | DetailedOp::MovFromCr { cr: _, dst } => {
                    ensure_edge!(dst != REG_RSP, E_BRIDGE_UNSAFE_HELPER_RET, pc, h, "helper 0x{h:x} executes untracked write {:?} to rsp at 0x{pc:x}", insn.op);
                    st.reg_rsp_off[usize::from(dst)] = None;
                }
                DetailedOp::MulDiv | DetailedOp::Rdmsr | DetailedOp::Rdtsc => {
                    st.reg_rsp_off[usize::from(REG_RAX)] = None;
                    st.reg_rsp_off[usize::from(REG_RDX)] = None;
                }
                DetailedOp::PortIn { port_imm: _, width: _ } => st.reg_rsp_off[usize::from(REG_RAX)] = None,
                DetailedOp::Lods { width: _, rep: _ } => {
                    for r in [REG_RAX, REG_RSI, REG_RCX] { st.reg_rsp_off[usize::from(r)] = None; }
                }
                DetailedOp::Std => bail_edge!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "forbidden STD (DF=1) in helper 0x{h:x} at 0x{pc:x}"),
                DetailedOp::Nop | DetailedOp::Cli | DetailedOp::Sti | DetailedOp::Cld | DetailedOp::Hlt
                | DetailedOp::Iretq | DetailedOp::JmpRel { target: _ } | DetailedOp::Jcc { cond: _, target: _ }
                | DetailedOp::LoopRel8 { target: _ } | DetailedOp::FarJmp32To64 { target: _, selector: _ }
                | DetailedOp::MovToCr { cr: _, src: _ } | DetailedOp::Wrmsr | DetailedOp::Lgdt { mem: _ }
                | DetailedOp::Lidt { mem: _ } | DetailedOp::Invlpg { mem: _ } | DetailedOp::MovSreg { src: _ }
                | DetailedOp::Fence | DetailedOp::PortOut { port_imm: _, width: _ }
                | DetailedOp::CmpTestRegReg { is_test: _, a: _, b: _, width: _ }
                | DetailedOp::CmpTestRegImm { is_test: _, a: _, imm: _, width: _, high8: _ }
                | DetailedOp::CmpTestMem { mem: _ } => {}
            }

            if let Some(succs) = ctx.intra_succs.get(&pc) {
                for &succ in succs {
                    if !body.contains(&succ) { continue; }
                    if let Some(existing) = states.get_mut(&succ) {
                        ensure_edge!(existing.rsp_delta == st.rsp_delta, E_BRIDGE_UNSAFE_HELPER_RET, succ, h, "helper 0x{h:x} has inconsistent stack depth ({} vs {}) at merge 0x{succ:x}", existing.rsp_delta, st.rsp_delta);
                        let mut changed = false;
                        for r in 0..16 {
                            if existing.reg_rsp_off[r].is_some() && existing.reg_rsp_off[r] != st.reg_rsp_off[r] {
                                existing.reg_rsp_off[r] = None;
                                changed = true;
                            }
                        }
                        if changed { queue.push_back(succ); }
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
enum PtLevel { Pml4, Pdpt, Pd }

impl PtLevel {
    const fn child(self) -> Option<Self> {
        match self { Self::Pml4 => Some(Self::Pdpt), Self::Pdpt => Some(Self::Pd), Self::Pd => None }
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
    PoolCursorBounded { flags: u64, installed_for_level: Option<PtLevel> },
    Bits { must_set: u64 },
}

impl MmioSym {
    fn must_set_bits(self) -> u64 {
        match self {
            Self::Const(v) => v,
            Self::LowByteConst(b) => u64::from(b),
            Self::Bar0Frame2M { flags } | Self::PoolCursorBounded { flags, installed_for_level: _ } => flags,
            Self::Bits { must_set } => must_set,
            Self::Unknown | Self::TableIndex | Self::Cr3Reload | Self::Bar0Arg
            | Self::TablePtr(_) | Self::TablePte(_) | Self::TablePtePresent(_)
            | Self::PoolCursorUnchecked => 0,
        }
    }

    fn join(self, other: Self) -> Self {
        if self == other { return self; }
        match (self, other) {
            (Self::TableIndex, Self::Const(v)) | (Self::Const(v), Self::TableIndex) if v < 512 => Self::TableIndex,
            (Self::Const(a), Self::Const(b)) if a < 512 && b < 512 => Self::TableIndex,
            (Self::Bar0Frame2M { flags: a }, Self::Bar0Frame2M { flags: b }) => Self::Bar0Frame2M { flags: a & b },
            (Self::TablePtePresent(lvl), Self::PoolCursorBounded { flags: _, installed_for_level: Some(child) })
            | (Self::PoolCursorBounded { flags: _, installed_for_level: Some(child) }, Self::TablePtePresent(lvl))
                if lvl.child() == Some(child) => Self::TablePtePresent(lvl),
            (Self::PoolCursorBounded { flags: a, installed_for_level: la }, Self::PoolCursorBounded { flags: b, installed_for_level: lb })
                if la == lb => Self::PoolCursorBounded { flags: a & b, installed_for_level: la },
            (Self::TablePte(a), Self::TablePtePresent(b)) | (Self::TablePtePresent(a), Self::TablePte(b)) if a == b => Self::TablePte(a),
            _ => {
                let common = self.must_set_bits() & other.must_set_bits();
                if common != 0 { Self::Bits { must_set: common } } else { Self::Unknown }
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
struct BootMmioState { regs: [MmioSym; 16], flags: MmioFlags, cursor_bump_available: bool }

impl BootMmioState {
    fn entry(bridge_state_start: u64) -> Self {
        let mut regs = [MmioSym::Unknown; 16];
        regs[usize::from(REG_RBP)] = MmioSym::Const(bridge_state_start);
        regs[usize::from(REG_RDI)] = MmioSym::Bar0Arg;
        Self { regs, flags: MmioFlags::None, cursor_bump_available: false }
    }

    fn table_level_key(&self) -> (Option<PtLevel>, Option<PtLevel>) {
        let (mut min_lvl, mut max_lvl): (Option<PtLevel>, Option<PtLevel>) = (None, None);
        for sym in self.regs {
            if let MmioSym::TablePtr(lvl) = sym {
                min_lvl = Some(min_lvl.map_or(lvl, |c| c.min(lvl)));
                max_lvl = Some(max_lvl.map_or(lvl, |c| c.max(lvl)));
            }
        }
        (min_lvl, max_lvl)
    }

    fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for r in 0..16 {
            let merged = self.regs[r].join(other.regs[r]);
            if merged != self.regs[r] { self.regs[r] = merged; changed = true; }
        }
        if self.flags != MmioFlags::None && self.flags != other.flags { self.flags = MmioFlags::None; changed = true; }
        let merged_bump = self.cursor_bump_available && other.cursor_bump_available;
        if merged_bump != self.cursor_bump_available { self.cursor_bump_available = merged_bump; changed = true; }
        changed
    }
}

fn apply_mmio_set_bits(
    cur: MmioSym, mask: u64, allow_low_byte: bool, pool_ok: bool, bar0_ok: bool, upper_keep_mask: u64,
) -> MmioSym {
    match cur {
        MmioSym::Const(c) => MmioSym::Const((c | mask) & upper_keep_mask),
        MmioSym::LowByteConst(b) if allow_low_byte => MmioSym::LowByteConst(b | ((mask & 0xFF) as u8)),
        MmioSym::PoolCursorBounded { flags, installed_for_level } => {
            if pool_ok { MmioSym::PoolCursorBounded { flags: flags | mask, installed_for_level } } else { MmioSym::Unknown }
        }
        MmioSym::Bar0Frame2M { flags } => {
            if bar0_ok { MmioSym::Bar0Frame2M { flags: flags | mask } } else { MmioSym::Unknown }
        }
        MmioSym::Bits { must_set } => MmioSym::Bits { must_set: (must_set | mask) & upper_keep_mask },
        MmioSym::LowByteConst(b) => MmioSym::Bits { must_set: (u64::from(b) | mask) & upper_keep_mask },
        MmioSym::Unknown | MmioSym::TableIndex | MmioSym::Cr3Reload | MmioSym::Bar0Arg
        | MmioSym::TablePtr(_) | MmioSym::TablePte(_) | MmioSym::TablePtePresent(_)
        | MmioSym::PoolCursorUnchecked => MmioSym::Bits { must_set: mask & upper_keep_mask },
    }
}

fn apply_mmio_alu_imm(cur: MmioSym, op: AluOp, imm: i64, width: u8, high8: bool) -> MmioSym {
    let imm_u64 = imm as u64;
    let width_bits = match width {
        1 => if high8 { (imm_u64 & 0xFF) << 8 } else { imm_u64 & 0xFF },
        2 => imm_u64 & 0xFFFF,
        4 => imm_u64 & 0xFFFF_FFFF,
        _ => imm_u64,
    };
    let upper_keep_mask: u64 = if width == 4 { 0xFFFF_FFFF } else { u64::MAX };
    if matches!(cur, MmioSym::PoolCursorUnchecked) { return MmioSym::Unknown; }
    let bit_in_range = (width == 8 && (0..64).contains(&imm))
        || (width == 4 && (0..32).contains(&imm))
        || (width == 2 && (0..16).contains(&imm));

    match op {
        AluOp::Or => apply_mmio_set_bits(
            cur, width_bits, width == 1 && !high8,
            width != 4 && (width_bits & !0xFFF) == 0 && (width_bits & PTE_PS_BIT) == 0,
            width != 4 && (width_bits & !0x8000_0000_0000_0FFF) == 0,
            upper_keep_mask,
        ),
        AluOp::Bts => {
            let bit_mask = if bit_in_range { 1u64 << (imm as u32) } else { 0 };
            apply_mmio_set_bits(
                cur, bit_mask, false,
                width != 4 && bit_in_range && (0..12).contains(&imm) && imm != 7,
                width != 4 && bit_in_range && ((0..12).contains(&imm) || imm == 63),
                upper_keep_mask,
            )
        }
        AluOp::Btr => {
            if matches!(cur, MmioSym::PoolCursorBounded { flags: _, installed_for_level: _ } | MmioSym::Bar0Frame2M { flags: _ }) {
                return MmioSym::Unknown;
            }
            let clear_mask = if bit_in_range { !(1u64 << (imm as u32)) } else { 0 };
            match cur {
                MmioSym::Const(c) => MmioSym::Const((c & clear_mask) & upper_keep_mask),
                MmioSym::Bits { must_set } => MmioSym::Bits { must_set: (must_set & clear_mask) & upper_keep_mask },
                _ => MmioSym::Unknown,
            }
        }
        AluOp::And => {
            if matches!(cur, MmioSym::Bar0Arg) && width == 8 && (imm_u64 & 0x1F_FFFF) == 0 && (imm_u64 & 0x000F_FFFF_FFE0_0000) == 0x000F_FFFF_FFE0_0000 {
                return MmioSym::Bar0Frame2M { flags: 0 };
            }
            let is_idx_mask = (width == 4 && (imm_u64 & 0xFFFF_FFFF) <= 0x1FF) || (width == 8 && imm_u64 <= 0x1FF);
            if matches!(cur, MmioSym::Bar0Frame2M { flags: _ }) {
                return if is_idx_mask { MmioSym::TableIndex } else { MmioSym::Unknown };
            }
            let is_low12_clear = (width == 2 && (imm_u64 & 0xFFFF) == 0xF000)
                || (width == 8 && (imm_u64 & PTE_ADDR_MASK) == PTE_ADDR_MASK && (imm_u64 & 0xFFF) == 0);
            if is_low12_clear {
                match cur {
                    MmioSym::TablePtePresent(lvl) => return lvl.child().map_or(MmioSym::Unknown, MmioSym::TablePtr),
                    MmioSym::PoolCursorBounded { flags: _, installed_for_level } => return installed_for_level.map_or(MmioSym::Unknown, MmioSym::TablePtr),
                    _ => {}
                }
            }
            if matches!(cur, MmioSym::PoolCursorBounded { flags: _, installed_for_level: _ }) { return MmioSym::Unknown; }
            if is_idx_mask {
                return match cur { MmioSym::Const(c) => MmioSym::Const(c & width_bits), _ => MmioSym::TableIndex };
            }
            let keep = match width {
                1 => (if high8 { !0xFF00u64 } else { !0xFFu64 }) | width_bits,
                2 => (!0xFFFFu64) | width_bits,
                _ => width_bits,
            };
            match cur {
                MmioSym::Const(c) => MmioSym::Const(c & keep),
                MmioSym::Bits { must_set } => MmioSym::Bits { must_set: must_set & keep },
                _ => MmioSym::Bits { must_set: 0 },
            }
        }
        AluOp::Sub => match cur {
            MmioSym::LowByteConst(b) if width == 1 && !high8 => MmioSym::LowByteConst(b.wrapping_sub((imm_u64 & 0xFF) as u8)),
            MmioSym::Const(c) if width == 8 => MmioSym::Const(c.wrapping_sub(imm_u64)),
            MmioSym::Const(c) if width == 4 => MmioSym::Const(c.wrapping_sub(width_bits) & 0xFFFF_FFFF),
            _ => MmioSym::Unknown,
        },
        AluOp::Add => match cur {
            MmioSym::LowByteConst(b) if width == 1 && !high8 => MmioSym::LowByteConst(b.wrapping_add((imm_u64 & 0xFF) as u8)),
            MmioSym::Const(c) if width == 8 => MmioSym::Const(c.wrapping_add(imm_u64)),
            MmioSym::Const(c) if width == 4 => MmioSym::Const(c.wrapping_add(width_bits) & 0xFFFF_FFFF),
            _ => MmioSym::Unknown,
        },
        AluOp::Adc | AluOp::Sbb | AluOp::Xor | AluOp::Shl | AluOp::Shr | AluOp::Sar
        | AluOp::Rol | AluOp::Ror | AluOp::Imul | AluOp::Btc | AluOp::Bt | AluOp::Other => MmioSym::Unknown,
    }
}

fn audit_boot_mmio_mapper(inp: &BootMmioAuditInput<'_>) -> Result<bool, BridgeAuditError> {
    const REQUIRED_LEAF_PTE_BITS: u64 = PTE_PRESENT_BIT | PTE_WRITABLE_BIT | PTE_PS_BIT | PTE_NX_BIT;
    const REQUIRED_INTERMEDIATE_PTE_BITS: u64 = PTE_PRESENT_BIT | PTE_WRITABLE_BIT;

    let mmio_helpers: Vec<u64> = inp.helper_bodies.iter()
        .filter(|(_, body)| body.iter().any(|pc| matches!(inp.insns[pc].op, DetailedOp::MovToCr { cr: 3, src: _ } | DetailedOp::Invlpg { mem: _ })))
        .map(|(&h, _)| h)
        .collect();
    ensure_new!(!mmio_helpers.is_empty(), E_BRIDGE_BOOT_INVARIANT_VIOLATION, "missing audited one-shot boot BAR0 MMIO mapper helper (no boot CR3/invlpg mapper found)");

    let pool_end = inp.spec.mmio_pt_pool_range.checked_end().ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "mmio_pt_pool_range end overflow"))?;
    let Some(cursor_off) = inp.mmio_pt_cursor_state_off else {
        bail_new!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, "boot prologue did not initialize unique MMIO PT pool bump cursor in bridge_state_range");
    };
    let cursor_addr = inp.spec.bridge_state_range.start.checked_add(cursor_off)
        .ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "MMIO PT cursor address overflow"))?;
    type MmioWorkKey = (u64, (Option<PtLevel>, Option<PtLevel>));

    for &h in &mmio_helpers {
        ensure_edge!(!inp.runtime_reachable_all.contains(&h), E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME, h, inp.spec.runtime_loop_entry_vaddr, "boot-only MMIO mapper helper 0x{h:x} is reachable from runtime_loop_entry_vaddr 0x{:x}", inp.spec.runtime_loop_entry_vaddr);
        ensure_at!(!inp.idt_called_helpers.contains(&h), E_BRIDGE_BOOT_INVARIANT_VIOLATION, h, "boot-only MMIO mapper helper 0x{h:x} is called by an IDT handler");
        ensure_at!(inp.boot_top_nodes.iter().any(|pc| inp.internal_call_targets.get(pc) == Some(&h)), E_BRIDGE_BOOT_INVARIANT_VIOLATION, h, "boot MMIO mapper helper 0x{h:x} is never invoked by boot setup");

        let body = &inp.helper_bodies[&h];
        let entry_st = BootMmioState::entry(inp.spec.bridge_state_range.start);
        let entry_key: MmioWorkKey = (h, entry_st.table_level_key());
        let mut states = BTreeMap::from([(entry_key, entry_st)]);
        let mut queue = VecDeque::from([entry_key]);
        let (mut verified_pml4_root, mut verified_pml4_alloc, mut verified_pdpt_alloc, mut verified_2m_nx_leaf_store, mut verified_cr3_reload) = (false, false, false, false, false);

        let push_mmio = |states: &mut BTreeMap<MmioWorkKey, BootMmioState>, queue: &mut VecDeque<MmioWorkKey>, succ: u64, next_st: BootMmioState| {
            if !body.contains(&succ) { return; }
            let key: MmioWorkKey = (succ, next_st.table_level_key());
            if let Some(existing) = states.get_mut(&key) {
                if existing.join_from(&next_st) { queue.push_back(key); }
            } else {
                states.insert(key, next_st);
                queue.push_back(key);
            }
        };

        let is_cursor_mem = |mem: MemAddr, st: &BootMmioState| -> bool {
            if mem.rip_relative || mem.index.is_some() { return false; }
            match mem.base {
                Some(b) => matches!(st.regs[usize::from(b)], MmioSym::Const(base_v) if base_v.wrapping_add(mem.disp as u64) == cursor_addr),
                None => (mem.disp as u64) == cursor_addr,
            }
        };

        let classify_table_mem = |mem: MemAddr, st: &BootMmioState| -> Option<PtLevel> {
            if mem.rip_relative || mem.disp != 0 || mem.scale != 8 { return None; }
            let MmioSym::TablePtr(lvl) = st.regs[usize::from(mem.base?)] else { return None; };
            let idx_ok = matches!(st.regs[usize::from(mem.index?)], MmioSym::TableIndex | MmioSym::Const(0..512));
            idx_ok.then_some(lvl)
        };

        let mut mmio_steps = 0usize;
        while let Some(key) = queue.pop_front() {
            mmio_steps += 1;
            ensure_edge!(mmio_steps <= 20_000, E_BRIDGE_BOOT_INVARIANT_VIOLATION, key.0, h, "boot MMIO mapper 0x{h:x} dataflow exceeded iteration limit");
            let pc = key.0;
            let mut st = states[&key].clone();
            let insn = inp.insns[&pc];
            let next = insn.next_vaddr();

            match insn.op {
                DetailedOp::MovFromCr { cr: 3, dst } => st.regs[usize::from(dst)] = MmioSym::Cr3Reload,
                DetailedOp::MovToCr { cr: 3, src } => {
                    ensure_edge!(st.regs[usize::from(src)] == MmioSym::Cr3Reload, E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} writes CR3 at 0x{pc:x} from non-CR3-reloaded register");
                    verified_cr3_reload = true;
                }
                DetailedOp::MovToCr { cr, src: _ } => bail_edge!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} writes unexpected CR{cr} at 0x{pc:x}"),
                DetailedOp::Lgdt { mem: _ } | DetailedOp::Lidt { mem: _ } | DetailedOp::Wrmsr => {
                    bail_edge!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} executes forbidden privileged op {:?} at 0x{pc:x}", insn.op);
                }
                DetailedOp::Invlpg { mem: _ } => verified_cr3_reload = true,
                DetailedOp::MovRegImm { dst, imm, width, high8 } => {
                    let val = if width == 4 { imm & 0xFFFF_FFFF } else { imm };
                    st.regs[usize::from(dst)] = if width == 1 && !high8 {
                        MmioSym::LowByteConst((imm & 0xFF) as u8)
                    } else if width >= 4 {
                        if val == inp.spec.pml4_vaddr { verified_pml4_root = true; MmioSym::TablePtr(PtLevel::Pml4) } else { MmioSym::Const(val) }
                    } else {
                        MmioSym::Unknown
                    };
                }
                DetailedOp::MovRegReg { dst, src, width } => {
                    st.regs[usize::from(dst)] = match (width, st.regs[usize::from(src)]) {
                        (8, v) => v,
                        (4, MmioSym::Const(c)) => MmioSym::Const(c & 0xFFFF_FFFF),
                        (4, MmioSym::TableIndex) => MmioSym::TableIndex,
                        _ => MmioSym::Unknown,
                    };
                }
                DetailedOp::MovExtendRegReg { dst, src: _, dst_width: _, src_width: _, extend: _, src_high8: _ } => st.regs[usize::from(dst)] = MmioSym::Unknown,
                DetailedOp::LoadMem { dst, mem, width, sign_extend } => {
                    st.regs[usize::from(dst)] = if width >= 4 && !sign_extend && is_cursor_mem(mem, &st) {
                        MmioSym::PoolCursorUnchecked
                    } else if width == 8 && !sign_extend {
                        classify_table_mem(mem, &st).map_or(MmioSym::Unknown, MmioSym::TablePte)
                    } else {
                        MmioSym::Unknown
                    };
                }
                DetailedOp::CmpTestRegImm { is_test: false, a, imm, width, high8 } => {
                    let va = st.regs[usize::from(a)];
                    st.flags = if !high8 && width >= 4 && (imm as u64) == pool_end && matches!(va, MmioSym::PoolCursorUnchecked) {
                        MmioFlags::CmpPoolEnd { reg: a }
                    } else if !high8 && width == 1 {
                        let rhs = (imm as u64 & 0xFF) as u8;
                        match va {
                            MmioSym::LowByteConst(lhs) => MmioFlags::CmpConst { eq: lhs == rhs, lt_u: lhs < rhs },
                            MmioSym::Const(c) => { let lhs = (c & 0xFF) as u8; MmioFlags::CmpConst { eq: lhs == rhs, lt_u: lhs < rhs } }
                            _ => MmioFlags::None,
                        }
                    } else if !high8 && (width == 4 || width == 8) {
                        match va {
                            MmioSym::Const(c) => {
                                let (lhs, rhs) = if width == 4 { (c & 0xFFFF_FFFF, (imm as u64) & 0xFFFF_FFFF) } else { (c, imm as u64) };
                                MmioFlags::CmpConst { eq: lhs == rhs, lt_u: lhs < rhs }
                            }
                            _ => MmioFlags::None,
                        }
                    } else {
                        MmioFlags::None
                    };
                }
                DetailedOp::CmpTestRegImm { is_test: true, a, imm, width, high8 } => {
                    let mask = match width { 1 => (imm as u64) & 0xFF, 2 => (imm as u64) & 0xFFFF, 4 => (imm as u64) & 0xFFFF_FFFF, _ => imm as u64 };
                    st.flags = if !high8 && mask == PTE_PRESENT_BIT {
                        if let MmioSym::TablePte(lvl) = st.regs[usize::from(a)] { MmioFlags::TestTablePtePresent { reg: a, lvl } } else { MmioFlags::None }
                    } else {
                        MmioFlags::None
                    };
                }
                DetailedOp::CmpTestRegReg { is_test: false, a, b, width } => {
                    st.flags = if width >= 4 && st.regs[usize::from(b)] == MmioSym::Const(pool_end) && matches!(st.regs[usize::from(a)], MmioSym::PoolCursorUnchecked) {
                        MmioFlags::CmpPoolEnd { reg: a }
                    } else {
                        MmioFlags::None
                    };
                }
                DetailedOp::CmpTestRegReg { is_test: true, a: _, b: _, width: _ } | DetailedOp::CmpTestMem { mem: _ } => st.flags = MmioFlags::None,
                DetailedOp::Jcc { cond, target } => {
                    let (mut taken_st, mut fall_st) = (st.clone(), st);
                    let (mut push_taken, mut push_fall) = (true, true);
                    match taken_st.flags {
                        MmioFlags::CmpPoolEnd { reg } => match cond {
                            JccCond::Ae if matches!(fall_st.regs[usize::from(reg)], MmioSym::PoolCursorUnchecked) => {
                                fall_st.regs[usize::from(reg)] = MmioSym::PoolCursorBounded { flags: 0, installed_for_level: None };
                                fall_st.cursor_bump_available = true;
                            }
                            JccCond::B if matches!(taken_st.regs[usize::from(reg)], MmioSym::PoolCursorUnchecked) => {
                                taken_st.regs[usize::from(reg)] = MmioSym::PoolCursorBounded { flags: 0, installed_for_level: None };
                                taken_st.cursor_bump_available = true;
                            }
                            _ => {}
                        },
                        MmioFlags::TestTablePtePresent { reg, lvl } => match cond {
                            JccCond::Ne if taken_st.regs[usize::from(reg)] == MmioSym::TablePte(lvl) => taken_st.regs[usize::from(reg)] = MmioSym::TablePtePresent(lvl),
                            JccCond::E if fall_st.regs[usize::from(reg)] == MmioSym::TablePte(lvl) => fall_st.regs[usize::from(reg)] = MmioSym::TablePtePresent(lvl),
                            _ => {}
                        },
                        MmioFlags::CmpConst { eq, lt_u } => {
                            let definite = match cond {
                                JccCond::E => Some(eq), JccCond::Ne => Some(!eq), JccCond::B => Some(lt_u),
                                JccCond::Ae => Some(!lt_u), JccCond::Be => Some(lt_u || eq), JccCond::A => Some(!lt_u && !eq), _ => None,
                            };
                            if let Some(is_taken) = definite { push_taken = is_taken; push_fall = !is_taken; }
                        }
                        MmioFlags::None => {}
                    }
                    if push_taken { push_mmio(&mut states, &mut queue, target, taken_st); }
                    if push_fall { push_mmio(&mut states, &mut queue, next, fall_st); }
                    continue;
                }
                DetailedOp::JmpRel { target } => { push_mmio(&mut states, &mut queue, target, st); continue; }
                DetailedOp::LoopRel8 { target } => {
                    st.regs[usize::from(REG_RCX)] = MmioSym::Unknown;
                    push_mmio(&mut states, &mut queue, target, st.clone());
                    push_mmio(&mut states, &mut queue, next, st);
                    continue;
                }
                DetailedOp::AluRegImm { op, dst, imm, width, high8 } => {
                    st.regs[usize::from(dst)] = apply_mmio_alu_imm(st.regs[usize::from(dst)], op, imm, width, high8);
                    st.flags = MmioFlags::None;
                }
                DetailedOp::AluRegReg { op, dst, src, width } => {
                    st.regs[usize::from(dst)] = match (op, st.regs[usize::from(dst)], st.regs[usize::from(src)]) {
                        (AluOp::Xor, _, _) if dst == src && width >= 4 => MmioSym::Const(0),
                        (AluOp::Or, a, MmioSym::Const(c)) if width != 1 => apply_mmio_alu_imm(a, AluOp::Or, c as i64, width, false),
                        (AluOp::Or, MmioSym::Const(c), b) if width == 8 => apply_mmio_alu_imm(b, AluOp::Or, c as i64, width, false),
                        _ => MmioSym::Unknown,
                    };
                    st.flags = MmioFlags::None;
                }
                DetailedOp::AluMemImm { op, mem, imm, width } => {
                    ensure_edge!(is_cursor_mem(mem, &st), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} performs unclassified memory ALU at 0x{pc:x}");
                    let has_bounded_cursor = st.regs.iter().any(|r| matches!(r, MmioSym::PoolCursorBounded { flags: _, installed_for_level: None }));
                    ensure_edge!(
                        op == AluOp::Add && imm == PAGE_SIZE as i64 && width >= 4 && has_bounded_cursor && st.cursor_bump_available,
                        E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h,
                        "boot MMIO mapper 0x{h:x} mutates pool cursor at 0x{pc:x} without fresh `< pool_end` bounds check (op={op:?} imm={imm} bounded={has_bounded_cursor} bump_avail={})",
                        st.cursor_bump_available
                    );
                    st.cursor_bump_available = false;
                    st.flags = MmioFlags::None;
                }
                DetailedOp::StoreMemReg { mem, src, width } => {
                    if let Some(lvl) = classify_table_mem(mem, &st) {
                        ensure_edge!(width == 8, E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} writes non-64-bit PTE (width={width}) at 0x{pc:x}");
                        let src_val = st.regs[usize::from(src)];
                        match lvl {
                            PtLevel::Pml4 | PtLevel::Pdpt => match src_val {
                                MmioSym::PoolCursorBounded { flags, installed_for_level: None }
                                    if (flags & REQUIRED_INTERMEDIATE_PTE_BITS) == REQUIRED_INTERMEDIATE_PTE_BITS
                                        && (flags & PTE_PS_BIT) == 0 && !st.cursor_bump_available =>
                                {
                                    let child_lvl = lvl.child().expect("Pml4/Pdpt always has child level");
                                    if lvl == PtLevel::Pml4 { verified_pml4_alloc = true; } else { verified_pdpt_alloc = true; }
                                    for r in &mut st.regs {
                                        if let MmioSym::PoolCursorBounded { flags: rf, installed_for_level: None } = *r {
                                            *r = MmioSym::PoolCursorBounded { flags: rf, installed_for_level: Some(child_lvl) };
                                        }
                                    }
                                }
                                other => bail_edge!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} stores invalid intermediate PTE {other:?} into {lvl:?} at 0x{pc:x} (must be fresh bumped `< pool_end` PoolCursorBounded with P|RW and !PS)"),
                            },
                            PtLevel::Pd => match src_val {
                                MmioSym::Bar0Frame2M { flags } if (flags & REQUIRED_LEAF_PTE_BITS) == REQUIRED_LEAF_PTE_BITS => verified_2m_nx_leaf_store = true,
                                other => bail_edge!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} stores invalid/unbound leaf PTE {other:?} into Pd at 0x{pc:x} (must be Bar0Frame2M derived from rdi & ~0x1fffff with P|RW|PS|NX)"),
                            },
                        }
                    } else {
                        ensure_edge!(mem.base == Some(REG_RSP) && !mem.rip_relative && mem.index.is_none(), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} stores to non-table or improperly-addressed memory {mem:?} at 0x{pc:x}");
                    }
                }
                DetailedOp::StoreMemImm { mem, imm: _, width: _ } => {
                    ensure_edge!(mem.base == Some(REG_RSP) && !mem.rip_relative && mem.index.is_none(), E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} performs immediate store to non-stack memory at 0x{pc:x}");
                }
                DetailedOp::AluMemReg { op: _, mem: _, src: _, width: _ } | DetailedOp::IncDecMem { mem: _, width: _ }
                | DetailedOp::UnaryMem { mem: _, width: _ } | DetailedOp::SetccMem { mem: _ }
                | DetailedOp::XchgMemReg { mem: _, reg: _, width: _ } | DetailedOp::RepMovs { width: _, rep: _ }
                | DetailedOp::RepStos { width: _, rep: _ } => {
                    bail_edge!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "boot MMIO mapper 0x{h:x} performs unsupported memory write {:?} at 0x{pc:x}", insn.op);
                }
                DetailedOp::Lea { dst, mem: _, width: _ } | DetailedOp::PopReg { dst }
                | DetailedOp::AluRegMem { op: _, dst, mem: _, width: _ } | DetailedOp::IncDecReg { dst, delta: _, width: _ }
                | DetailedOp::UnaryReg { dst } | DetailedOp::CmovReg { dst }
                | DetailedOp::SetccReg { dst } | DetailedOp::MovFromCr { cr: _, dst } => {
                    st.regs[usize::from(dst)] = MmioSym::Unknown;
                    st.flags = MmioFlags::None;
                }
                DetailedOp::XchgRegReg { a, b, width, a_high8, b_high8 } => {
                    if width == 8 && !a_high8 && !b_high8 { st.regs.swap(usize::from(a), usize::from(b)); }
                    else { st.regs[usize::from(a)] = MmioSym::Unknown; st.regs[usize::from(b)] = MmioSym::Unknown; }
                }
                DetailedOp::CallRel32 { disp32: _, target: _ } => {
                    for r in CALLER_SAVED_REGS { st.regs[usize::from(r)] = MmioSym::Unknown; }
                    st.flags = MmioFlags::None;
                }
                DetailedOp::MulDiv | DetailedOp::Rdmsr | DetailedOp::Rdtsc => {
                    st.regs[usize::from(REG_RAX)] = MmioSym::Unknown;
                    st.regs[usize::from(REG_RDX)] = MmioSym::Unknown;
                    st.flags = MmioFlags::None;
                }
                DetailedOp::PortIn { port_imm: _, width: _ } => st.regs[usize::from(REG_RAX)] = MmioSym::Unknown,
                DetailedOp::Lods { width: _, rep: _ } => {
                    for r in [REG_RAX, REG_RSI, REG_RCX] { st.regs[usize::from(r)] = MmioSym::Unknown; }
                }
                DetailedOp::Ret | DetailedOp::Hlt | DetailedOp::Iretq => continue,
                DetailedOp::Std => bail_edge!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, pc, h, "forbidden STD (DF=1) in boot MMIO mapper 0x{h:x} at 0x{pc:x}"),
                DetailedOp::Nop | DetailedOp::Cli | DetailedOp::Sti | DetailedOp::Cld | DetailedOp::Fence
                | DetailedOp::PushReg { src: _ } | DetailedOp::PushImm { imm: _ } | DetailedOp::PushMem { mem: _ }
                | DetailedOp::PortOut { port_imm: _, width: _ } | DetailedOp::MovSreg { src: _ }
                | DetailedOp::FarJmp32To64 { target: _, selector: _ } => {}
            }
            push_mmio(&mut states, &mut queue, next, st);
        }

        ensure_edge!(verified_pml4_root, E_BRIDGE_BOOT_INVARIANT_VIOLATION, h, inp.spec.pml4_vaddr, "boot MMIO mapper 0x{h:x} does not root page-table walk at spec.pml4_vaddr 0x{:x}", inp.spec.pml4_vaddr);
        ensure_edge!(verified_pml4_alloc && verified_pdpt_alloc, E_BRIDGE_BOOT_INVARIANT_VIOLATION, h, pool_end, "boot MMIO mapper 0x{h:x} does not prove `< pool_end` bounds-checked intermediate PT allocations across PML4 ({verified_pml4_alloc}) and PDPT ({verified_pdpt_alloc})");
        ensure_at!(verified_2m_nx_leaf_store, E_BRIDGE_BOOT_INVARIANT_VIOLATION, h, "boot MMIO mapper 0x{h:x} does not store a verified 2 MiB RW+NX leaf PTE (P|RW|PS|NX) into Pd");
        ensure_at!(verified_cr3_reload, E_BRIDGE_BOOT_INVARIANT_VIOLATION, h, "boot MMIO mapper 0x{h:x} never performs safe CR3/invlpg TLB flush");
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

const IO_WORD_SUB_OP: usize = 0;
const IO_WORD_OPCODE: usize = 1;
const IO_WORD_NLB: usize = 2;
const IO_WORD_PRP1: usize = 3;
const IO_WORD_OFFSETS: [u64; 4] = [
    IO_BUF_SUB_OP_OFFSET, IO_BUF_OPCODE_OFFSET, IO_BUF_NLB_OFFSET, IO_BUF_PRP1_OFFSET,
];

#[derive(Clone, Debug, PartialEq, Eq)]
struct RuntimeState {
    regs: [SymVal; 16],
    stack_slots: BTreeMap<i64, SymVal>,
    flags: FlagsKind,
    dx_port: Option<u16>,
    io_buf_words: [SymVal; 4],
    io_buf_fresh_from: Option<TxTag>,
    cqe_ingress: CqeIngressState,
    active_tx: ActiveTx,
}

impl RuntimeState {
    fn entry(runtime_entry_rbp: Option<u64>) -> Self {
        let mut regs = [SymVal::Unknown; 16];
        regs[usize::from(REG_RSP)] = SymVal::StackPtr(0);
        if let Some(rbp) = runtime_entry_rbp { regs[usize::from(REG_RBP)] = SymVal::Const(rbp); }
        Self {
            regs, stack_slots: BTreeMap::new(), flags: FlagsKind::None, dx_port: None,
            io_buf_words: [SymVal::Unknown; 4], io_buf_fresh_from: None,
            cqe_ingress: CqeIngressState::None, active_tx: ActiveTx::None,
        }
    }

    fn sync_dx_port_from_reg(&mut self) {
        self.dx_port = match self.regs[usize::from(REG_RDX)] {
            SymVal::Const(c) => Some((c & 0xFFFF) as u16),
            _ => None,
        };
    }

    fn set_alu_dst(&mut self, dst: u8, val: SymVal, width: u8) {
        self.regs[usize::from(dst)] = val;
        if dst == REG_RDX {
            if width >= 4 { self.sync_dx_port_from_reg(); } else { self.dx_port = None; }
        }
        self.flags = FlagsKind::None;
    }

    fn update_io_buf_span(&mut self, rel: u64, len: u64, exact_8b: Option<SymVal>, zero_fill: bool) {
        for (idx, &word_off) in IO_WORD_OFFSETS.iter().enumerate() {
            if let Some(val) = exact_8b {
                if rel == word_off && len == 8 { self.io_buf_words[idx] = val; continue; }
            }
            if spans_overlap(rel, len, word_off, 8) {
                self.io_buf_words[idx] = if zero_fill && span_covers_word(rel, len, word_off) {
                    SymVal::Const(0)
                } else {
                    SymVal::Unknown
                };
            }
        }
        if spans_overlap(rel, len, IO_BUF_POLL_NEW_HEAD_OFFSET, 16) {
            self.io_buf_fresh_from = None;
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
        let prev_len = self.stack_slots.len();
        self.stack_slots.retain(|k, v| other.stack_slots.get(k) == Some(v));
        if self.stack_slots.len() != prev_len { changed = true; }
        if self.flags != FlagsKind::None && self.flags != other.flags { self.flags = FlagsKind::None; changed = true; }
        if self.dx_port.is_some() && self.dx_port != other.dx_port { self.dx_port = None; changed = true; }
        for i in 0..4 {
            if self.io_buf_words[i] != SymVal::Unknown && self.io_buf_words[i] != other.io_buf_words[i] {
                self.io_buf_words[i] = SymVal::Unknown;
                changed = true;
            }
        }
        if self.io_buf_fresh_from.is_some() && self.io_buf_fresh_from != other.io_buf_fresh_from {
            self.io_buf_fresh_from = None;
            changed = true;
        }
        changed
    }
}

fn scrub_tx_tokens(st: &mut RuntimeState) {
    for r in 0..16 { if st.regs[r].is_tx_or_cqe_token() { st.regs[r] = SymVal::Unknown; } }
    st.stack_slots.retain(|_, v| !v.is_tx_or_cqe_token());
    st.flags = FlagsKind::None;
    st.io_buf_fresh_from = None;
    st.cqe_ingress = CqeIngressState::None;
    st.active_tx = ActiveTx::None;
}

fn verify_active_tx_discharged(
    active_tx: ActiveTx, cqe_ingress: CqeIngressState, pc: u64, allow_ready_cqe_for_poll: bool,
) -> Result<(), BridgeAuditError> {
    match cqe_ingress {
        CqeIngressState::None => {}
        CqeIngressState::Ready { obs_id: _ } if allow_ready_cqe_for_poll => {}
        other => bail_at!(E_BRIDGE_POLL_TX_VIOLATION, pc, "unconsumed or partial CQE ingress state {other:?} at boundary 0x{pc:x} (must be consumed immediately by POLL call os_step)"),
    }
    match active_tx {
        ActiveTx::None => Ok(()),
        ActiveTx::Submit { tx_site, tx_id: _, domain, sqe_copied, doorbell_count } => {
            ensure_edge!((domain & SUB_ZERO) == 0 || (sqe_copied && doorbell_count == 1), E_BRIDGE_SUBMIT_TX_VIOLATION, pc, tx_site, "SUBMIT path from 0x{tx_site:x} reaches boundary 0x{pc:x} with rax==0 feasible (domain=0x{domain:02x}) without exact 64B SQE copy + single SQ1 doorbell (sqe_copied={sqe_copied}, doorbell_count={doorbell_count})");
            ensure_edge!((domain & !SUB_ZERO) == 0 || doorbell_count == 0, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, tx_site, "SUBMIT path from 0x{tx_site:x} reaches boundary 0x{pc:x} with non-zero status feasible (domain=0x{domain:02x}) and doorbell_count={doorbell_count}");
            Ok(())
        }
        ActiveTx::Poll { tx_site, tx_id: _, domain, doorbell_count } => {
            ensure_edge!((domain & POLL_ACK_EXACT) == 0 || doorbell_count == 1, E_BRIDGE_POLL_TX_VIOLATION, pc, tx_site, "POLL path from 0x{tx_site:x} reaches boundary 0x{pc:x} with ack-required status feasible (domain=0x{domain:02x}) and doorbell_count={doorbell_count} (expected exact 1)");
            ensure_edge!((domain & !POLL_ACK_EXACT) == 0 || doorbell_count == 0, E_BRIDGE_POLL_TX_VIOLATION, pc, tx_site, "POLL path from 0x{tx_site:x} reaches boundary 0x{pc:x} with non-ack status feasible (domain=0x{domain:02x}) and doorbell_count={doorbell_count} (expected 0)");
            Ok(())
        }
    }
}

fn apply_cqe_ingress_copy(st: &mut RuntimeState, obs_id: u64, half_bits: u8, pc: u64) -> Result<(), BridgeAuditError> {
    match (st.cqe_ingress, half_bits) {
        (CqeIngressState::None, 0b11) => { st.cqe_ingress = CqeIngressState::Ready { obs_id }; Ok(()) }
        (CqeIngressState::None, 0b01 | 0b10) => { st.cqe_ingress = CqeIngressState::Partial { obs_id, mask: half_bits }; Ok(()) }
        (CqeIngressState::Partial { obs_id: cur, mask }, hb) if cur == obs_id && (mask & hb) == 0 && (mask | hb) == 0b11 => {
            st.cqe_ingress = CqeIngressState::Ready { obs_id };
            Ok(())
        }
        (cur, hb) => bail_at!(E_BRIDGE_POLL_TX_VIOLATION, pc, "duplicate, mismatched, or stray CQE ingress copy at 0x{pc:x} (cur={cur:?}, obs_id=0x{obs_id:x}, half_bits=0b{hb:02b})"),
    }
}

fn verify_root_call_stack_preconditions(st: &RuntimeState, spec: &ComposedNvmeBridgeSpec, pc: u64, target: u64) -> Result<(), BridgeAuditError> {
    let SymVal::StackPtr(delta) = st.regs[usize::from(REG_RSP)] else {
        bail_edge!(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "call os_step at 0x{pc:x} has untracked rsp {:?}", st.regs[usize::from(REG_RSP)]);
    };
    ensure_edge!(delta <= 0, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "call os_step at 0x{pc:x} has rsp above stack_top (delta={delta})");
    let stack_top = spec.stack_range.checked_end().ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "stack_range end overflow"))?;
    let rsp_vaddr = stack_top.checked_sub(delta.unsigned_abs()).ok_or_else(|| BridgeAuditError::edge(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, format!("call os_step at 0x{pc:x} rsp underflow")))?;
    ensure_edge!(rsp_vaddr % 16 == 0, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "call os_step at 0x{pc:x} violates System V ABI 16-byte pre-call rsp alignment (rsp=0x{rsp_vaddr:x}, mod 16 = {})", rsp_vaddr % 16);
    let guard_end = spec.stack_guard_range.checked_end().ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "stack_guard_range end overflow"))?;
    let frame_lo = rsp_vaddr.checked_sub(ROOT_PEAK_STACK_BYTES).ok_or_else(|| BridgeAuditError::edge(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, format!("call os_step at 0x{pc:x} root peak stack underflows address 0")))?;
    ensure_edge!(frame_lo > guard_end && frame_lo >= spec.stack_range.start, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "call os_step at 0x{pc:x} insufficient stack headroom: [0x{frame_lo:x}..0x{rsp_vaddr:x}) reaches guard/bottom (guard_end=0x{guard_end:x}, peak={ROOT_PEAK_STACK_BYTES})");
    let frame_len = stack_top - frame_lo;
    for (name, p_start, p_len) in [
        ("os_world", spec.os_world_vaddr, OS_WORLD_LEN),
        ("io_buf", spec.io_buf_vaddr, spec.io_buf_len),
        ("stack_guard", spec.stack_guard_range.start, spec.stack_guard_range.len),
    ] {
        ensure_ranges_disjoint(frame_lo, frame_len, p_start, p_len)
            .map_err(|e| BridgeAuditError::edge(E_BRIDGE_OVERLAPPING_REGIONS, pc, p_start, format!("call os_step at 0x{pc:x} stack frame [0x{frame_lo:x}..0x{stack_top:x}) overlaps {name}: {e:?}")))?;
    }
    for dma in &spec.runtime_dma_ranges {
        ensure_ranges_disjoint(frame_lo, frame_len, dma.start, dma.len)
            .map_err(|e| BridgeAuditError::edge(E_BRIDGE_OVERLAPPING_REGIONS, pc, dma.start, format!("call os_step at 0x{pc:x} stack frame [0x{frame_lo:x}..0x{stack_top:x}) overlaps runtime_dma [0x{:x}..+0x{:x}): {e:?}", dma.start, dma.len)))?;
    }
    Ok(())
}

fn verify_submit_dma_prp1_containment(st: &RuntimeState, spec: &ComposedNvmeBridgeSpec, pc: u64, target: u64) -> Result<(), BridgeAuditError> {
    let SymVal::Const(opcode) = st.io_buf_words[IO_WORD_OPCODE] else {
        bail_edge!(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "SUBMIT call os_step at 0x{pc:x} has unknown/unproven io_buf[32] (opcode)={:?}", st.io_buf_words[IO_WORD_OPCODE]);
    };
    ensure_edge!(opcode <= 2, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "SUBMIT call os_step at 0x{pc:x} has invalid NVMe opcode={opcode} (expected 0, 1, or 2)");
    let SymVal::Const(nlb) = st.io_buf_words[IO_WORD_NLB] else {
        bail_edge!(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "SUBMIT call os_step at 0x{pc:x} has unknown/unproven io_buf[56] (nlb)={:?}", st.io_buf_words[IO_WORD_NLB]);
    };
    ensure_edge!((1..=8).contains(&nlb), E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "SUBMIT call os_step at 0x{pc:x} has out-of-range io_buf[56] nlb={nlb} (expected 1..=8)");
    let SymVal::Const(prp1) = st.io_buf_words[IO_WORD_PRP1] else {
        bail_edge!(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "SUBMIT call os_step at 0x{pc:x} has unknown/unproven io_buf[64] (prp1)={:?}", st.io_buf_words[IO_WORD_PRP1]);
    };
    ensure_edge!(prp1 % PAGE_SIZE == 0, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, prp1, "SUBMIT call os_step at 0x{pc:x} has unaligned io_buf[64] prp1=0x{prp1:x} (must be 4 KiB-aligned)");
    let dma_len = nlb.checked_mul(PAGE_SIZE).ok_or_else(|| BridgeAuditError::edge(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, prp1, format!("SUBMIT call os_step at 0x{pc:x} nlb * 4096 overflow")))?;
    ensure_edge!(spec.runtime_dma_ranges.iter().any(|r| range_contains_span(*r, prp1, dma_len)), E_BRIDGE_SUBMIT_TX_VIOLATION, pc, prp1, "SUBMIT call os_step at 0x{pc:x} DMA span [0x{prp1:x}..+0x{dma_len:x}) (nlb={nlb}) lies outside spec.runtime_dma_ranges");
    Ok(())
}

fn eval_jcc_on_test_submit(cond: JccCond, width: u8, domain: u8) -> (u8, u8) {
    let taken_mask = match (cond, width) {
        (JccCond::E, 8) => SUB_ZERO,
        (JccCond::Ne, 8) => SUB_POS_LO32_ZERO | SUB_POS_OTHER | SUB_NEG,
        (JccCond::S | JccCond::L, 8) => SUB_NEG,
        (JccCond::Ns | JccCond::Ge, 8) => SUB_ZERO | SUB_POS_LO32_ZERO | SUB_POS_OTHER,
        (JccCond::Le, 8) => SUB_ZERO | SUB_NEG,
        (JccCond::G, 8) => SUB_POS_LO32_ZERO | SUB_POS_OTHER,
        (JccCond::E, 4) => SUB_ZERO | SUB_POS_LO32_ZERO,
        (JccCond::Ne, 4) => SUB_POS_OTHER | SUB_NEG,
        _ => return (domain, domain),
    };
    (domain & taken_mask, domain & (!taken_mask & SUB_ALL))
}

fn eval_jcc_on_test_poll(cond: JccCond, width: u8, domain: u8) -> (u8, u8) {
    let taken_mask = match (cond, width) {
        (JccCond::E, 8) => POLL_ZERO,
        (JccCond::Ne, 8) => POLL_ALL & !POLL_ZERO,
        (JccCond::S | JccCond::L, 8) => POLL_NEG96 | POLL_NEG30 | POLL_OTHER_NEG,
        (JccCond::Ns | JccCond::Ge, 8) => POLL_ZERO | POLL_ONE | POLL_OTHER_POS,
        (JccCond::Le, 8) => POLL_ZERO | POLL_NEG96 | POLL_NEG30 | POLL_OTHER_NEG,
        (JccCond::G, 8) => POLL_ONE | POLL_OTHER_POS,
        (JccCond::E, 4) => POLL_ZERO | POLL_OTHER_POS,
        (JccCond::Ne, 4) => POLL_ALL & !POLL_ZERO,
        _ => return (domain, domain),
    };
    (domain & taken_mask, domain & (!taken_mask & POLL_ALL))
}

fn eval_jcc_on_cmp_poll(cond: JccCond, imm: i64, width: u8, domain: u8) -> (u8, u8) {
    if imm == 0 && (width == 8 || width == 4) { return eval_jcc_on_test_poll(cond, width, domain); }
    if width != 8 { return (domain, domain); }
    let taken_mask = match (cond, imm) {
        (JccCond::E, -96) => POLL_NEG96,
        (JccCond::Ne, -96) => POLL_ALL & !POLL_NEG96,
        (JccCond::E, 1) => POLL_ONE,
        (JccCond::Ne, 1) => POLL_ALL & !POLL_ONE,
        (JccCond::E, -30) => POLL_NEG30,
        (JccCond::Ne, -30) => POLL_ALL & !POLL_NEG30,
        _ => return (domain, domain),
    };
    (domain & taken_mask, domain & (!taken_mask & POLL_ALL))
}

fn refine_tx_on_jcc(flags: FlagsKind, tx: ActiveTx, cond: JccCond) -> Option<(Option<ActiveTx>, Option<ActiveTx>)> {
    match (flags, tx) {
        (FlagsKind::TestSubmit { tx_id: ftx, width }, ActiveTx::Submit { tx_site, tx_id, domain, sqe_copied, doorbell_count }) if ftx == tx_id => {
            let (td, fd) = eval_jcc_on_test_submit(cond, width, domain);
            Some((
                (td != 0).then_some(ActiveTx::Submit { tx_site, tx_id, domain: td, sqe_copied, doorbell_count }),
                (fd != 0).then_some(ActiveTx::Submit { tx_site, tx_id, domain: fd, sqe_copied, doorbell_count }),
            ))
        }
        (FlagsKind::CmpSubmit { tx_id: ftx, imm, width }, ActiveTx::Submit { tx_site, tx_id, domain, sqe_copied, doorbell_count }) if ftx == tx_id => {
            let (td, fd) = if imm == 0 && (width == 8 || width == 4) { eval_jcc_on_test_submit(cond, width, domain) } else { (domain, domain) };
            Some((
                (td != 0).then_some(ActiveTx::Submit { tx_site, tx_id, domain: td, sqe_copied, doorbell_count }),
                (fd != 0).then_some(ActiveTx::Submit { tx_site, tx_id, domain: fd, sqe_copied, doorbell_count }),
            ))
        }
        (FlagsKind::TestPoll { tx_id: ftx, width }, ActiveTx::Poll { tx_site, tx_id, domain, doorbell_count }) if ftx == tx_id => {
            let (td, fd) = eval_jcc_on_test_poll(cond, width, domain);
            Some((
                (td != 0).then_some(ActiveTx::Poll { tx_site, tx_id, domain: td, doorbell_count }),
                (fd != 0).then_some(ActiveTx::Poll { tx_site, tx_id, domain: fd, doorbell_count }),
            ))
        }
        (FlagsKind::CmpPoll { tx_id: ftx, imm, width }, ActiveTx::Poll { tx_site, tx_id, domain, doorbell_count }) if ftx == tx_id => {
            let (td, fd) = eval_jcc_on_cmp_poll(cond, imm, width, domain);
            Some((
                (td != 0).then_some(ActiveTx::Poll { tx_site, tx_id, domain: td, doorbell_count }),
                (fd != 0).then_some(ActiveTx::Poll { tx_site, tx_id, domain: fd, doorbell_count }),
            ))
        }
        _ => None,
    }
}

fn combine_sym_add(a: SymVal, b: SymVal, spec: &ComposedNvmeBridgeSpec) -> SymVal {
    let (nvme_sqe_base, nvme_cqe_base) = (spec.os_world_vaddr + NVME_SQE_RING_OFFSET, spec.os_world_vaddr + NVME_CQE_RING_OFFSET);
    match (a, b) {
        (SymVal::Const(0), other) | (other, SymVal::Const(0)) => other,
        (SymVal::Const(x), SymVal::Const(y)) => SymVal::Const(x.wrapping_add(y)),
        (SymVal::StackPtr(d), SymVal::Const(c)) | (SymVal::Const(c), SymVal::StackPtr(d)) => SymVal::StackPtr(d.wrapping_add(c as i64)),
        (SymVal::SubmitNewTail(tx), SymVal::Const(c)) | (SymVal::Const(c), SymVal::SubmitNewTail(tx)) if (c as i64) == -1 => SymVal::SubmitOldTailRaw(tx),
        (SymVal::SubmitSlotScaled { tx_id, factor: 64 }, SymVal::Const(c)) | (SymVal::Const(c), SymVal::SubmitSlotScaled { tx_id, factor: 64 }) => {
            if c == nvme_sqe_base { SymVal::SubmitSqeSrcPtr(tx_id) } else if c == spec.nvme_iosq_vaddr { SymVal::SubmitSqeDstPtr(tx_id) } else { SymVal::Unknown }
        }
        (SymVal::PollSlotScaled { obs_id, factor: 16 }, SymVal::Const(c)) | (SymVal::Const(c), SymVal::PollSlotScaled { obs_id, factor: 16 }) => {
            if c == spec.nvme_iocq_vaddr { SymVal::PollCqeSrcPtr { obs_id, byte_off: 0 } }
            else if c == nvme_cqe_base { SymVal::PollCqeDstPtr { obs_id, byte_off: 0 } }
            else { SymVal::Unknown }
        }
        (SymVal::PollCqeSrcPtr { obs_id, byte_off }, SymVal::Const(c)) | (SymVal::Const(c), SymVal::PollCqeSrcPtr { obs_id, byte_off }) => {
            byte_off.checked_add(c).map_or(SymVal::Unknown, |off| SymVal::PollCqeSrcPtr { obs_id, byte_off: off })
        }
        (SymVal::PollCqeDstPtr { obs_id, byte_off }, SymVal::Const(c)) | (SymVal::Const(c), SymVal::PollCqeDstPtr { obs_id, byte_off }) => {
            byte_off.checked_add(c).map_or(SymVal::Unknown, |off| SymVal::PollCqeDstPtr { obs_id, byte_off: off })
        }
        (SymVal::NvmeBar0Ptr { stride_mult, byte_off }, SymVal::Const(c)) | (SymVal::Const(c), SymVal::NvmeBar0Ptr { stride_mult, byte_off }) => {
            SymVal::NvmeBar0Ptr { stride_mult, byte_off: byte_off.wrapping_add(c as i64) }
        }
        (SymVal::NvmeBar0Ptr { stride_mult, byte_off }, SymVal::NvmeDbStrideScaled(k)) | (SymVal::NvmeDbStrideScaled(k), SymVal::NvmeBar0Ptr { stride_mult, byte_off }) => {
            SymVal::NvmeBar0Ptr { stride_mult: stride_mult.wrapping_add(k), byte_off }
        }
        (SymVal::NvmeDbStrideScaled(k1), SymVal::NvmeDbStrideScaled(k2)) => SymVal::NvmeDbStrideScaled(k1.wrapping_add(k2)),
        _ => SymVal::Unknown,
    }
}

fn scale_sym_val(val: SymVal, scale: u8) -> SymVal {
    if scale == 1 { return val; }
    let s = u64::from(scale);
    match val {
        SymVal::Const(c) => SymVal::Const(c.wrapping_mul(s)),
        SymVal::SubmitSlotScaled { tx_id, factor } => SymVal::SubmitSlotScaled { tx_id, factor: factor.saturating_mul(s) },
        SymVal::PollSlotScaled { obs_id, factor } => SymVal::PollSlotScaled { obs_id, factor: factor.saturating_mul(s) },
        SymVal::NvmeDbStrideScaled(k) => SymVal::NvmeDbStrideScaled(k.wrapping_mul(i64::from(scale))),
        _ => SymVal::Unknown,
    }
}

fn eval_mem_addr_sym(mem: MemAddr, next_vaddr: u64, regs: &[SymVal; 16], spec: &ComposedNvmeBridgeSpec) -> SymVal {
    let mut const_sum = mem.disp as u64;
    if mem.rip_relative { const_sum = const_sum.wrapping_add(next_vaddr); }
    let (mut sym_terms, mut term_count) = ([None, None], 0usize);
    if let Some(b) = mem.base {
        match regs[usize::from(b)] { SymVal::Const(c) => const_sum = const_sum.wrapping_add(c), other => { sym_terms[term_count] = Some(other); term_count += 1; } }
    }
    if let Some(ix) = mem.index {
        match scale_sym_val(regs[usize::from(ix)], mem.scale) { SymVal::Const(c) => const_sum = const_sum.wrapping_add(c), other => { sym_terms[term_count] = Some(other); term_count += 1; } }
    }
    match (term_count, sym_terms[0], sym_terms[1]) {
        (0, _, _) => SymVal::Const(const_sum),
        (1, Some(t0), _) => combine_sym_add(t0, SymVal::Const(const_sum), spec),
        (2, Some(t0), Some(t1)) => combine_sym_add(combine_sym_add(t0, t1, spec), SymVal::Const(const_sum), spec),
        _ => SymVal::Unknown,
    }
}

fn apply_alu_imm(op: AluOp, cur: SymVal, imm: i64, width: u8, spec: &ComposedNvmeBridgeSpec) -> SymVal {
    if width < 4 { return SymVal::Unknown; }
    let mask = if width == 4 { 0xFFFF_FFFFu64 } else { u64::MAX };
    let shift = (imm as u32) & if width == 8 { 63 } else { 31 };
    match (op, cur) {
        (AluOp::Add, SymVal::StackPtr(d)) if width == 8 => SymVal::StackPtr(d.wrapping_add(imm)),
        (AluOp::Add, v) if width == 8 => combine_sym_add(v, SymVal::Const(imm as u64), spec),
        (AluOp::Add, SymVal::Const(c)) => SymVal::Const(c.wrapping_add(imm as u64) & mask),
        (AluOp::Sub, SymVal::SubmitNewTail(tx)) if imm == 1 => SymVal::SubmitOldTailRaw(tx),
        (AluOp::Sub, SymVal::StackPtr(d)) if width == 8 => SymVal::StackPtr(d.wrapping_sub(imm)),
        (AluOp::Sub, SymVal::Const(c)) => SymVal::Const(c.wrapping_sub(imm as u64) & mask),
        (AluOp::And, SymVal::SubmitOldTailRaw(tx)) if imm == 15 => SymVal::SubmitSlotScaled { tx_id: tx, factor: 1 },
        (AluOp::And, SymVal::PollCqHead(obs_id)) if imm == 15 => SymVal::PollSlotScaled { obs_id, factor: 1 },
        (AluOp::And, SymVal::Const(c)) => SymVal::Const((c & (imm as u64)) & mask),
        (AluOp::Or, SymVal::Const(c)) => SymVal::Const((c | (imm as u64)) & mask),
        (AluOp::Xor, SymVal::Const(c)) => SymVal::Const((c ^ (imm as u64)) & mask),
        (AluOp::Shl, SymVal::SubmitSlotScaled { tx_id, factor }) if (0..=16).contains(&imm) => SymVal::SubmitSlotScaled { tx_id, factor: factor.saturating_mul(1u64 << (imm as u32)) },
        (AluOp::Shl, SymVal::PollSlotScaled { obs_id, factor }) if (0..=16).contains(&imm) => SymVal::PollSlotScaled { obs_id, factor: factor.saturating_mul(1u64 << (imm as u32)) },
        (AluOp::Shl, SymVal::NvmeDbStrideScaled(k)) if (0..=8).contains(&imm) => SymVal::NvmeDbStrideScaled(k.wrapping_mul(1i64 << (imm as u32))),
        (AluOp::Shl, SymVal::Const(c)) => SymVal::Const(((c & mask).wrapping_shl(shift)) & mask),
        (AluOp::Shr, SymVal::Const(c)) => SymVal::Const(((c & mask).wrapping_shr(shift)) & mask),
        (AluOp::Imul, SymVal::SubmitSlotScaled { tx_id, factor }) if imm > 0 => SymVal::SubmitSlotScaled { tx_id, factor: factor.saturating_mul(imm as u64) },
        (AluOp::Imul, SymVal::PollSlotScaled { obs_id, factor }) if imm > 0 => SymVal::PollSlotScaled { obs_id, factor: factor.saturating_mul(imm as u64) },
        (AluOp::Imul, SymVal::NvmeDbStrideScaled(k)) => SymVal::NvmeDbStrideScaled(k.wrapping_mul(imm)),
        (AluOp::Imul, SymVal::Const(c)) => SymVal::Const(c.wrapping_mul(imm as u64) & mask),
        _ => SymVal::Unknown,
    }
}

fn apply_alu_reg(op: AluOp, dst_val: SymVal, src_val: SymVal, same_reg: bool, width: u8, spec: &ComposedNvmeBridgeSpec) -> SymVal {
    if width < 4 { return SymVal::Unknown; }
    if same_reg && matches!(op, AluOp::Xor | AluOp::Sub) { return SymVal::Const(0); }
    let mask = if width == 4 { 0xFFFF_FFFFu64 } else { u64::MAX };
    match (op, dst_val, src_val) {
        (AluOp::Add, a, b) if width == 8 => combine_sym_add(a, b, spec),
        (AluOp::Add, SymVal::Const(a), SymVal::Const(b)) => SymVal::Const(a.wrapping_add(b) & 0xFFFF_FFFF),
        (AluOp::Sub, SymVal::Const(a), SymVal::Const(b)) => SymVal::Const(a.wrapping_sub(b) & mask),
        (AluOp::Sub, SymVal::SubmitNewTail(tx), SymVal::Const(1)) => SymVal::SubmitOldTailRaw(tx),
        (AluOp::And, SymVal::SubmitOldTailRaw(tx), SymVal::Const(15)) | (AluOp::And, SymVal::Const(15), SymVal::SubmitOldTailRaw(tx)) => SymVal::SubmitSlotScaled { tx_id: tx, factor: 1 },
        (AluOp::And, SymVal::PollCqHead(obs_id), SymVal::Const(15)) | (AluOp::And, SymVal::Const(15), SymVal::PollCqHead(obs_id)) => SymVal::PollSlotScaled { obs_id, factor: 1 },
        (AluOp::And, SymVal::Const(a), SymVal::Const(b)) => SymVal::Const((a & b) & mask),
        (AluOp::Or, SymVal::Const(a), SymVal::Const(b)) => SymVal::Const((a | b) & mask),
        (AluOp::Xor, SymVal::Const(a), SymVal::Const(b)) => SymVal::Const((a ^ b) & mask),
        (AluOp::Imul, SymVal::Const(a), SymVal::Const(b)) => SymVal::Const(a.wrapping_mul(b) & mask),
        _ => SymVal::Unknown,
    }
}

struct RuntimeAuditOutcome { verified_submit_tx_count: usize, verified_poll_tx_count: usize }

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
    addr_sym: SymVal, written_val: SymVal, width: u8, st: &mut RuntimeState,
    spec: &ComposedNvmeBridgeSpec, tracker: &mut RuntimeTxTracker, pc: u64,
) -> Result<(), BridgeAuditError> {
    let w64 = u64::from(width);
    match addr_sym {
        SymVal::StackPtr(off) => {
            let stack_len = spec.stack_range.len as i64;
            let Some(write_end) = off.checked_add(i64::from(width)) else {
                bail_at!(E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, "runtime stack write at 0x{pc:x} offset overflow");
            };
            ensure_at!(off >= -stack_len && write_end <= 0, E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, "runtime stack write at 0x{pc:x} offset [{off}..{write_end}) escapes stack_range");
            let mut overlapping = Vec::new();
            for (&slot_off, &slot_val) in &st.stack_slots {
                let slot_end = slot_off.saturating_add(8);
                if off < slot_end && slot_off < write_end {
                    ensure_at!(slot_val != SymVal::SavedRetAddr, E_BRIDGE_UNSAFE_HELPER_RET, pc, "runtime stack write at 0x{pc:x} spanning [{off}..{write_end}) overlaps saved return address slot [{slot_off}..{slot_end})");
                    overlapping.push(slot_off);
                }
            }
            for slot_off in overlapping { st.stack_slots.remove(&slot_off); }
            if width == 8 { st.stack_slots.insert(off, written_val); }
            Ok(())
        }
        SymVal::Const(addr) => {
            let io_range = VaddrRange::new(spec.io_buf_vaddr, spec.io_buf_len);
            if range_contains_span(io_range, addr, w64) {
                st.update_io_buf_span(addr - spec.io_buf_vaddr, w64, (width == 8).then_some(written_val), false);
                return Ok(());
            }
            ensure_edge!(st.cqe_ingress == CqeIngressState::None, E_BRIDGE_POLL_TX_VIOLATION, pc, addr, "intervening non-io_buf write to 0x{addr:x} at 0x{pc:x} while CQE ingress copy {:?} is pending POLL", st.cqe_ingress);
            if range_contains_span(spec.bridge_state_range, addr, w64) {
                let rel = addr - spec.bridge_state_range.start;
                ensure_edge!(
                    !spans_overlap(rel, w64, spec.state_off_nvme_bar0, 8) && !spans_overlap(rel, w64, spec.state_off_nvme_db_stride, 8),
                    E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, addr, "runtime write at 0x{pc:x} mutates boot-immutable NVMe BAR0/db_stride state at offset 0x{rel:x}"
                );
                return Ok(());
            }
            if spec.runtime_dma_ranges.iter().any(|dma| range_contains_span(*dma, addr, w64)) { return Ok(()); }
            bail_edge!(E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, addr, "forbidden runtime write at 0x{pc:x} targeting [0x{addr:x}..+0x{w64:x})")
        }
        SymVal::PollCqeDstPtr { obs_id, byte_off } => {
            if width == 8 && byte_off == 0 && written_val == SymVal::PollCqeWord0(obs_id) {
                return apply_cqe_ingress_copy(st, obs_id, 0b01, pc);
            }
            if width == 8 && byte_off == 8 && written_val == SymVal::PollCqeWord1(obs_id) {
                return apply_cqe_ingress_copy(st, obs_id, 0b10, pc);
            }
            bail_at!(E_BRIDGE_POLL_TX_VIOLATION, pc, "unchecked or mismatched write to nvme_state CQE ring at 0x{pc:x} (obs_id=0x{obs_id:x}, byte_off={byte_off}, width={width}, val={written_val:?})")
        }
        SymVal::NvmeBar0Ptr { stride_mult, byte_off } => {
            ensure_at!(st.cqe_ingress == CqeIngressState::None, E_BRIDGE_POLL_TX_VIOLATION, pc, "intervening BAR0 MMIO write at 0x{pc:x} while CQE ingress copy {:?} is pending POLL", st.cqe_ingress);
            if byte_off == NVME_DOORBELL_BASE_OFFSET && stride_mult == 2 {
                let ActiveTx::Submit { tx_site, tx_id, domain, sqe_copied, doorbell_count } = st.active_tx else {
                    bail_at!(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, "SQ1 doorbell write at 0x{pc:x} outside an active SUBMIT transaction");
                };
                ensure_at!(domain == SUB_ZERO, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, "SQ1 doorbell write at 0x{pc:x} reachable with non-zero SUBMIT status domain=0x{domain:02x} (must be exact rax == 0 ONLY!)");
                ensure_at!(width == 4, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, "SQ1 doorbell write at 0x{pc:x} width={width}, expected 32-bit (4)");
                ensure_at!(written_val == SymVal::SubmitNewTail(tx_id), E_BRIDGE_SUBMIT_TX_VIOLATION, pc, "SQ1 doorbell write at 0x{pc:x} writes {written_val:?}, expected post-check new_tail [io_buf + 112]");
                ensure_at!(sqe_copied, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, "SQ1 doorbell written at 0x{pc:x} before exact 64B SQE copy");
                ensure_at!(doorbell_count == 0, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, "duplicate/aliasing SQ1 doorbell write at 0x{pc:x}");
                st.active_tx = ActiveTx::Submit { tx_site, tx_id, domain, sqe_copied, doorbell_count: 1 };
                tracker.verified_submit_instances.insert(tx_id);
                tracker.verified_submit_sites.insert(tx_site);
                return Ok(());
            }
            if byte_off == NVME_DOORBELL_BASE_OFFSET && stride_mult == 3 {
                let ActiveTx::Poll { tx_site, tx_id, domain, doorbell_count } = st.active_tx else {
                    bail_at!(E_BRIDGE_POLL_TX_VIOLATION, pc, "CQ1 doorbell write at 0x{pc:x} outside an active POLL transaction");
                };
                ensure_at!(domain != 0 && (domain & !POLL_ACK_EXACT) == 0, E_BRIDGE_POLL_TX_VIOLATION, pc, "CQ1 doorbell write at 0x{pc:x} reachable with forbidden POLL status domain=0x{domain:02x} (allowed ONLY rax==0 || rax==-96)");
                ensure_at!(width == 4, E_BRIDGE_POLL_TX_VIOLATION, pc, "CQ1 doorbell write at 0x{pc:x} width={width}, expected 32-bit (4)");
                ensure_at!(written_val == SymVal::PollNewHead(tx_id), E_BRIDGE_POLL_TX_VIOLATION, pc, "CQ1 doorbell write at 0x{pc:x} writes {written_val:?}, expected [io_buf + 104]");
                ensure_at!(doorbell_count == 0, E_BRIDGE_POLL_TX_VIOLATION, pc, "duplicate/aliasing CQ1 doorbell write at 0x{pc:x}");
                st.active_tx = ActiveTx::Poll { tx_site, tx_id, domain, doorbell_count: 1 };
                *tracker.poll_instance_domains.entry(tx_id).or_insert(0) |= domain;
                tracker.verified_poll_sites.insert(tx_site);
                return Ok(());
            }
            bail_at!(E_BRIDGE_UNAUTHORIZED_MMIO, pc, "unauthorized runtime BAR0 MMIO write at 0x{pc:x} (stride_mult={stride_mult}, byte_off=0x{byte_off:x})")
        }
        _ => bail_at!(E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, "unclassified/forbidden runtime memory write at 0x{pc:x} targeting {addr_sym:?}"),
    }
}

fn eval_runtime_load(
    addr_sym: SymVal, width: u8, sign_extend: bool, st: &RuntimeState, spec: &ComposedNvmeBridgeSpec, pc: u64,
) -> Result<SymVal, BridgeAuditError> {
    match addr_sym {
        SymVal::NvmeBar0Ptr { stride_mult, byte_off } => bail_at!(E_BRIDGE_UNAUTHORIZED_MMIO, pc, "unauthorized runtime BAR0 MMIO read at 0x{pc:x} (stride_mult={stride_mult}, byte_off=0x{byte_off:x})"),
        SymVal::StackPtr(off) if width == 8 && !sign_extend => Ok(st.stack_slots.get(&off).copied().unwrap_or(SymVal::Unknown)),
        SymVal::PollCqeSrcPtr { obs_id, byte_off } if width == 8 && !sign_extend => Ok(match byte_off {
            0 => SymVal::PollCqeWord0(obs_id),
            8 => SymVal::PollCqeWord1(obs_id),
            _ => SymVal::Unknown,
        }),
        SymVal::Const(addr) if !sign_extend => {
            if width == 8 && addr == spec.bridge_state_range.start + spec.state_off_nvme_bar0 {
                return Ok(SymVal::NvmeBar0Ptr { stride_mult: 0, byte_off: 0 });
            }
            if width == 8 && addr == spec.bridge_state_range.start + spec.state_off_nvme_db_stride {
                return Ok(SymVal::NvmeDbStrideScaled(1));
            }
            if (width == 4 || width == 8) && addr == spec.os_world_vaddr + NVME_CQ_HEAD_OFFSET {
                ensure_edge!(st.cqe_ingress == CqeIngressState::None, E_BRIDGE_POLL_TX_VIOLATION, pc, addr, "re-reading cq_head at 0x{pc:x} while prior CQE ingress copy {:?} is unconsumed", st.cqe_ingress);
                return Ok(SymVal::PollCqHead(pc));
            }
            if (width == 4 || width == 8) && addr == spec.io_buf_vaddr + IO_BUF_SUBMIT_NEW_TAIL_OFFSET {
                if let ActiveTx::Submit { tx_site: _, tx_id, domain, sqe_copied: _, doorbell_count: _ } = st.active_tx {
                    if st.io_buf_fresh_from == Some(TxTag::Submit(tx_id)) {
                        ensure_edge!(domain == SUB_ZERO, E_BRIDGE_SUBMIT_TX_VIOLATION, pc, addr, "SUBMIT transaction loads new_tail [io_buf + 112] at 0x{pc:x} before proving exact rax == 0 (domain=0x{domain:02x})");
                        return Ok(SymVal::SubmitNewTail(tx_id));
                    }
                }
            }
            if (width == 4 || width == 8) && addr == spec.io_buf_vaddr + IO_BUF_POLL_NEW_HEAD_OFFSET {
                if let ActiveTx::Poll { tx_site: _, tx_id, domain: _, doorbell_count: _ } = st.active_tx {
                    if st.io_buf_fresh_from == Some(TxTag::Poll(tx_id)) {
                        return Ok(SymVal::PollNewHead(tx_id));
                    }
                }
            }
            Ok(SymVal::Unknown)
        }
        _ => Ok(SymVal::Unknown),
    }
}

fn push_runtime_stack(
    st: &mut RuntimeState, val: SymVal, spec: &ComposedNvmeBridgeSpec, tracker: &mut RuntimeTxTracker,
    pc: u64, call_target: Option<u64>, label: &str,
) -> Result<(), BridgeAuditError> {
    let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else {
        let code = if call_target.is_some() { E_BRIDGE_UNSAFE_HELPER_RET } else { E_BRIDGE_FORBIDDEN_RUNTIME_WRITE };
        return Err(BridgeAuditError::with_addrs(code, format!("{label} at 0x{pc:x} with untracked rsp"), Some(pc), call_target));
    };
    let new_d = d - 8;
    classify_and_apply_runtime_store(SymVal::StackPtr(new_d), val, 8, st, spec, tracker, pc)?;
    st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(new_d);
    Ok(())
}

fn check_runtime_string_dst(
    dst_addr: u64, width: u8, rep: bool, st: &RuntimeState, spec: &ComposedNvmeBridgeSpec, pc: u64, label: &str,
) -> Result<(u64, bool), BridgeAuditError> {
    let rcx_v = st.regs[usize::from(REG_RCX)];
    let count = if rep {
        match rcx_v {
            SymVal::Const(c) if c > 0 => c,
            _ => bail_edge!(E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, dst_addr, "forbidden runtime {label} at 0x{pc:x} with non-constant/zero rcx={rcx_v:?}"),
        }
    } else {
        1
    };
    let total_bytes = count.checked_mul(u64::from(width))
        .ok_or_else(|| BridgeAuditError::edge(E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, dst_addr, format!("runtime {label} length overflow at 0x{pc:x}")))?;
    let in_io = range_contains_span(VaddrRange::new(spec.io_buf_vaddr, spec.io_buf_len), dst_addr, total_bytes);
    let in_dma = spec.runtime_dma_ranges.iter().any(|r| range_contains_span(*r, dst_addr, total_bytes));
    ensure_edge!(in_io || in_dma, E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, dst_addr, "forbidden runtime {label} at 0x{pc:x} writing [0x{dst_addr:x}..+0x{total_bytes:x})");
    ensure_edge!(in_io || st.cqe_ingress == CqeIngressState::None, E_BRIDGE_POLL_TX_VIOLATION, pc, dst_addr, "intervening DMA {label} at 0x{pc:x} while CQE ingress copy {:?} is pending POLL", st.cqe_ingress);
    Ok((total_bytes, in_io))
}

fn check_runtime_port(st: &RuntimeState, port_imm: Option<u8>, width: u8, is_in: bool, pc: u64) -> Result<(), BridgeAuditError> {
    let dir = if is_in { "input" } else { "output" };
    ensure_at!(st.cqe_ingress == CqeIngressState::None, E_BRIDGE_POLL_TX_VIOLATION, pc, "intervening port {dir} at 0x{pc:x} while CQE ingress copy {:?} is pending POLL", st.cqe_ingress);
    let Some(port) = port_imm.map(u16::from).or(st.dx_port) else {
        bail_at!(E_BRIDGE_UNAUTHORIZED_MMIO, pc, "runtime port {dir} at 0x{pc:x} uses unknown/unproven DX port");
    };
    let allowed = if is_in { is_allowed_runtime_port_in(port, width) } else { is_allowed_runtime_port_out(port, width) };
    ensure_edge!(allowed, E_BRIDGE_UNAUTHORIZED_MMIO, pc, u64::from(port), "runtime port {dir} at 0x{pc:x} targets non-allowlisted port 0x{port:04x} (width={width})");
    Ok(())
}

type RuntimeStateKey = (Vec<u64>, u64, ActiveTx, CqeIngressState);

fn audit_runtime_semantics(env: &RuntimeAuditEnv<'_>) -> Result<RuntimeAuditOutcome, BridgeAuditError> {
    let entry_st = RuntimeState::entry(env.runtime_entry_rbp);
    let start_key: RuntimeStateKey = (Vec::new(), env.spec.runtime_loop_entry_vaddr, entry_st.active_tx, entry_st.cqe_ingress);
    let mut states = BTreeMap::from([(start_key.clone(), entry_st)]);
    let mut queue = VecDeque::from([start_key]);
    let mut tracker = RuntimeTxTracker {
        seen_submit_instances: BTreeSet::new(), verified_submit_instances: BTreeSet::new(),
        verified_submit_sites: BTreeSet::new(), seen_poll_instances: BTreeSet::new(),
        poll_instance_domains: BTreeMap::new(), verified_poll_sites: BTreeSet::new(),
    };

    let push_state = |states: &mut BTreeMap<RuntimeStateKey, RuntimeState>, queue: &mut VecDeque<RuntimeStateKey>, call_stack: Vec<u64>, succ_pc: u64, st: RuntimeState| {
        let key: RuntimeStateKey = (call_stack, succ_pc, st.active_tx, st.cqe_ingress);
        if let Some(existing) = states.get_mut(&key) {
            if existing.join_from(&st) { queue.push_back(key); }
        } else {
            states.insert(key.clone(), st);
            queue.push_back(key);
        }
    };

    let push_intra_edge = |states: &mut BTreeMap<RuntimeStateKey, RuntimeState>, queue: &mut VecDeque<RuntimeStateKey>, from_pc: u64, call_stack: Vec<u64>, succ_pc: u64, mut st: RuntimeState| -> Result<(), BridgeAuditError> {
        if env.back_edges.contains(&(from_pc, succ_pc)) {
            verify_active_tx_discharged(st.active_tx, st.cqe_ingress, from_pc, false)?;
            scrub_tx_tokens(&mut st);
        }
        push_state(states, queue, call_stack, succ_pc, st);
        Ok(())
    };

    let (mut steps, mut tx_exec_epoch) = (0usize, 0u64);
    const MAX_ABSTRACT_STEPS: usize = 200_000;

    while let Some(cur_key) = queue.pop_front() {
        steps += 1;
        let (call_stack, pc, _, _) = cur_key.clone();
        ensure_at!(steps <= MAX_ABSTRACT_STEPS, E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, "runtime abstract interpreter exceeded step budget without converging");
        let mut st = states[&cur_key].clone();
        let insn = env.insns[&pc];
        let next = insn.next_vaddr();

        ensure_at!(!is_privileged_boot_op(insn.op), E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME, pc, "privileged boot instruction {:?} reachable in runtime at 0x{pc:x}", insn.op);
        ensure_at!(insn.op != DetailedOp::Std, E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, "forbidden STD (DF=1) in runtime at 0x{pc:x}");

        match insn.op {
            DetailedOp::Nop | DetailedOp::Cli | DetailedOp::Cld | DetailedOp::Fence => {}
            DetailedOp::Hlt => {
                verify_active_tx_discharged(st.active_tx, st.cqe_ingress, pc, false)?;
                continue;
            }
            DetailedOp::Ret => {
                verify_active_tx_discharged(st.active_tx, st.cqe_ingress, pc, false)?;
                let mut parent_stack = call_stack;
                let Some(ret_pc) = parent_stack.pop() else { bail_at!(E_BRIDGE_UNSAFE_HELPER_RET, pc, "runtime executed ret with empty call stack at 0x{pc:x}"); };
                let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else { bail_at!(E_BRIDGE_UNSAFE_HELPER_RET, pc, "runtime executed ret with untracked rsp at 0x{pc:x}"); };
                ensure_at!(st.stack_slots.get(&d) == Some(&SymVal::SavedRetAddr), E_BRIDGE_UNSAFE_HELPER_RET, pc, "runtime ret at 0x{pc:x} does not pop verified SavedRetAddr at stack offset {d}");
                st.stack_slots.remove(&d);
                st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(d + 8);
                scrub_tx_tokens(&mut st);
                push_state(&mut states, &mut queue, parent_stack, ret_pc, st);
                continue;
            }
            DetailedOp::JmpRel { target } => {
                push_intra_edge(&mut states, &mut queue, pc, call_stack, target, st)?;
                continue;
            }
            DetailedOp::CallRel32 { disp32: _, target } => {
                if target == env.spec.os_step_vaddr {
                    ensure_edge!(
                        st.regs[usize::from(REG_RDI)] == SymVal::Const(env.spec.os_world_vaddr)
                            && st.regs[usize::from(REG_RSI)] == SymVal::Const(env.spec.io_buf_vaddr),
                        E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "call os_step at 0x{pc:x} does not pass exact (rdi=os_world, rsi=io_buf)"
                    );
                    verify_root_call_stack_preconditions(&st, env.spec, pc, target)?;
                    let SymVal::Const(event_code) = st.regs[usize::from(REG_RDX)] else {
                        bail_edge!(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "call os_step at 0x{pc:x} has unknown/unproven event register rdx={:?}", st.regs[usize::from(REG_RDX)]);
                    };
                    ensure_edge!(matches!(event_code, 0..=4), E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "call os_step at 0x{pc:x} has out-of-range event code rdx={event_code} (allowed 0..=4)");
                    let sub_op_val = st.io_buf_words[IO_WORD_SUB_OP];
                    let is_poll_call = event_code == 3 && sub_op_val == SymVal::Const(2);
                    verify_active_tx_discharged(st.active_tx, st.cqe_ingress, pc, is_poll_call)?;

                    tx_exec_epoch = tx_exec_epoch.checked_add(1).ok_or_else(|| BridgeAuditError::edge(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, format!("call os_step at 0x{pc:x} exhausted monotonic tx_epoch")))?;
                    let tx_id = compute_tx_instance_id(&call_stack, pc, tx_exec_epoch);
                    let (ret_sym, new_tx, fresh_tag) = match (event_code, sub_op_val) {
                        (3, SymVal::Const(1)) => {
                            verify_submit_dma_prp1_containment(&st, env.spec, pc, target)?;
                            tracker.seen_submit_instances.insert((tx_id, pc));
                            (SymVal::SubmitStatus(tx_id), ActiveTx::Submit { tx_site: pc, tx_id, domain: SUB_ALL, sqe_copied: false, doorbell_count: 0 }, Some(TxTag::Submit(tx_id)))
                        }
                        (3, SymVal::Const(2)) => {
                            ensure_edge!(matches!(st.cqe_ingress, CqeIngressState::Ready { obs_id: _ }), E_BRIDGE_POLL_TX_VIOLATION, pc, target, "CQ1 POLL call os_step at 0x{pc:x} missing bound 16-byte CQE ingress copy (state={:?})", st.cqe_ingress);
                            tracker.seen_poll_instances.insert((tx_id, pc));
                            (SymVal::PollStatus(tx_id), ActiveTx::Poll { tx_site: pc, tx_id, domain: POLL_ALL, doorbell_count: 0 }, Some(TxTag::Poll(tx_id)))
                        }
                        (3, SymVal::Const(0)) | (0 | 1 | 2 | 4, _) => (SymVal::Unknown, ActiveTx::None, None),
                        (3, other) => bail_edge!(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, target, "NVMe event=3 call os_step at 0x{pc:x} has unclassified io_buf[24] sub_op={other:?}"),
                        _ => unreachable!(),
                    };

                    scrub_tx_tokens(&mut st);
                    for r in CALLER_SAVED_REGS { st.regs[usize::from(r)] = SymVal::Unknown; }
                    st.dx_port = None;
                    st.regs[usize::from(REG_RAX)] = ret_sym;
                    st.flags = FlagsKind::None;
                    st.io_buf_words = [SymVal::Unknown; 4];
                    st.io_buf_fresh_from = fresh_tag;
                    st.cqe_ingress = CqeIngressState::None;
                    st.active_tx = new_tx;
                    push_state(&mut states, &mut queue, call_stack, next, st);
                } else {
                    ensure_edge!(st.cqe_ingress == CqeIngressState::None, E_BRIDGE_POLL_TX_VIOLATION, pc, target, "intervening helper call to 0x{target:x} at 0x{pc:x} while CQE ingress copy {:?} is pending POLL", st.cqe_ingress);
                    push_runtime_stack(&mut st, SymVal::SavedRetAddr, env.spec, &mut tracker, pc, Some(target), "internal helper call")?;
                    let mut callee_stack = call_stack;
                    callee_stack.push(next);
                    st.flags = FlagsKind::None;
                    push_state(&mut states, &mut queue, callee_stack, target, st);
                }
                continue;
            }
            DetailedOp::Jcc { cond, target } => {
                let (mut taken_st, mut fall_st) = (st.clone(), st);
                let (mut taken_live, mut fall_live) = (true, true);
                if let Some((t_tx, f_tx)) = refine_tx_on_jcc(taken_st.flags, taken_st.active_tx, cond) {
                    taken_live = t_tx.is_some();
                    fall_live = f_tx.is_some();
                    if let Some(tx) = t_tx { taken_st.active_tx = tx; }
                    if let Some(tx) = f_tx { fall_st.active_tx = tx; }
                }
                if taken_live { push_intra_edge(&mut states, &mut queue, pc, call_stack.clone(), target, taken_st)?; }
                if fall_live { push_intra_edge(&mut states, &mut queue, pc, call_stack, next, fall_st)?; }
                continue;
            }
            DetailedOp::LoopRel8 { target } => {
                st.regs[usize::from(REG_RCX)] = SymVal::Unknown;
                push_intra_edge(&mut states, &mut queue, pc, call_stack.clone(), target, st.clone())?;
                push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
                continue;
            }
            DetailedOp::MovRegImm { dst, imm, width, high8 } => {
                st.regs[usize::from(dst)] = match width {
                    8 => SymVal::Const(imm),
                    4 => SymVal::Const(imm & 0xFFFF_FFFF),
                    _ => SymVal::Unknown,
                };
                if dst == REG_RDX {
                    st.dx_port = match (width, high8) {
                        (8 | 4 | 2, _) => Some((imm & 0xFFFF) as u16),
                        (1, false) => st.dx_port.map(|dx| (dx & 0xFF00) | ((imm & 0xFF) as u16)),
                        (1, true) => st.dx_port.map(|dx| (dx & 0x00FF) | (((imm & 0xFF) as u16) << 8)),
                        _ => None,
                    };
                }
            }
            DetailedOp::MovRegReg { dst, src, width } => {
                let src_val = st.regs[usize::from(src)];
                st.regs[usize::from(dst)] = match (width, src_val) {
                    (8, v) => v,
                    (4, SymVal::Const(c)) => SymVal::Const(c & 0xFFFF_FFFF),
                    (4, v @ (SymVal::SubmitNewTail(_) | SymVal::SubmitOldTailRaw(_)
                        | SymVal::SubmitSlotScaled { tx_id: _, factor: _ }
                        | SymVal::PollCqHead(_) | SymVal::PollSlotScaled { obs_id: _, factor: _ }
                        | SymVal::PollNewHead(_))) => v,
                    _ => SymVal::Unknown,
                };
                if dst == REG_RDX && !(src == REG_RDX && width >= 2) {
                    st.dx_port = if width >= 2 {
                        match src_val { SymVal::Const(c) => Some((c & 0xFFFF) as u16), _ => None }
                    } else {
                        None
                    };
                }
            }
            DetailedOp::MovExtendRegReg { dst, src, dst_width, src_width, extend, src_high8 } => {
                let extended = match st.regs[usize::from(src)] {
                    SymVal::Const(c) => {
                        let raw = match (src_width, src_high8) {
                            (1, true) => (c >> 8) & 0xFF, (1, false) => c & 0xFF,
                            (2, _) => c & 0xFFFF, (4, _) => c & 0xFFFF_FFFF, _ => c,
                        };
                        Some(match extend {
                            ExtendKind::ZeroExtend => raw,
                            ExtendKind::SignExtend => match src_width {
                                1 => (raw as u8 as i8 as i64) as u64,
                                2 => (raw as u16 as i16 as i64) as u64,
                                4 => (raw as u32 as i32 as i64) as u64,
                                _ => raw,
                            },
                        })
                    }
                    _ => None,
                };
                st.regs[usize::from(dst)] = match (dst_width, extended) {
                    (8, Some(v)) => SymVal::Const(v),
                    (4, Some(v)) => SymVal::Const(v & 0xFFFF_FFFF),
                    _ => SymVal::Unknown,
                };
                if dst == REG_RDX { st.dx_port = extended.map(|v| (v & 0xFFFF) as u16); }
            }
            DetailedOp::Lea { dst, mem, width } => {
                let addr = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                st.regs[usize::from(dst)] = match (width, addr) {
                    (8, v) => v,
                    (4, SymVal::Const(c)) => SymVal::Const(c & 0xFFFF_FFFF),
                    _ => SymVal::Unknown,
                };
                if dst == REG_RDX { st.sync_dx_port_from_reg(); }
            }
            DetailedOp::LoadMem { dst, mem, width, sign_extend } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                st.regs[usize::from(dst)] = eval_runtime_load(addr_sym, width, sign_extend, &st, env.spec, pc)?;
                if dst == REG_RDX { st.sync_dx_port_from_reg(); }
            }
            DetailedOp::StoreMemReg { mem, src, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                classify_and_apply_runtime_store(addr_sym, st.regs[usize::from(src)], width, &mut st, env.spec, &mut tracker, pc)?;
            }
            DetailedOp::StoreMemImm { mem, imm, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let val = if width == 8 { SymVal::Const(imm as u64) } else { SymVal::Const((imm as u64) & ((1u64 << (u32::from(width) * 8)) - 1)) };
                classify_and_apply_runtime_store(addr_sym, val, width, &mut st, env.spec, &mut tracker, pc)?;
            }
            DetailedOp::AluMemImm { op: _, mem, imm: _, width } | DetailedOp::AluMemReg { op: _, mem, src: _, width }
            | DetailedOp::IncDecMem { mem, width } | DetailedOp::UnaryMem { mem, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                classify_and_apply_runtime_store(addr_sym, SymVal::Unknown, width, &mut st, env.spec, &mut tracker, pc)?;
                st.flags = FlagsKind::None;
            }
            DetailedOp::SetccMem { mem } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                classify_and_apply_runtime_store(addr_sym, SymVal::Unknown, 1, &mut st, env.spec, &mut tracker, pc)?;
            }
            DetailedOp::XchgMemReg { mem, reg, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                classify_and_apply_runtime_store(addr_sym, SymVal::Unknown, width, &mut st, env.spec, &mut tracker, pc)?;
                st.regs[usize::from(reg)] = SymVal::Unknown;
                if reg == REG_RDX { st.dx_port = None; }
            }
            DetailedOp::PushReg { src } => {
                let val = st.regs[usize::from(src)];
                push_runtime_stack(&mut st, val, env.spec, &mut tracker, pc, None, "runtime push")?;
            }
            DetailedOp::PushImm { imm } => {
                push_runtime_stack(&mut st, SymVal::Const(imm as u64), env.spec, &mut tracker, pc, None, "runtime push imm")?;
            }
            DetailedOp::PushMem { mem } => {
                let addr = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let val = eval_runtime_load(addr, 8, false, &st, env.spec, pc)?;
                push_runtime_stack(&mut st, val, env.spec, &mut tracker, pc, None, "runtime push mem")?;
            }
            DetailedOp::PopReg { dst } => {
                let SymVal::StackPtr(d) = st.regs[usize::from(REG_RSP)] else {
                    bail_at!(E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, "runtime pop at 0x{pc:x} with untracked rsp");
                };
                let pop_end = d.saturating_add(8);
                for (&slot_off, &slot_val) in &st.stack_slots {
                    let slot_end = slot_off.saturating_add(8);
                    ensure_at!(!(d < slot_end && slot_off < pop_end && slot_val == SymVal::SavedRetAddr), E_BRIDGE_UNSAFE_HELPER_RET, pc, "runtime pop at 0x{pc:x} pops saved return address slot [{slot_off}..{slot_end})");
                }
                let popped = st.stack_slots.remove(&d).unwrap_or(SymVal::Unknown);
                st.regs[usize::from(REG_RSP)] = SymVal::StackPtr(d + 8);
                st.regs[usize::from(dst)] = popped;
                if dst == REG_RDX { st.sync_dx_port_from_reg(); }
            }
            DetailedOp::RepMovs { width, rep } => {
                let (rsi_v, rdi_v, rcx_v) = (st.regs[usize::from(REG_RSI)], st.regs[usize::from(REG_RDI)], st.regs[usize::from(REG_RCX)]);
                if width == 8 && rep && matches!(rdi_v, SymVal::SubmitSqeDstPtr(_)) {
                    let SymVal::SubmitSqeDstPtr(dst_tx) = rdi_v else { unreachable!() };
                    let ActiveTx::Submit { tx_site, tx_id, domain, sqe_copied, doorbell_count } = st.active_tx else {
                        bail_at!(E_BRIDGE_SUBMIT_TX_VIOLATION, pc, "SQE rep movsq at 0x{pc:x} outside active SUBMIT transaction");
                    };
                    ensure_at!(
                        dst_tx == tx_id && rsi_v == SymVal::SubmitSqeSrcPtr(tx_id) && rcx_v == SymVal::Const(8)
                            && domain == SUB_ZERO && !sqe_copied && doorbell_count == 0 && st.cqe_ingress == CqeIngressState::None,
                        E_BRIDGE_SUBMIT_TX_VIOLATION, pc, "invalid SUBMIT SQE copy at 0x{pc:x}: rsi={rsi_v:?} rdi={rdi_v:?} rcx={rcx_v:?} domain=0x{domain:02x} sqe_copied={sqe_copied} doorbell_count={doorbell_count}"
                    );
                    st.active_tx = ActiveTx::Submit { tx_site, tx_id, domain, sqe_copied: true, doorbell_count };
                    st.regs[usize::from(REG_RCX)] = SymVal::Const(0);
                    st.regs[usize::from(REG_RSI)] = SymVal::Unknown;
                    st.regs[usize::from(REG_RDI)] = SymVal::Unknown;
                } else if let (8, SymVal::PollCqeSrcPtr { obs_id: src_obs, byte_off: src_off }, SymVal::PollCqeDstPtr { obs_id: dst_obs, byte_off: dst_off }) = (width, rsi_v, rdi_v) {
                    ensure_at!(src_obs == dst_obs, E_BRIDGE_POLL_TX_VIOLATION, pc, "mismatched CQE ingress src/dst cq_head observations at 0x{pc:x} (src=0x{src_obs:x}, dst=0x{dst_obs:x})");
                    let (half_bits, next_off) = if rep && src_off == 0 && dst_off == 0 && rcx_v == SymVal::Const(2) {
                        st.regs[usize::from(REG_RCX)] = SymVal::Const(0);
                        (0b11, 16)
                    } else if !rep && src_off == 0 && dst_off == 0 {
                        (0b01, 8)
                    } else if !rep && src_off == 8 && dst_off == 8 {
                        (0b10, 16)
                    } else {
                        bail_at!(E_BRIDGE_POLL_TX_VIOLATION, pc, "invalid/duplicate CQE ingress movsq at 0x{pc:x} (rep={rep}, src_off={src_off}, dst_off={dst_off}, rcx={rcx_v:?})");
                    };
                    apply_cqe_ingress_copy(&mut st, src_obs, half_bits, pc)?;
                    st.regs[usize::from(REG_RSI)] = SymVal::PollCqeSrcPtr { obs_id: src_obs, byte_off: next_off };
                    st.regs[usize::from(REG_RDI)] = SymVal::PollCqeDstPtr { obs_id: dst_obs, byte_off: next_off };
                } else if let SymVal::Const(dst_addr) = rdi_v {
                    let (total_bytes, in_io) = check_runtime_string_dst(dst_addr, width, rep, &st, env.spec, pc, "rep movs")?;
                    if in_io { st.update_io_buf_span(dst_addr - env.spec.io_buf_vaddr, total_bytes, None, false); }
                    if rep { st.regs[usize::from(REG_RCX)] = SymVal::Const(0); }
                    st.regs[usize::from(REG_RSI)] = SymVal::Unknown;
                    st.regs[usize::from(REG_RDI)] = SymVal::Const(dst_addr.wrapping_add(total_bytes));
                } else {
                    let err_code = if matches!(st.active_tx, ActiveTx::Submit { tx_site: _, tx_id: _, domain: _, sqe_copied: _, doorbell_count: _ }) && matches!(rsi_v, SymVal::SubmitSqeSrcPtr(_)) {
                        E_BRIDGE_SUBMIT_TX_VIOLATION
                    } else if matches!(rdi_v, SymVal::PollCqeDstPtr { obs_id: _, byte_off: _ }) {
                        E_BRIDGE_POLL_TX_VIOLATION
                    } else {
                        E_BRIDGE_FORBIDDEN_RUNTIME_WRITE
                    };
                    bail_at!(err_code, pc, "forbidden/unchecked runtime movs at 0x{pc:x}: rsi={rsi_v:?} rdi={rdi_v:?} rcx={rcx_v:?} width={width} rep={rep}");
                }
            }
            DetailedOp::RepStos { width, rep } => {
                let SymVal::Const(dst_addr) = st.regs[usize::from(REG_RDI)] else {
                    bail_at!(E_BRIDGE_FORBIDDEN_RUNTIME_WRITE, pc, "forbidden runtime rep stos at 0x{pc:x} with non-constant rdi={:?}", st.regs[usize::from(REG_RDI)]);
                };
                let (total_bytes, in_io) = check_runtime_string_dst(dst_addr, width, rep, &st, env.spec, pc, "rep stos")?;
                if in_io {
                    let is_zero = st.regs[usize::from(REG_RAX)] == SymVal::Const(0);
                    st.update_io_buf_span(dst_addr - env.spec.io_buf_vaddr, total_bytes, None, is_zero);
                }
                if rep { st.regs[usize::from(REG_RCX)] = SymVal::Const(0); }
                st.regs[usize::from(REG_RDI)] = SymVal::Const(dst_addr.wrapping_add(total_bytes));
            }
            DetailedOp::Lods { width: _, rep: _ } => {
                for r in [REG_RAX, REG_RSI, REG_RCX] { st.regs[usize::from(r)] = SymVal::Unknown; }
            }
            DetailedOp::AluRegImm { op, dst, imm, width, high8: _ } => {
                let val = apply_alu_imm(op, st.regs[usize::from(dst)], imm, width, env.spec);
                st.set_alu_dst(dst, val, width);
            }
            DetailedOp::AluRegReg { op, dst, src, width } => {
                let val = apply_alu_reg(op, st.regs[usize::from(dst)], st.regs[usize::from(src)], dst == src, width, env.spec);
                st.set_alu_dst(dst, val, width);
            }
            DetailedOp::AluRegMem { op, dst, mem, width } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let rhs = eval_runtime_load(addr_sym, width, false, &st, env.spec, pc)?;
                let val = apply_alu_reg(op, st.regs[usize::from(dst)], rhs, false, width, env.spec);
                st.set_alu_dst(dst, val, width);
            }
            DetailedOp::IncDecReg { dst, delta, width } => {
                let op = if delta >= 0 { AluOp::Add } else { AluOp::Sub };
                let val = apply_alu_imm(op, st.regs[usize::from(dst)], delta.abs(), width, env.spec);
                st.set_alu_dst(dst, val, width);
            }
            DetailedOp::UnaryReg { dst } => st.set_alu_dst(dst, SymVal::Unknown, 1),
            DetailedOp::MulDiv => {
                st.regs[usize::from(REG_RAX)] = SymVal::Unknown;
                st.regs[usize::from(REG_RDX)] = SymVal::Unknown;
                st.dx_port = None;
                st.flags = FlagsKind::None;
            }
            DetailedOp::CmpTestRegReg { is_test, a, b, width } => {
                let (va, vb) = (st.regs[usize::from(a)], st.regs[usize::from(b)]);
                st.flags = if is_test && a == b {
                    match va { SymVal::SubmitStatus(tx_id) => FlagsKind::TestSubmit { tx_id, width }, SymVal::PollStatus(tx_id) => FlagsKind::TestPoll { tx_id, width }, _ => FlagsKind::None }
                } else if !is_test {
                    match (va, vb) {
                        (SymVal::SubmitStatus(tx_id), SymVal::Const(c)) => FlagsKind::CmpSubmit { tx_id, imm: c as i64, width },
                        (SymVal::PollStatus(tx_id), SymVal::Const(c)) => FlagsKind::CmpPoll { tx_id, imm: c as i64, width },
                        _ => FlagsKind::None,
                    }
                } else {
                    FlagsKind::None
                };
            }
            DetailedOp::CmpTestRegImm { is_test, a, imm, width, high8 } => {
                st.flags = if !is_test && !high8 {
                    match st.regs[usize::from(a)] {
                        SymVal::SubmitStatus(tx_id) => FlagsKind::CmpSubmit { tx_id, imm, width },
                        SymVal::PollStatus(tx_id) => FlagsKind::CmpPoll { tx_id, imm, width },
                        _ => FlagsKind::None,
                    }
                } else {
                    FlagsKind::None
                };
            }
            DetailedOp::CmpTestMem { mem } => {
                let addr_sym = eval_mem_addr_sym(mem, next, &st.regs, env.spec);
                let _ = eval_runtime_load(addr_sym, 8, false, &st, env.spec, pc)?;
                st.flags = FlagsKind::None;
            }
            DetailedOp::CmovReg { dst } | DetailedOp::SetccReg { dst } => {
                st.regs[usize::from(dst)] = SymVal::Unknown;
                if dst == REG_RDX { st.dx_port = None; }
            }
            DetailedOp::XchgRegReg { a, b, width, a_high8, b_high8 } => {
                if width == 8 && !a_high8 && !b_high8 {
                    st.regs.swap(usize::from(a), usize::from(b));
                    if a == REG_RDX || b == REG_RDX { st.sync_dx_port_from_reg(); }
                } else {
                    st.regs[usize::from(a)] = SymVal::Unknown;
                    st.regs[usize::from(b)] = SymVal::Unknown;
                    if a == REG_RDX || b == REG_RDX { st.dx_port = None; }
                }
            }
            DetailedOp::Rdtsc => {
                st.regs[usize::from(REG_RAX)] = SymVal::Unknown;
                st.regs[usize::from(REG_RDX)] = SymVal::Unknown;
                st.dx_port = None;
            }
            DetailedOp::PortIn { port_imm, width } => {
                check_runtime_port(&st, port_imm, width, true, pc)?;
                st.regs[usize::from(REG_RAX)] = SymVal::Unknown;
            }
            DetailedOp::PortOut { port_imm, width } => check_runtime_port(&st, port_imm, width, false, pc)?,
            DetailedOp::Sti | DetailedOp::Std | DetailedOp::Iretq
            | DetailedOp::FarJmp32To64 { target: _, selector: _ }
            | DetailedOp::MovFromCr { cr: _, dst: _ } | DetailedOp::MovToCr { cr: _, src: _ }
            | DetailedOp::Rdmsr | DetailedOp::Wrmsr | DetailedOp::Lgdt { mem: _ }
            | DetailedOp::Lidt { mem: _ } | DetailedOp::Invlpg { mem: _ } | DetailedOp::MovSreg { src: _ } => unreachable!(),
        }
        push_intra_edge(&mut states, &mut queue, pc, call_stack, next, st)?;
    }

    ensure_new!(!tracker.seen_submit_instances.is_empty(), E_BRIDGE_SUBMIT_TX_VIOLATION, "runtime contains zero verified NVMe SUBMIT transactions");
    for &(tx_id, tx_site) in &tracker.seen_submit_instances {
        ensure_at!(tracker.verified_submit_instances.contains(&tx_id), E_BRIDGE_SUBMIT_TX_VIOLATION, tx_site, "NVMe SUBMIT call os_step at 0x{tx_site:x} (instance 0x{tx_id:x}) never completes exact rax==0 -> 64B SQE copy -> single SQ1 doorbell transaction");
    }
    ensure_new!(!tracker.seen_poll_instances.is_empty(), E_BRIDGE_POLL_TX_VIOLATION, "runtime contains zero verified NVMe CQ1 POLL transactions");
    for &(tx_id, tx_site) in &tracker.seen_poll_instances {
        let ack_domain = tracker.poll_instance_domains.get(&tx_id).copied().unwrap_or(0);
        ensure_at!(ack_domain == POLL_ACK_EXACT, E_BRIDGE_POLL_TX_VIOLATION, tx_site, "NVMe CQ1 POLL call os_step at 0x{tx_site:x} (instance 0x{tx_id:x}) rings CQ1 doorbell on status domain=0x{ack_domain:02x}, expected exact 0x{POLL_ACK_EXACT:02x} (BOTH rax==0 AND rax==-96 ONLY!)");
    }
    Ok(RuntimeAuditOutcome {
        verified_submit_tx_count: tracker.verified_submit_sites.len(),
        verified_poll_tx_count: tracker.verified_poll_sites.len(),
    })
}

/// Strict Step 2 composed NVMe hardware-bridge auditor operating directly on an already-ingested
/// immutable [`LoaderImage<StaticPvh>`] (preserving its exact single `image_generation()`!).
pub fn audit_composed_nvme_bridge_for_image(
    image: &LoaderImage<StaticPvh>,
    spec: &ComposedNvmeBridgeSpec,
) -> Result<ComposedNvmeBridgeReceipt, BridgeAuditError> {
    let ComposedNvmeBridgeSpec {
        bridge_rx_range, os_step_vaddr, root_rx_range, ref admitted_nonroot_ranges,
        ref proven_body_ranges, allow_int3_trap_padding, pml4_vaddr, page_tables_range,
        gdt_idt_range, mmio_pt_pool_range, stack_guard_range, stack_range, os_world_vaddr,
        io_buf_vaddr, io_buf_len, bridge_state_range, ref runtime_dma_ranges, nvme_iosq_vaddr,
        nvme_iocq_vaddr, nvme_admin_queues_range, runtime_loop_entry_vaddr,
        state_off_nvme_bar0, state_off_nvme_db_stride,
    } = *spec;

    let (elf_e_entry, elf_notes) = verify_elf_entry_and_notes(image, bridge_rx_range.start, "bridge_rx_range.start")?;
    ensure_edge!(os_step_vaddr == root_rx_range.start, E_BRIDGE_INVALID_POLICY, os_step_vaddr, root_rx_range.start, "os_step_vaddr 0x{os_step_vaddr:x} must equal root_rx_range.start 0x{:x}", root_rx_range.start);
    ensure_at!(bridge_rx_range.contains_addr(runtime_loop_entry_vaddr), E_BRIDGE_INVALID_POLICY, runtime_loop_entry_vaddr, "runtime_loop_entry_vaddr 0x{runtime_loop_entry_vaddr:x} lies outside bridge_rx_range");

    let rx_layout = validate_rx_layout_and_coverage(image, &RxLayoutInput {
        bridge_rx_range, os_step_vaddr, root_rx_range,
        admitted_nonroot_ranges, proven_body_ranges, allow_int3_trap_padding, elf_notes: &elf_notes,
    })?;

    ensure_new!(io_buf_len >= MIN_IO_BUF_LEN, E_BRIDGE_INVALID_POLICY, "io_buf_len={io_buf_len} < {MIN_IO_BUF_LEN}");
    ensure_new!(pml4_vaddr % PAGE_SIZE == 0 && range_contains_span(page_tables_range, pml4_vaddr, PAGE_SIZE), E_BRIDGE_INVALID_POLICY, "pml4_vaddr must be 4 KiB-aligned and contained in page_tables_range");
    ensure_new!(mmio_pt_pool_range.start % PAGE_SIZE == 0 && mmio_pt_pool_range.len >= PAGE_SIZE && mmio_pt_pool_range.len % PAGE_SIZE == 0, E_BRIDGE_INVALID_POLICY, "mmio_pt_pool_range must be non-empty and 4 KiB-aligned");
    ensure_new!(
        stack_guard_range.start % PAGE_SIZE == 0 && stack_guard_range.len >= PAGE_SIZE
            && stack_guard_range.len % PAGE_SIZE == 0 && stack_guard_range.checked_end() == Some(stack_range.start),
        E_BRIDGE_INVALID_POLICY, "stack_guard_range must be 4 KiB-aligned and immediately below stack_range"
    );
    let stack_top = stack_range.checked_end().ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "stack_range end overflow"))?;
    ensure_new!(stack_range.len >= PAGE_SIZE && stack_top % 16 == 0, E_BRIDGE_INVALID_POLICY, "stack_range must be >= 4 KiB with 16-byte aligned stack_top");
    ensure_new!(
        range_end_checked(state_off_nvme_bar0, 8).is_some_and(|e| e <= bridge_state_range.len)
            && range_end_checked(state_off_nvme_db_stride, 8).is_some_and(|e| e <= bridge_state_range.len)
            && !spans_overlap(state_off_nvme_bar0, 8, state_off_nvme_db_stride, 8),
        E_BRIDGE_INVALID_POLICY, "state_off_nvme_bar0 and state_off_nvme_db_stride must be disjoint 8-byte slots inside bridge_state_range"
    );

    let mut all_regions = rx_layout.exec_mapped_spans;
    all_regions.extend([
        ("page_tables", page_tables_range.start, page_tables_range.len),
        ("gdt_idt", gdt_idt_range.start, gdt_idt_range.len),
        ("mmio_pt_pool", mmio_pt_pool_range.start, mmio_pt_pool_range.len),
        ("stack_guard", stack_guard_range.start, stack_guard_range.len),
        ("stack", stack_range.start, stack_range.len),
        ("os_world", os_world_vaddr, OS_WORLD_LEN),
        ("io_buf", io_buf_vaddr, io_buf_len),
        ("bridge_state", bridge_state_range.start, bridge_state_range.len),
        ("nvme_iosq", nvme_iosq_vaddr, NVME_QUEUE_PAGE_LEN),
        ("nvme_iocq", nvme_iocq_vaddr, NVME_QUEUE_PAGE_LEN),
        ("nvme_admin_queues", nvme_admin_queues_range.start, nvme_admin_queues_range.len),
    ]);
    for dma in runtime_dma_ranges {
        let _ = dma.to_half_open()?;
        all_regions.push(("runtime_dma", dma.start, dma.len));
    }
    for i in 0..all_regions.len() {
        for j in (i + 1)..all_regions.len() {
            let ((na, va, la), (nb, vb, lb)) = (all_regions[i], all_regions[j]);
            ensure_ranges_disjoint(va, la, vb, lb).map_err(|e| {
                BridgeAuditError::new(E_BRIDGE_OVERLAPPING_REGIONS, format!("memory region {na} [0x{va:x}..+0x{la:x}) overlaps {nb} [0x{vb:x}..+0x{lb:x}): {e:?}"))
            })?;
        }
    }

    // Phase 2: Derive PM32 boot prefix strictly from ELF `e_entry` through first `0xEA` far jump.
    let bridge_bytes = slice_for_rx_range(image, &rx_layout.bridge_rx)?;
    let bridge_start = rx_layout.bridge_rx.vaddr();
    let bridge_end = bridge_rx_range.checked_end().ok_or_else(|| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, "bridge_rx_range end overflow"))?;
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
        bail_at!(E_BRIDGE_BOOT_INVARIANT_VIOLATION, bridge_start, "PM32 boot prefix never executed 0xEA far jump into 64-bit long mode");
    };
    let mode64_start_off = off;
    ensure_new!(mode64_start_off > 0 && mode64_start_off < bridge_bytes.len(), E_BRIDGE_BOOT_INVARIANT_VIOLATION, "derived PM32 boot prefix leaves zero 64-bit bridge instructions");
    let derived_mode64_entry_vaddr = bridge_start + mode64_start_off as u64;
    ensure_edge!(
        fj_selector == 0x0008 && fj_target == derived_mode64_entry_vaddr,
        E_BRIDGE_BOOT_INVARIANT_VIOLATION, bridge_start, fj_target,
        "PM32 0xEA far jump targets 0x{fj_selector:04x}:0x{fj_target:x}, expected 0x0008:0x{derived_mode64_entry_vaddr:x}"
    );
    let derived_pm32_boot_range = VaddrRange::new(bridge_start, mode64_start_off as u64);

    while off < bridge_bytes.len() {
        let vaddr = bridge_start + off as u64;
        let insn = decode_detailed_insn(bridge_bytes, off, vaddr, DecodeMode::Mode64)?;
        insns.insert(vaddr, insn);
        off += insn.len;
    }
    ensure_at!(
        runtime_loop_entry_vaddr >= derived_mode64_entry_vaddr && insns.contains_key(&runtime_loop_entry_vaddr),
        E_BRIDGE_UNALIGNED_TARGET, runtime_loop_entry_vaddr,
        "runtime_loop_entry_vaddr 0x{runtime_loop_entry_vaddr:x} is not a decoded Mode64 instruction boundary"
    );

    let pm32_boot = audit_pm32_boot_prefix(&pm32_insns, spec)?;
    audit_static_wx_page_tables(image, pm32_boot.cr3_pml4_vaddr, spec)?;
    let derived_gdt_base_vaddr = audit_elf_gdt(image, pm32_boot.cr3_pml4_vaddr, page_tables_range, pm32_boot.gdtr_vaddr, gdt_idt_range)?;

    // Phase 3: Linear CFG closure over EVERY decoded bridge instruction.
    let cfg = build_bridge_cfg(&insns, &BridgeCfgConfig {
        bridge_start, mode64_start_vaddr: derived_mode64_entry_vaddr, bridge_end, os_step_vaddr,
        admitted_nonroot_ranges, forbid_sti_and_iretq: true, require_call_for_root: true,
        separate_internal_calls: true, far_jmp_err_code: E_BRIDGE_BOOT_INVARIANT_VIOLATION,
    })?;
    let (intra_succs, internal_call_targets, root_exit_insns) = (cfg.succs, cfg.internal_call_targets, cfg.root_exit_insns);

    let boot_prologue = audit_mode64_boot_prologue_and_idt(
        image, pm32_boot.cr3_pml4_vaddr, pm32_boot.saw_cld, &insns, &intra_succs, derived_mode64_entry_vaddr, spec,
    )?;
    ensure_new!(boot_prologue.saw_cld, E_BRIDGE_BOOT_INVARIANT_VIOLATION, "bridge boot must guarantee DF=0 (`cld`) along every path to runtime_loop_entry_vaddr");

    let (idt_top_nodes, idt_called_helpers) = audit_idt_handlers(
        &insns, &intra_succs, &internal_call_targets, &root_exit_insns, &boot_prologue.idt_handler_vaddrs,
    )?;

    // Phase 4: Boot-vs-runtime partitioning, strict one-way barrier, helper `ret` audit, MMIO mapper.
    let terminal_poweroff_nodes = compute_terminal_poweroff_nodes(&insns, &intra_succs, &internal_call_targets, &root_exit_insns);
    let boot_top_nodes = bfs_intra([derived_mode64_entry_vaddr], &intra_succs, Some(runtime_loop_entry_vaddr));
    let runtime_top_nodes = bfs_intra([runtime_loop_entry_vaddr], &intra_succs, None);
    let runtime_reachable_all = bfs_interproc([runtime_loop_entry_vaddr], &intra_succs, &internal_call_targets);

    for &pc in &runtime_reachable_all {
        ensure_edge!(
            pc == runtime_loop_entry_vaddr || !boot_top_nodes.contains(&pc) || terminal_poweroff_nodes.contains(&pc),
            E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME, pc, runtime_loop_entry_vaddr,
            "boot setup instruction 0x{pc:x} is reachable from runtime_loop_entry_vaddr 0x{runtime_loop_entry_vaddr:x}"
        );
        ensure_edge!(
            !is_privileged_boot_op(insns[&pc].op),
            E_BRIDGE_BOOT_REACHABLE_FROM_RUNTIME, pc, runtime_loop_entry_vaddr,
            "privileged boot instruction {:?} at 0x{pc:x} is reachable from runtime loop", insns[&pc].op
        );
        ensure_at!(
            !idt_top_nodes.contains(&pc) || terminal_poweroff_nodes.contains(&pc),
            E_BRIDGE_UNSAFE_HELPER_RET, pc,
            "runtime reaches non-poweroff IDT fault stub node 0x{pc:x}"
        );
    }

    let helper_entries: BTreeSet<u64> = internal_call_targets.values().copied().collect();
    let idt_only_nodes: BTreeSet<u64> = idt_top_nodes.difference(&terminal_poweroff_nodes).copied().collect();
    let mut top_level_nodes = boot_top_nodes.clone();
    top_level_nodes.extend(runtime_top_nodes.iter().copied());
    top_level_nodes.extend(idt_top_nodes.iter().copied());

    let helper_bodies = audit_internal_helpers(&HelperAuditCtx {
        insns: &insns, intra_succs: &intra_succs, internal_call_targets: &internal_call_targets,
        helper_entries: &helper_entries, idt_only_nodes: &idt_only_nodes,
        idt_handler_vaddrs: &boot_prologue.idt_handler_vaddrs,
        reserved_top_entries: [bridge_start, derived_mode64_entry_vaddr, runtime_loop_entry_vaddr],
        top_level_nodes: &top_level_nodes,
    })?;
    let boot_mmio_mapper_audited = audit_boot_mmio_mapper(&BootMmioAuditInput {
        insns: &insns, internal_call_targets: &internal_call_targets, helper_bodies: &helper_bodies,
        boot_top_nodes: &boot_top_nodes, runtime_reachable_all: &runtime_reachable_all,
        idt_called_helpers: &idt_called_helpers,
        mmio_pt_cursor_state_off: boot_prologue.mmio_pt_cursor_state_off, spec,
    })?;

    ensure_edge!(
        root_exit_insns.iter().any(|pc| runtime_reachable_all.contains(pc)),
        E_BRIDGE_ROOT_UNREACHABLE, runtime_loop_entry_vaddr, os_step_vaddr,
        "runtime_loop_entry_vaddr 0x{runtime_loop_entry_vaddr:x} cannot reach os_step_vaddr 0x{os_step_vaddr:x}"
    );

    let back_edge_roots = std::iter::once(runtime_loop_entry_vaddr)
        .chain(helper_bodies.keys().copied().filter(|h| runtime_reachable_all.contains(h)));
    let runtime_back_edges = compute_dfs_back_edges(back_edge_roots, &intra_succs);

    // Phase 5: Complete runtime abstract interpreter.
    let runtime_outcome = audit_runtime_semantics(&RuntimeAuditEnv {
        insns: &insns, back_edges: &runtime_back_edges, spec,
        runtime_entry_rbp: boot_prologue.runtime_entry_rbp,
    })?;

    // Phase 6: Mint sealed ComposedNvmeBridgeReceipt.
    let mut receipt = ComposedNvmeBridgeReceipt {
        image_blake3: image.image_blake3(),
        image_generation: image.image_generation(),
        elf_e_entry, derived_pm32_boot_range, derived_mode64_entry_vaddr,
        derived_cr3_pml4_vaddr: pm32_boot.cr3_pml4_vaddr,
        derived_gdtr_vaddr: pm32_boot.gdtr_vaddr, derived_gdt_base_vaddr,
        derived_idtr_vaddr: boot_prologue.idtr_vaddr,
        derived_idt_base_vaddr: boot_prologue.idt_base_vaddr,
        derived_idt_vector_count: boot_prologue.idt_handler_vaddrs.len(),
        derived_idt_handler_vaddrs: boot_prologue.idt_handler_vaddrs,
        boot_mmio_mapper_audited,
        boot_region_unreachable_from_runtime: true,
        runtime_loop_entry_vaddr, os_step_vaddr,
        bridge_rx_range: rx_layout.bridge_rx,
        decoded_bridge_insns: insns.len(),
        boot_insns: pm32_insns.len() + boot_top_nodes.len(),
        runtime_insns: runtime_reachable_all.len(),
        idt_handler_insns: idt_top_nodes.len(),
        verified_helper_count: helper_entries.len(),
        verified_submit_tx_count: runtime_outcome.verified_submit_tx_count,
        verified_poll_tx_count: runtime_outcome.verified_poll_tx_count,
        bridge_to_root_edges: root_exit_insns.len(),
        bridge_to_nonroot_subsystem_edges: 0,
        total_exec_mapped_bytes: rx_layout.total_exec_mapped_bytes,
        total_exec_memsz_bytes: rx_layout.total_exec_memsz_bytes,
        total_exec_filesz_bytes: rx_layout.total_exec_filesz_bytes,
        proven_body_bytes: rx_layout.proven_body_bytes,
        unverified_rx_bytes: rx_layout.unverified_rx_bytes,
        hardware_assumptions: canonical_composed_nvme_hardware_assumptions(),
        receipt_blake3: [0u8; 32],
        _sealed: (),
    };
    receipt.receipt_blake3 = receipt.compute_digest();
    Ok(receipt)
}

/// Strict Step 2 composed NVMe hardware-bridge auditor from raw ELF bytes.
pub fn audit_composed_nvme_bridge(
    elf_bytes: &[u8],
    spec: &ComposedNvmeBridgeSpec,
) -> Result<ComposedNvmeBridgeReceipt, BridgeAuditError> {
    let image = LoaderImage::<StaticPvh>::from_bytes(elf_bytes.to_vec(), 1)
        .map_err(|e| BridgeAuditError::new(E_BRIDGE_INVALID_POLICY, format!("failed to ingest StaticPvh ELF bytes: {e:?}")))?;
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

    #[test]
    fn w5_p2_1_call_rel32_crossing_2_pow_63_does_not_overflow() {
        // Wave-5 audit P2-1 regression: 0xE8 CALL rel32 at vaddr = 0x7fff_ffff_ffff_fff8 with
        // disp32 = +10 (next_vaddr = 0x7fff_ffff_ffff_fffd, target = 0x8000_0000_0000_0007)
        // crosses the 2^63 signed boundary and MUST NOT panic with i64 subtraction overflow.
        let vaddr: u64 = 0x7fff_ffff_ffff_fff8;
        let disp32: i32 = 10;
        let mut bytes = vec![0xE8u8];
        bytes.extend_from_slice(&disp32.to_le_bytes());
        let insn = decode_detailed_insn(&bytes, 0, vaddr, DecodeMode::Mode64)
            .expect("CALL rel32 crossing 2^63 must decode cleanly");
        assert_eq!(insn.len, 5);
        assert_eq!(insn.next_vaddr(), 0x7fff_ffff_ffff_fffd);
        assert_eq!(
            insn.control(),
            InsnControl::DirectCall {
                disp32: 10,
                target: 0x8000_0000_0000_0007,
            }
        );
    }
}
