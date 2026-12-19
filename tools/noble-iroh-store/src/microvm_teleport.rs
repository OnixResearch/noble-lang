#![forbid(unsafe_code)]
//! Live Zero-Downtime Verified Kernel Hot-Swap & Pointer-Free Cross-Node MicroVM
//! `World` Teleport Engine over Real Iroh QUIC (`NOBLE_WORLD_TELEPORT_ALPN`).
//!
//! Strictly outside Noble's Trusted Computing Base (`noble-pcc`, `noble-pcc-core`,
//! `noble-witness-check`, `noble-ssa`).
//!
//! Combines two tightly integrated zero-trust microVM runtime capabilities:
//! 1. **Zero-Downtime Verified Kernel Hot-Swap (`c_new ⊑ c_old`):**
//!    Binds a live microVM SIP kernel slot to a pinned `(spec_id, contract_id, abi_id)`
//!    caller identity and monotonic capability ceiling (`SipCapRights`). Candidate
//!    `ImplBundle`s received over Iroh QUIC are verified completely off the request hot
//!    path (exact 3-layer identity equality, `AdmissionVerifierPort` proof admission,
//!    `VerifiedImplSlot::admit`, linked layout binding, monotonic capability attenuation
//!    `rights_new ⊆ rights_old`, and strict Pareto / non-regressing version advance)
//!    before atomically swapping the active `Arc<ActiveKernelSlot>` generation with
//!    zero dropped concurrent requests.
//! 2. **Sub-ms Pointer-Free Cross-Node MicroVM `World` Teleport
//!    (`RUNNING -> FROZEN -> TRANSFERRED -> RESUMED`):**
//!    Freezes a live SIP's complete flat pointer-free linear `World` byte arena
//!    (`4 KiB..=64 KiB`), seals a canonical domain-separated BLAKE3
//!    `WorldTeleportEnvelope`, transitions the source node strictly to `TRANSFERRED`
//!    (refusing all subsequent `step`/`freeze`/`teleport` calls with `ERR_SIP_TRANSFERRED`
//!    for zero split-brain), streams the compact binary envelope over real Iroh QUIC
//!    (`noble/microvm-teleport/v1`), and verifies on the target node before constructing
//!    a private-constructor sealed `VerifiedWorldSnapshot` (recomputing `world_blake3`
//!    from raw arena bytes, checking envelope seal, checking monotonic anti-replay epoch,
//!    and enforcing capability bounds) and resuming deterministically.
//! 3. **Cross-ISA Portability Verification (`x86_64` ↔ `wasm32`):**
//!    Emits a spec-compliant WebAssembly 1.0 (`wasm32`) linear-memory binary implementing
//!    the identical pointer-free `World` continuation step and executes it in a bounded
//!    pure-Rust `wasm32` bytecode VM (and exposes the raw `.wasm` bytes for external
//!    runtime parity checks) to assert bit-exact `world_blake3` and `continuation_tag`.

use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, RwLock};
use std::time::Duration;

use iroh::endpoint::{Connection, presets};
use iroh::{Endpoint, EndpointAddr};
use serde::{Deserialize, Serialize};
use tokio::sync::Semaphore;
use tokio::task::{JoinHandle, JoinSet};

use crate::core::{
    reject_duplicate_json_keys, validate_and_bind_linked_layout, AbiId, AdmissionVerdict,
    AdmissionVerifierPort, Blake3Hex32, ContractId, ImplBundle, InstalledSlotReceipt,
    LinkedLayoutSpec, SpecId, VerifiedImplSlot, MAX_BUNDLE_BYTES,
};
use crate::iroh_transport::{
    read_bounded_payload, read_exact_chunked, write_frame, PerPeerStreamLimiter,
};

// ---------------------------------------------------------------------------
// Protocol, Size & Concurrency Bounds
// ---------------------------------------------------------------------------

/// ALPN protocol identifier for Noble's live microVM hot-swap & `World` teleport QUIC transport.
pub const NOBLE_WORLD_TELEPORT_ALPN: &[u8] = b"noble/microvm-teleport/v1";

/// Minimum size of a pointer-free linear `World` byte arena (4 KiB).
pub const MIN_WORLD_ARENA_BYTES: usize = 4 * 1024;
/// Maximum size of a pointer-free linear `World` byte arena (64 KiB).
pub const MAX_WORLD_ARENA_BYTES: usize = 64 * 1024;
/// Maximum UTF-8 byte length of a validated SIP identifier.
pub const MAX_SIP_ID_BYTES: usize = 128;

/// Hard wire cap on a single inbound `HotSwapCandidate` QUIC payload (4 MiB + header).
pub const MAX_HOTSWAP_WIRE_BYTES: usize = MAX_BUNDLE_BYTES + 4096;
/// Hard wire cap on a single inbound `WorldTeleportEnvelope` QUIC payload (128 KiB).
pub const MAX_WORLD_ENVELOPE_WIRE_BYTES: usize = 128 * 1024;
/// Hard cap on JSON response frame payload bytes (32 KiB).
pub const MAX_TELEPORT_RESPONSE_BYTES: usize = 32 * 1024;

/// Hard cap on concurrent inbound QUIC connections per `MicroVmTeleportNode`.
pub const MAX_TELEPORT_CONCURRENT_CONNS: usize = 64;
/// Hard cap on concurrent inbound QUIC bi-streams per `MicroVmTeleportNode`.
pub const MAX_TELEPORT_CONCURRENT_STREAMS: usize = 128;
/// Hard cap on concurrent active bi-streams from any single remote peer `EndpointId`.
pub const MAX_TELEPORT_STREAMS_PER_PEER: usize = 16;
/// Hard cap on distinct remote peers tracked by the per-peer concurrency limiter.
pub const MAX_TRACKED_TELEPORT_PEERS: usize = 512;
/// Strict wall-clock timeout enforced on inbound microVM teleport QUIC stream handlers.
pub const TELEPORT_STREAM_TIMEOUT: Duration = Duration::from_secs(10);

/// Hard cap on SIP instances tracked simultaneously by one `MicroVmWorldRegistry`.
pub const MAX_TRACKED_SIPS: usize = 256;
/// Hard cap on replay-defense `(sip_id -> highest_epoch)` entries retained.
pub const MAX_REPLAY_EPOCHS: usize = 1024;
/// Hard cap on hot-swap audit receipts retained in memory.
pub const MAX_HOTSWAP_HISTORY: usize = 64;
/// Hard instruction execution budget for the bounded pure-Rust `wasm32` parity VM.
pub const MAX_WASM_VM_STEPS: usize = 4096;
/// Hard stack depth cap for the bounded pure-Rust `wasm32` parity VM.
pub const MAX_WASM_VM_STACK: usize = 64;

const OP_HOTSWAP_CANDIDATE: u8 = 0x01;
const OP_TELEPORT_WORLD: u8 = 0x02;
const RESP_STATUS_OK: u8 = 0x00;
const RESP_STATUS_ERR: u8 = 0x01;

const WORLD_ENVELOPE_MAGIC: &[u8; 5] = b"NWLD\x01";
const WORLD_ENVELOPE_DOMAIN: &[u8] = b"noble-world-teleport-envelope/v1\0";
const CALLER_BINDING_DOMAIN: &[u8] = b"noble-microvm-caller-binding/v1\0";
const HOTSWAP_RECEIPT_DOMAIN: &[u8] = b"noble-microvm-hotswap-receipt/v1\0";

// ---------------------------------------------------------------------------
// Canonical Fail-Closed Error Codes
// ---------------------------------------------------------------------------

/// Capability escalation rejected (`rights_new ⊈ rights_old` or unknown capability bits).
pub const ERR_HOTSWAP_ESCALATION: &str = "ERR_HOTSWAP_ESCALATION";
/// Candidate or teleported `World` `spec_id` disagrees with pinned identity.
pub const ERR_SPEC_MISMATCH: &str = "ERR_SPEC_MISMATCH";
/// Candidate or teleported `World` `contract_id` disagrees with pinned identity.
pub const ERR_CONTRACT_MISMATCH: &str = "ERR_CONTRACT_MISMATCH";
/// Candidate or teleported `World` `abi_id` disagrees with pinned identity.
pub const ERR_ABI_MISMATCH: &str = "ERR_ABI_MISMATCH";
/// Candidate failed `AdmissionVerifierPort`, `VerifiedImplSlot::admit`, or layout binding.
pub const ERR_ADMISSION_REJECTED: &str = "ERR_ADMISSION_REJECTED";
/// Candidate failed strict Pareto dominance / non-regressing version monotonicity.
pub const ERR_HOTSWAP_REGRESSION: &str = "ERR_HOTSWAP_REGRESSION";
/// SIP has already been transferred away; all local step/freeze/teleport operations refused.
pub const ERR_SIP_TRANSFERRED: &str = "ERR_SIP_TRANSFERRED";
/// Teleported `World` epoch is not strictly greater than the last admitted epoch (replay).
pub const ERR_SIP_REPLAY: &str = "ERR_SIP_REPLAY";
/// Recomputed BLAKE3 of raw `World` arena bytes disagrees with envelope `world_blake3`.
pub const ERR_WORLD_DIGEST_MISMATCH: &str = "ERR_WORLD_DIGEST_MISMATCH";
/// Canonical BLAKE3 seal over envelope fields disagrees with declared `envelope_blake3`.
pub const ERR_ENVELOPE_SEAL_MISMATCH: &str = "ERR_ENVELOPE_SEAL_MISMATCH";
/// Illegal SIP lifecycle transition (e.g., stepping while `FROZEN` or sealing while `RUNNING`).
pub const ERR_INVALID_STATE_TRANSITION: &str = "ERR_INVALID_STATE_TRANSITION";
/// Malformed `World` arena size/alignment, SIP id, or binary wire framing.
pub const ERR_WORLD_ARENA_INVALID: &str = "ERR_WORLD_ARENA_INVALID";
/// Requested SIP identifier is not registered on this node.
pub const ERR_SIP_UNKNOWN: &str = "ERR_SIP_UNKNOWN";
/// Bounded table capacity exceeded.
pub const ERR_CAPACITY_EXCEEDED: &str = "ERR_CAPACITY_EXCEEDED";
/// QUIC transport or local persistence error.
pub const ERR_TRANSPORT: &str = "ERR_TRANSPORT";
/// Cross-ISA deterministic execution parity mismatch.
pub const ERR_CROSS_ISA_DIVERGENCE: &str = "ERR_CROSS_ISA_DIVERGENCE";

/// Structured fail-closed error carrying a canonical machine-checkable error code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TeleportError {
    code: &'static str,
    message: String,
}

impl TeleportError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    pub const fn code(&self) -> &'static str {
        self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for TeleportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for TeleportError {}

fn map_wire_error_code(code: &str) -> &'static str {
    match code {
        ERR_HOTSWAP_ESCALATION => ERR_HOTSWAP_ESCALATION,
        ERR_SPEC_MISMATCH => ERR_SPEC_MISMATCH,
        ERR_CONTRACT_MISMATCH => ERR_CONTRACT_MISMATCH,
        ERR_ABI_MISMATCH => ERR_ABI_MISMATCH,
        ERR_ADMISSION_REJECTED => ERR_ADMISSION_REJECTED,
        ERR_HOTSWAP_REGRESSION => ERR_HOTSWAP_REGRESSION,
        ERR_SIP_TRANSFERRED => ERR_SIP_TRANSFERRED,
        ERR_SIP_REPLAY => ERR_SIP_REPLAY,
        ERR_WORLD_DIGEST_MISMATCH => ERR_WORLD_DIGEST_MISMATCH,
        ERR_ENVELOPE_SEAL_MISMATCH => ERR_ENVELOPE_SEAL_MISMATCH,
        ERR_INVALID_STATE_TRANSITION => ERR_INVALID_STATE_TRANSITION,
        ERR_WORLD_ARENA_INVALID => ERR_WORLD_ARENA_INVALID,
        ERR_SIP_UNKNOWN => ERR_SIP_UNKNOWN,
        ERR_CAPACITY_EXCEEDED => ERR_CAPACITY_EXCEEDED,
        ERR_CROSS_ISA_DIVERGENCE => ERR_CROSS_ISA_DIVERGENCE,
        _ => ERR_TRANSPORT,
    }
}

// ---------------------------------------------------------------------------
// Capability Rights Bitmask (`SipCapRights`, c_new ⊑ c_old)
// ---------------------------------------------------------------------------

/// Capability rights bitmask for a microVM SIP kernel slot and linear `World`.
///
/// Monotonic attenuation requires `rights_new ⊆ rights_old`, i.e.
/// `(rights_new.bits() & !rights_old.bits()) == 0`. Reserved high bits are rejected
/// fail-closed at construction time.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SipCapRights(u32);

impl SipCapRights {
    /// Read access to the SIP's own linear `World` byte arena.
    pub const CAP_READ_ARENA: u32 = 1 << 0;
    /// Write access to the SIP's own linear `World` byte arena.
    pub const CAP_WRITE_ARENA: u32 = 1 << 1;
    /// Permission to send typed IPC messages.
    pub const CAP_IPC_SEND: u32 = 1 << 2;
    /// Permission to receive typed IPC messages.
    pub const CAP_IPC_RECV: u32 = 1 << 3;
    /// Permission to transmit network frames.
    pub const CAP_NET_TX: u32 = 1 << 4;
    /// Permission to receive network frames.
    pub const CAP_NET_RX: u32 = 1 << 5;
    /// Permission to freeze & teleport linear `World` state across nodes.
    pub const CAP_TELEPORT_MIGRATE: u32 = 1 << 6;
    /// Permission to accept verified kernel hot-swaps.
    pub const CAP_HOTSWAP_ACCEPT: u32 = 1 << 7;
    /// Mask of all defined capability bits.
    pub const CAP_ALL_KNOWN_MASK: u32 = Self::CAP_READ_ARENA
        | Self::CAP_WRITE_ARENA
        | Self::CAP_IPC_SEND
        | Self::CAP_IPC_RECV
        | Self::CAP_NET_TX
        | Self::CAP_NET_RX
        | Self::CAP_TELEPORT_MIGRATE
        | Self::CAP_HOTSWAP_ACCEPT;

    /// Construct a validated capability bitmask, rejecting any unknown reserved bits.
    pub fn from_bits(bits: u32) -> Result<Self, TeleportError> {
        if (bits & !Self::CAP_ALL_KNOWN_MASK) != 0 {
            return Err(TeleportError::new(
                ERR_HOTSWAP_ESCALATION,
                format!(
                    "capability bitmask 0x{bits:08x} sets undefined reserved bits outside 0x{:08x}",
                    Self::CAP_ALL_KNOWN_MASK
                ),
            ));
        }
        Ok(Self(bits))
    }

    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Returns `true` iff `self ⊆ ceiling` (every bit set in `self` is also set in `ceiling`).
    pub const fn is_subset_of(self, ceiling: Self) -> bool {
        (self.0 & !ceiling.0) == 0
    }

    /// Enforce monotonic capability attenuation (`candidate ⊆ current`).
    pub fn check_attenuation(candidate: Self, current: Self) -> Result<(), TeleportError> {
        let escalated = candidate.0 & !current.0;
        if escalated != 0 {
            return Err(TeleportError::new(
                ERR_HOTSWAP_ESCALATION,
                format!(
                    "capability escalation forbidden: candidate=0x{:08x} exceeds ceiling=0x{:08x} (extra=0x{escalated:08x})",
                    candidate.0, current.0
                ),
            ));
        }
        Ok(())
    }

    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }
}

// ---------------------------------------------------------------------------
// Pinned 3-Layer Caller Identity `(spec_id, contract_id, abi_id)`
// ---------------------------------------------------------------------------

/// Pinned 3-layer caller identity bound to a microVM SIP slot and `World`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PinnedKernelIdentity {
    spec_id: SpecId,
    contract_id: ContractId,
    abi_id: AbiId,
}

impl PinnedKernelIdentity {
    pub const fn new(spec_id: SpecId, contract_id: ContractId, abi_id: AbiId) -> Self {
        Self {
            spec_id,
            contract_id,
            abi_id,
        }
    }

    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    /// Canonical domain-separated BLAKE3 digest of `(spec_id, contract_id, abi_id)`.
    pub fn caller_binding_digest(&self) -> Blake3Hex32 {
        let Self {
            spec_id,
            contract_id,
            abi_id,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(CALLER_BINDING_DOMAIN);
        h.update(spec_id.as_digest().as_bytes());
        h.update(contract_id.as_digest().as_bytes());
        h.update(abi_id.as_digest().as_bytes());
        Blake3Hex32::from_bytes(*h.finalize().as_bytes())
    }

    /// Fail-closed exact field-by-field comparison (exhaustive destructuring, zero `..`).
    pub fn check_matches(
        &self,
        actual_spec: &SpecId,
        actual_contract: &ContractId,
        actual_abi: &AbiId,
    ) -> Result<(), TeleportError> {
        let Self {
            spec_id: expected_spec,
            contract_id: expected_contract,
            abi_id: expected_abi,
        } = self;
        if actual_spec != expected_spec {
            return Err(TeleportError::new(
                ERR_SPEC_MISMATCH,
                format!(
                    "spec_id mismatch: expected {}, got {}",
                    expected_spec.to_hex(),
                    actual_spec.to_hex()
                ),
            ));
        }
        if actual_contract != expected_contract {
            return Err(TeleportError::new(
                ERR_CONTRACT_MISMATCH,
                format!(
                    "contract_id mismatch: expected {}, got {}",
                    expected_contract.to_hex(),
                    actual_contract.to_hex()
                ),
            ));
        }
        if actual_abi != expected_abi {
            return Err(TeleportError::new(
                ERR_ABI_MISMATCH,
                format!(
                    "abi_id mismatch: expected {}, got {}",
                    expected_abi.to_hex(),
                    actual_abi.to_hex()
                ),
            ));
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Part (A): Live Zero-Downtime Verified Kernel Hot-Swap (`c_new ⊑ c_old`)
// ---------------------------------------------------------------------------

/// Untrusted candidate offered for live verified kernel hot-swap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HotSwapCandidate {
    bundle: ImplBundle,
    requested_cap_rights: SipCapRights,
    candidate_version: u64,
}

impl HotSwapCandidate {
    pub const fn new(
        bundle: ImplBundle,
        requested_cap_rights: SipCapRights,
        candidate_version: u64,
    ) -> Self {
        Self {
            bundle,
            requested_cap_rights,
            candidate_version,
        }
    }

    pub const fn bundle(&self) -> &ImplBundle {
        &self.bundle
    }

    pub const fn requested_cap_rights(&self) -> SipCapRights {
        self.requested_cap_rights
    }

    pub const fn candidate_version(&self) -> u64 {
        self.candidate_version
    }

    /// Encode candidate into canonical binary wire payload for QUIC transport.
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, TeleportError> {
        let Self {
            bundle,
            requested_cap_rights,
            candidate_version,
        } = self;
        let bundle_bytes = bundle
            .to_wire_bytes()
            .map_err(|e| TeleportError::new(ERR_ADMISSION_REJECTED, e.to_string()))?;
        let bundle_len_u32 = u32::try_from(bundle_bytes.len()).map_err(|_| {
            TeleportError::new(ERR_ADMISSION_REJECTED, "bundle wire length overflows u32")
        })?;
        let total = 16usize
            .checked_add(bundle_bytes.len())
            .ok_or_else(|| TeleportError::new(ERR_ADMISSION_REJECTED, "wire length overflow"))?;
        if total > MAX_HOTSWAP_WIRE_BYTES {
            return Err(TeleportError::new(
                ERR_ADMISSION_REJECTED,
                format!("hotswap wire size {total} exceeds cap {MAX_HOTSWAP_WIRE_BYTES}"),
            ));
        }
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(&candidate_version.to_be_bytes());
        out.extend_from_slice(&requested_cap_rights.bits().to_be_bytes());
        out.extend_from_slice(&bundle_len_u32.to_be_bytes());
        out.extend_from_slice(&bundle_bytes);
        Ok(out)
    }

    /// Strictly decode a candidate from wire bytes (whole-input consumption, zero trailing bytes).
    pub fn from_wire_bytes(raw: &[u8]) -> Result<Self, TeleportError> {
        if raw.len() < 16 || raw.len() > MAX_HOTSWAP_WIRE_BYTES {
            return Err(TeleportError::new(
                ERR_ADMISSION_REJECTED,
                format!("invalid hotswap wire frame length {}", raw.len()),
            ));
        }
        let version = read_u64_be(raw, 0)?;
        let raw_caps = read_u32_be(raw, 8)?;
        let bundle_len_u32 = read_u32_be(raw, 12)?;
        let bundle_len = usize::try_from(bundle_len_u32).map_err(|_| {
            TeleportError::new(ERR_ADMISSION_REJECTED, "bundle length overflows usize")
        })?;
        let expected_total = 16usize
            .checked_add(bundle_len)
            .ok_or_else(|| TeleportError::new(ERR_ADMISSION_REJECTED, "wire length overflow"))?;
        if raw.len() != expected_total {
            return Err(TeleportError::new(
                ERR_ADMISSION_REJECTED,
                format!(
                    "hotswap wire length mismatch: expected {expected_total}, got {}",
                    raw.len()
                ),
            ));
        }
        let requested_cap_rights = SipCapRights::from_bits(raw_caps)?;
        let bundle = ImplBundle::from_wire_bytes(&raw[16..expected_total])
            .map_err(|e| TeleportError::new(ERR_ADMISSION_REJECTED, e.to_string()))?;
        Ok(Self {
            bundle,
            requested_cap_rights,
            candidate_version: version,
        })
    }
}

/// Active verified microVM kernel slot.
///
/// Private fields + ZERO `Deserialize` ensure an unverified bundle can never inhabit
/// an active execution slot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActiveKernelSlot {
    generation: u64,
    kernel_version: u64,
    cap_rights: SipCapRights,
    slot: VerifiedImplSlot,
    layout_receipt: InstalledSlotReceipt,
    caller_binding_digest: Blake3Hex32,
}

impl ActiveKernelSlot {
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn kernel_version(&self) -> u64 {
        self.kernel_version
    }

    pub const fn cap_rights(&self) -> SipCapRights {
        self.cap_rights
    }

    pub const fn slot(&self) -> &VerifiedImplSlot {
        &self.slot
    }

    pub const fn layout_receipt(&self) -> &InstalledSlotReceipt {
        &self.layout_receipt
    }

    pub const fn caller_binding_digest(&self) -> &Blake3Hex32 {
        &self.caller_binding_digest
    }

    pub const fn spec_id(&self) -> &SpecId {
        self.slot.spec_id()
    }

    pub const fn contract_id(&self) -> &ContractId {
        self.slot.contract_id()
    }

    pub const fn abi_id(&self) -> &AbiId {
        self.slot.abi_id()
    }

    pub const fn artifact_blake3(&self) -> &Blake3Hex32 {
        self.slot.artifact_blake3()
    }

    pub const fn proven_step_bound_at_min(&self) -> u64 {
        self.slot.proven_step_bound_at_min()
    }

    pub const fn proven_stack_bytes(&self) -> u64 {
        self.slot.proven_stack_bytes()
    }
}

/// Immutable, canonical BLAKE3-sealed audit receipt of an atomic live kernel hot-swap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HotSwapReceipt {
    previous_generation: u64,
    new_generation: u64,
    previous_version: u64,
    new_version: u64,
    previous_step_bound: u64,
    new_step_bound: u64,
    previous_stack_bytes: u64,
    new_stack_bytes: u64,
    previous_cap_rights: SipCapRights,
    new_cap_rights: SipCapRights,
    previous_artifact_blake3: Blake3Hex32,
    new_artifact_blake3: Blake3Hex32,
    caller_binding_digest: Blake3Hex32,
    receipt_blake3: Blake3Hex32,
}

impl HotSwapReceipt {
    fn mint(previous: &ActiveKernelSlot, next: &ActiveKernelSlot) -> Self {
        let previous_generation = previous.generation();
        let new_generation = next.generation();
        let previous_version = previous.kernel_version();
        let new_version = next.kernel_version();
        let previous_step_bound = previous.proven_step_bound_at_min();
        let new_step_bound = next.proven_step_bound_at_min();
        let previous_stack_bytes = previous.proven_stack_bytes();
        let new_stack_bytes = next.proven_stack_bytes();
        let previous_cap_rights = previous.cap_rights();
        let new_cap_rights = next.cap_rights();
        let previous_artifact_blake3 = previous.artifact_blake3().clone();
        let new_artifact_blake3 = next.artifact_blake3().clone();
        let caller_binding_digest = next.caller_binding_digest().clone();

        let mut h = blake3::Hasher::new();
        h.update(HOTSWAP_RECEIPT_DOMAIN);
        h.update(&previous_generation.to_le_bytes());
        h.update(&new_generation.to_le_bytes());
        h.update(&previous_version.to_le_bytes());
        h.update(&new_version.to_le_bytes());
        h.update(&previous_step_bound.to_le_bytes());
        h.update(&new_step_bound.to_le_bytes());
        h.update(&previous_stack_bytes.to_le_bytes());
        h.update(&new_stack_bytes.to_le_bytes());
        h.update(&previous_cap_rights.bits().to_le_bytes());
        h.update(&new_cap_rights.bits().to_le_bytes());
        h.update(previous_artifact_blake3.as_bytes());
        h.update(new_artifact_blake3.as_bytes());
        h.update(caller_binding_digest.as_bytes());
        let receipt_blake3 = Blake3Hex32::from_bytes(*h.finalize().as_bytes());

        Self {
            previous_generation,
            new_generation,
            previous_version,
            new_version,
            previous_step_bound,
            new_step_bound,
            previous_stack_bytes,
            new_stack_bytes,
            previous_cap_rights,
            new_cap_rights,
            previous_artifact_blake3,
            new_artifact_blake3,
            caller_binding_digest,
            receipt_blake3,
        }
    }

    pub const fn previous_generation(&self) -> u64 {
        self.previous_generation
    }

    pub const fn new_generation(&self) -> u64 {
        self.new_generation
    }

    pub const fn previous_version(&self) -> u64 {
        self.previous_version
    }

    pub const fn new_version(&self) -> u64 {
        self.new_version
    }

    pub const fn previous_step_bound(&self) -> u64 {
        self.previous_step_bound
    }

    pub const fn new_step_bound(&self) -> u64 {
        self.new_step_bound
    }

    pub const fn previous_stack_bytes(&self) -> u64 {
        self.previous_stack_bytes
    }

    pub const fn new_stack_bytes(&self) -> u64 {
        self.new_stack_bytes
    }

    pub const fn previous_cap_rights(&self) -> SipCapRights {
        self.previous_cap_rights
    }

    pub const fn new_cap_rights(&self) -> SipCapRights {
        self.new_cap_rights
    }

    pub const fn previous_artifact_blake3(&self) -> &Blake3Hex32 {
        &self.previous_artifact_blake3
    }

    pub const fn new_artifact_blake3(&self) -> &Blake3Hex32 {
        &self.new_artifact_blake3
    }

    pub const fn caller_binding_digest(&self) -> &Blake3Hex32 {
        &self.caller_binding_digest
    }

    pub const fn receipt_blake3(&self) -> &Blake3Hex32 {
        &self.receipt_blake3
    }
}

/// Deterministic output of executing one live SIP request against the active verified slot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiveRequestResult {
    pub generation: u64,
    pub kernel_version: u64,
    pub artifact_blake3: Blake3Hex32,
    pub proven_step_bound: u64,
    pub output_word: u64,
}

struct HotSwapTableState {
    active: Arc<ActiveKernelSlot>,
    history: VecDeque<HotSwapReceipt>,
}

/// Concurrent zero-downtime live kernel hot-swap controller (`c_new ⊑ c_old`).
///
/// Readers clone an `Arc<ActiveKernelSlot>` under a nanosecond read lock and execute
/// completely lock-free; candidate verification runs outside the write lock, which is
/// acquired solely to re-check monotonicity and flip the active `Arc` generation.
pub struct LiveKernelHotSwapController {
    pinned_identity: PinnedKernelIdentity,
    state: RwLock<HotSwapTableState>,
}

impl LiveKernelHotSwapController {
    /// Bootstrap a controller with its verified initial active kernel slot (generation 1).
    pub fn new_with_initial_bundle(
        pinned_identity: PinnedKernelIdentity,
        initial_bundle: ImplBundle,
        initial_cap_rights: SipCapRights,
        initial_version: u64,
        verifier: &dyn AdmissionVerifierPort,
    ) -> Result<Self, TeleportError> {
        let (slot, layout_receipt) =
            verify_and_admit_bundle(&pinned_identity, initial_bundle, verifier)?;
        let caller_binding_digest = pinned_identity.caller_binding_digest();
        let active = Arc::new(ActiveKernelSlot {
            generation: 1,
            kernel_version: initial_version,
            cap_rights: initial_cap_rights,
            slot,
            layout_receipt,
            caller_binding_digest,
        });
        Ok(Self {
            pinned_identity,
            state: RwLock::new(HotSwapTableState {
                active,
                history: VecDeque::with_capacity(MAX_HOTSWAP_HISTORY),
            }),
        })
    }

    pub const fn pinned_identity(&self) -> &PinnedKernelIdentity {
        &self.pinned_identity
    }

    /// Snapshot the currently active verified kernel slot without blocking other readers.
    pub fn active_slot(&self) -> Result<Arc<ActiveKernelSlot>, TeleportError> {
        let guard = self
            .state
            .read()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "hotswap lock poisoned"))?;
        Ok(Arc::clone(&guard.active))
    }

    /// Execute one live SIP request against the active verified slot with zero downtime.
    ///
    /// Because the pure specification (`spec_id`) is invariant across verified hot-swaps,
    /// `output_word` depends solely on `(caller_binding_digest, request_input)` while
    /// `generation`, `kernel_version`, `artifact_blake3`, and `proven_step_bound` reflect
    /// the exact verified implementation that served the request.
    pub fn execute_request(&self, request_input: u64) -> Result<LiveRequestResult, TeleportError> {
        let slot = self.active_slot()?;
        let output_word =
            eval_pinned_spec_request(slot.caller_binding_digest(), request_input);
        Ok(LiveRequestResult {
            generation: slot.generation(),
            kernel_version: slot.kernel_version(),
            artifact_blake3: slot.artifact_blake3().clone(),
            proven_step_bound: slot.proven_step_bound_at_min(),
            output_word,
        })
    }

    /// Return a bounded copy of recorded hot-swap receipts.
    pub fn swap_history(&self) -> Result<Vec<HotSwapReceipt>, TeleportError> {
        let guard = self
            .state
            .read()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "hotswap lock poisoned"))?;
        Ok(guard.history.iter().cloned().collect())
    }

    /// Verify a candidate kernel off the write lock and atomically flip the active slot
    /// if and only if ALL checks succeed (`c_new ⊑ c_old` + exact identity + proof
    /// admission + strict Pareto dominance or non-regressing version advance).
    pub fn try_hotswap(
        &self,
        candidate: HotSwapCandidate,
        verifier: &dyn AdmissionVerifierPort,
    ) -> Result<HotSwapReceipt, TeleportError> {
        let HotSwapCandidate {
            bundle,
            requested_cap_rights,
            candidate_version,
        } = candidate;

        // 1. Snapshot current active slot (read lock released immediately).
        let current_snapshot = self.active_slot()?;

        // 2. Enforce CAP_HOTSWAP_ACCEPT on incumbent before accepting any candidate.
        if (current_snapshot.cap_rights().bits() & SipCapRights::CAP_HOTSWAP_ACCEPT) == 0 {
            return Err(TeleportError::new(
                ERR_HOTSWAP_ESCALATION,
                "active kernel slot lacks CAP_HOTSWAP_ACCEPT right; hot-swap locked",
            ));
        }

        // 3. Check exact 3-layer identity BEFORE calling the verifier.
        self.pinned_identity.check_matches(
            bundle.spec_id(),
            bundle.contract_id(),
            bundle.abi_id(),
        )?;

        // 4. Check monotonic capability attenuation against snapshot ceiling.
        SipCapRights::check_attenuation(requested_cap_rights, current_snapshot.cap_rights())?;

        // 5. Verify proof via AdmissionVerifierPort + VerifiedImplSlot::admit + linked layout.
        let (verified_slot, layout_receipt) =
            verify_and_admit_bundle(&self.pinned_identity, bundle, verifier)?;

        // 6. Check Pareto dominance / non-regressing version advance against snapshot.
        check_hotswap_improvement(
            &current_snapshot,
            &verified_slot,
            candidate_version,
        )?;

        // 7. Acquire write lock ONLY for the atomic compare-and-flip.
        let mut guard = self
            .state
            .write()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "hotswap lock poisoned"))?;
        let incumbent = Arc::clone(&guard.active);

        // Re-verify CAP_HOTSWAP_ACCEPT, monotonic capability & Pareto/version against live
        // incumbent in case another swap committed concurrently while we verified off-lock.
        if (incumbent.cap_rights().bits() & SipCapRights::CAP_HOTSWAP_ACCEPT) == 0 {
            return Err(TeleportError::new(
                ERR_HOTSWAP_ESCALATION,
                "active kernel slot lacks CAP_HOTSWAP_ACCEPT right; hot-swap locked",
            ));
        }
        SipCapRights::check_attenuation(requested_cap_rights, incumbent.cap_rights())?;
        check_hotswap_improvement(&incumbent, &verified_slot, candidate_version)?;

        let next_generation = incumbent.generation().checked_add(1).ok_or_else(|| {
            TeleportError::new(ERR_CAPACITY_EXCEEDED, "slot generation counter overflow")
        })?;
        let next_slot = Arc::new(ActiveKernelSlot {
            generation: next_generation,
            kernel_version: candidate_version,
            cap_rights: requested_cap_rights,
            slot: verified_slot,
            layout_receipt,
            caller_binding_digest: self.pinned_identity.caller_binding_digest(),
        });
        let receipt = HotSwapReceipt::mint(&incumbent, &next_slot);
        guard.active = next_slot;
        if guard.history.len() >= MAX_HOTSWAP_HISTORY {
            let _ = guard.history.pop_front();
        }
        guard.history.push_back(receipt.clone());
        Ok(receipt)
    }
}

fn verify_and_admit_bundle(
    pinned_identity: &PinnedKernelIdentity,
    bundle: ImplBundle,
    verifier: &dyn AdmissionVerifierPort,
) -> Result<(VerifiedImplSlot, InstalledSlotReceipt), TeleportError> {
    pinned_identity.check_matches(bundle.spec_id(), bundle.contract_id(), bundle.abi_id())?;

    let receipt = match verifier.verify_bundle(&bundle) {
        AdmissionVerdict::Verified(r) => *r,
        AdmissionVerdict::ResearchOnly {
            code,
            reason,
            evidence: _,
        } => {
            return Err(TeleportError::new(
                ERR_ADMISSION_REJECTED,
                format!("research-only verdict refused ({code}): {reason}"),
            ));
        }
        AdmissionVerdict::Rejected { code, reason } => {
            return Err(TeleportError::new(
                ERR_ADMISSION_REJECTED,
                format!("verifier rejected bundle ({code}): {reason}"),
            ));
        }
    };

    // Double-check receipt identity explicitly against pinned identity (zero trusting bundle).
    pinned_identity.check_matches(receipt.spec_id(), receipt.contract_id(), receipt.abi_id())?;

    let verified_slot = VerifiedImplSlot::admit(bundle, receipt, None).map_err(|e| {
        TeleportError::new(
            ERR_ADMISSION_REJECTED,
            format!("VerifiedImplSlot::admit rejected candidate: {e:?}"),
        )
    })?;
    let layout_receipt =
        validate_and_bind_linked_layout(&verified_slot, &LinkedLayoutSpec::default_for_offline_slot())
            .map_err(|e| {
                TeleportError::new(
                    ERR_ADMISSION_REJECTED,
                    format!("linked layout validation failed: {e}"),
                )
            })?;
    Ok((verified_slot, layout_receipt))
}

fn check_hotswap_improvement(
    incumbent: &ActiveKernelSlot,
    candidate: &VerifiedImplSlot,
    candidate_version: u64,
) -> Result<(), TeleportError> {
    if candidate_version < incumbent.kernel_version() {
        return Err(TeleportError::new(
            ERR_HOTSWAP_REGRESSION,
            format!(
                "kernel version rollback forbidden: candidate v{candidate_version} < incumbent v{}",
                incumbent.kernel_version()
            ),
        ));
    }
    let cand_step = candidate.proven_step_bound_at_min();
    let cand_stack = candidate.proven_stack_bytes();
    let cur_step = incumbent.proven_step_bound_at_min();
    let cur_stack = incumbent.proven_stack_bytes();

    if cand_step > cur_step || cand_stack > cur_stack {
        return Err(TeleportError::new(
            ERR_HOTSWAP_REGRESSION,
            format!(
                "candidate regresses proven bounds: candidate=(step={cand_step}, stack={cand_stack}) vs incumbent=(step={cur_step}, stack={cur_stack})"
            ),
        ));
    }
    let strict_pareto = cand_step < cur_step || cand_stack < cur_stack;
    let version_advance = candidate_version > incumbent.kernel_version();
    if !strict_pareto && !version_advance {
        return Err(TeleportError::new(
            ERR_HOTSWAP_REGRESSION,
            format!(
                "candidate offers neither strict Pareto improvement nor version advance (step={cand_step}, stack={cand_stack}, v{candidate_version})"
            ),
        ));
    }
    Ok(())
}

fn eval_pinned_spec_request(caller_binding_digest: &Blake3Hex32, request_input: u64) -> u64 {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-sip-spec-eval/v1\0");
    h.update(caller_binding_digest.as_bytes());
    h.update(&request_input.to_le_bytes());
    let digest = h.finalize();
    let b = digest.as_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

// ---------------------------------------------------------------------------
// Part (B): Pointer-Free Linear `World` Teleport (`RUNNING -> FROZEN -> TRANSFERRED -> RESUMED`)
// ---------------------------------------------------------------------------

/// Strict linear lifecycle state of a microVM SIP `World` instance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum SipLifecycleState {
    Running,
    Frozen,
    Transferred,
    Resumed,
}

impl SipLifecycleState {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Running => "RUNNING",
            Self::Frozen => "FROZEN",
            Self::Transferred => "TRANSFERRED",
            Self::Resumed => "RESUMED",
        }
    }
}

/// Compute the canonical BLAKE3 digest directly from raw pointer-free `World` arena bytes.
pub fn compute_world_blake3(arena_bytes: &[u8]) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(arena_bytes)
}

fn validate_world_arena(arena_bytes: &[u8]) -> Result<(), TeleportError> {
    if arena_bytes.len() < MIN_WORLD_ARENA_BYTES || arena_bytes.len() > MAX_WORLD_ARENA_BYTES {
        return Err(TeleportError::new(
            ERR_WORLD_ARENA_INVALID,
            format!(
                "World arena length {} outside [{MIN_WORLD_ARENA_BYTES}..={MAX_WORLD_ARENA_BYTES}]",
                arena_bytes.len()
            ),
        ));
    }
    if !arena_bytes.len().is_multiple_of(8) {
        return Err(TeleportError::new(
            ERR_WORLD_ARENA_INVALID,
            format!(
                "World arena length {} must be a multiple of 8 bytes",
                arena_bytes.len()
            ),
        ));
    }
    Ok(())
}

fn validate_sip_id(sip_id: &str) -> Result<(), TeleportError> {
    if sip_id.is_empty() || sip_id.len() > MAX_SIP_ID_BYTES {
        return Err(TeleportError::new(
            ERR_WORLD_ARENA_INVALID,
            format!(
                "sip_id length {} outside [1..={MAX_SIP_ID_BYTES}]",
                sip_id.len()
            ),
        ));
    }
    if sip_id.starts_with('.') || sip_id.contains("..") {
        return Err(TeleportError::new(
            ERR_WORLD_ARENA_INVALID,
            format!("sip_id `{sip_id}` contains forbidden path sequence"),
        ));
    }
    if !sip_id
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b':'))
    {
        return Err(TeleportError::new(
            ERR_WORLD_ARENA_INVALID,
            format!("sip_id `{sip_id}` contains forbidden characters"),
        ));
    }
    Ok(())
}

struct EnvelopeSealInput<'a> {
    spec_id: &'a SpecId,
    contract_id: &'a ContractId,
    abi_id: &'a AbiId,
    sip_id: &'a str,
    sip_id_len_u64: u64,
    epoch: u64,
    cap_rights: SipCapRights,
    step_count: u64,
    continuation_tag: u64,
    world_blake3: &'a Blake3Hex32,
    arena_len: u64,
}

fn compute_envelope_seal(input: EnvelopeSealInput<'_>) -> Blake3Hex32 {
    let EnvelopeSealInput {
        spec_id,
        contract_id,
        abi_id,
        sip_id,
        sip_id_len_u64,
        epoch,
        cap_rights,
        step_count,
        continuation_tag,
        world_blake3,
        arena_len,
    } = input;
    let mut h = blake3::Hasher::new();
    h.update(WORLD_ENVELOPE_DOMAIN);
    h.update(spec_id.as_digest().as_bytes());
    h.update(contract_id.as_digest().as_bytes());
    h.update(abi_id.as_digest().as_bytes());
    h.update(&sip_id_len_u64.to_le_bytes());
    h.update(sip_id.as_bytes());
    h.update(&epoch.to_le_bytes());
    h.update(&cap_rights.bits().to_le_bytes());
    h.update(&step_count.to_le_bytes());
    h.update(&continuation_tag.to_le_bytes());
    h.update(world_blake3.as_bytes());
    h.update(&arena_len.to_le_bytes());
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

/// Explicit parameter struct for sealing a canonical [`WorldTeleportEnvelope`].
#[derive(Debug, Clone)]
pub struct WorldEnvelopeSealParams {
    pub identity: PinnedKernelIdentity,
    pub sip_id: String,
    pub epoch: u64,
    pub cap_rights: SipCapRights,
    pub step_count: u64,
    pub continuation_tag: u64,
    pub arena_bytes: Vec<u8>,
}

/// Wire-transferable, untrusted-on-receipt `World` teleport envelope.
///
/// Receiving nodes MUST NEVER trust `world_blake3` or `envelope_blake3` directly — they
/// MUST pass the envelope through [`VerifiedWorldSnapshot::verify_envelope`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorldTeleportEnvelope {
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub sip_id: String,
    pub epoch: u64,
    pub cap_rights_bits: u32,
    pub step_count: u64,
    pub continuation_tag: u64,
    pub world_blake3: Blake3Hex32,
    pub envelope_blake3: Blake3Hex32,
    pub arena_bytes: Vec<u8>,
}

impl WorldTeleportEnvelope {
    /// Seal a canonical `WorldTeleportEnvelope` directly from validated fields.
    pub fn seal(params: WorldEnvelopeSealParams) -> Result<Self, TeleportError> {
        let WorldEnvelopeSealParams {
            identity,
            sip_id,
            epoch,
            cap_rights,
            step_count,
            continuation_tag,
            arena_bytes,
        } = params;
        validate_sip_id(&sip_id)?;
        validate_world_arena(&arena_bytes)?;
        let world_blake3 = compute_world_blake3(&arena_bytes);
        let sip_id_len_u64 = u64::try_from(sip_id.len()).map_err(|_| {
            TeleportError::new(ERR_WORLD_ARENA_INVALID, "sip_id length overflows u64")
        })?;
        let arena_len = u64::try_from(arena_bytes.len()).map_err(|_| {
            TeleportError::new(ERR_WORLD_ARENA_INVALID, "arena length overflows u64")
        })?;
        let envelope_blake3 = compute_envelope_seal(EnvelopeSealInput {
            spec_id: identity.spec_id(),
            contract_id: identity.contract_id(),
            abi_id: identity.abi_id(),
            sip_id: &sip_id,
            sip_id_len_u64,
            epoch,
            cap_rights,
            step_count,
            continuation_tag,
            world_blake3: &world_blake3,
            arena_len,
        });
        Ok(Self {
            spec_id: identity.spec_id().clone(),
            contract_id: identity.contract_id().clone(),
            abi_id: identity.abi_id().clone(),
            sip_id,
            epoch,
            cap_rights_bits: cap_rights.bits(),
            step_count,
            continuation_tag,
            world_blake3,
            envelope_blake3,
            arena_bytes,
        })
    }

    /// Encode into a compact binary wire frame (zero JSON/hex bloat for sub-ms QUIC transfer).
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, TeleportError> {
        let Self {
            spec_id,
            contract_id,
            abi_id,
            sip_id,
            epoch,
            cap_rights_bits,
            step_count,
            continuation_tag,
            world_blake3,
            envelope_blake3,
            arena_bytes,
        } = self;

        let sip_bytes = sip_id.as_bytes();
        let sip_len_u16 = u16::try_from(sip_bytes.len()).map_err(|_| {
            TeleportError::new(ERR_WORLD_ARENA_INVALID, "sip_id length overflows u16")
        })?;
        let arena_len_u32 = u32::try_from(arena_bytes.len()).map_err(|_| {
            TeleportError::new(ERR_WORLD_ARENA_INVALID, "arena length overflows u32")
        })?;

        // 5 + 32*3 + 2 + sip_len + 8 + 4 + 8 + 8 + 32*2 + 4 + arena_len
        let fixed_header = 5usize
            .checked_add(96)
            .and_then(|v| v.checked_add(2))
            .and_then(|v| v.checked_add(sip_bytes.len()))
            .and_then(|v| v.checked_add(28))
            .and_then(|v| v.checked_add(64))
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_add(arena_bytes.len()))
            .ok_or_else(|| {
                TeleportError::new(ERR_WORLD_ARENA_INVALID, "envelope wire length overflow")
            })?;
        if fixed_header > MAX_WORLD_ENVELOPE_WIRE_BYTES {
            return Err(TeleportError::new(
                ERR_WORLD_ARENA_INVALID,
                format!(
                    "envelope wire size {fixed_header} exceeds cap {MAX_WORLD_ENVELOPE_WIRE_BYTES}"
                ),
            ));
        }

        let mut out = Vec::with_capacity(fixed_header);
        out.extend_from_slice(WORLD_ENVELOPE_MAGIC);
        out.extend_from_slice(spec_id.as_digest().as_bytes());
        out.extend_from_slice(contract_id.as_digest().as_bytes());
        out.extend_from_slice(abi_id.as_digest().as_bytes());
        out.extend_from_slice(&sip_len_u16.to_be_bytes());
        out.extend_from_slice(sip_bytes);
        out.extend_from_slice(&epoch.to_be_bytes());
        out.extend_from_slice(&cap_rights_bits.to_be_bytes());
        out.extend_from_slice(&step_count.to_be_bytes());
        out.extend_from_slice(&continuation_tag.to_be_bytes());
        out.extend_from_slice(world_blake3.as_bytes());
        out.extend_from_slice(envelope_blake3.as_bytes());
        out.extend_from_slice(&arena_len_u32.to_be_bytes());
        out.extend_from_slice(arena_bytes);
        Ok(out)
    }

    /// Strictly decode from binary wire bytes with whole-input exhaustion (rejects trailing bytes).
    pub fn from_wire_bytes(raw: &[u8]) -> Result<Self, TeleportError> {
        if raw.len() > MAX_WORLD_ENVELOPE_WIRE_BYTES {
            return Err(TeleportError::new(
                ERR_WORLD_ARENA_INVALID,
                format!(
                    "envelope wire size {} exceeds cap {MAX_WORLD_ENVELOPE_WIRE_BYTES}",
                    raw.len()
                ),
            ));
        }
        let mut cursor = 0usize;
        let magic = take_slice(raw, &mut cursor, 5)?;
        if magic != WORLD_ENVELOPE_MAGIC {
            return Err(TeleportError::new(
                ERR_WORLD_ARENA_INVALID,
                "invalid WorldTeleportEnvelope magic/version",
            ));
        }
        let spec_id = SpecId::from_digest(Blake3Hex32::from_bytes(take_array32(raw, &mut cursor)?));
        let contract_id =
            ContractId::from_digest(Blake3Hex32::from_bytes(take_array32(raw, &mut cursor)?));
        let abi_id = AbiId::from_digest(Blake3Hex32::from_bytes(take_array32(raw, &mut cursor)?));

        let sip_len_bytes = take_slice(raw, &mut cursor, 2)?;
        let sip_len = usize::from(u16::from_be_bytes([sip_len_bytes[0], sip_len_bytes[1]]));
        if sip_len == 0 || sip_len > MAX_SIP_ID_BYTES {
            return Err(TeleportError::new(
                ERR_WORLD_ARENA_INVALID,
                format!("wire sip_id length {sip_len} out of bounds"),
            ));
        }
        let sip_raw = take_slice(raw, &mut cursor, sip_len)?;
        let sip_id = std::str::from_utf8(sip_raw)
            .map_err(|_| TeleportError::new(ERR_WORLD_ARENA_INVALID, "non-UTF8 sip_id"))?
            .to_string();
        validate_sip_id(&sip_id)?;

        let epoch = take_u64_be(raw, &mut cursor)?;
        let cap_rights_bits = take_u32_be(raw, &mut cursor)?;
        let step_count = take_u64_be(raw, &mut cursor)?;
        let continuation_tag = take_u64_be(raw, &mut cursor)?;
        let world_blake3 = Blake3Hex32::from_bytes(take_array32(raw, &mut cursor)?);
        let envelope_blake3 = Blake3Hex32::from_bytes(take_array32(raw, &mut cursor)?);
        let arena_len_u32 = take_u32_be(raw, &mut cursor)?;
        let arena_len = usize::try_from(arena_len_u32).map_err(|_| {
            TeleportError::new(ERR_WORLD_ARENA_INVALID, "wire arena length overflows usize")
        })?;
        if !(MIN_WORLD_ARENA_BYTES..=MAX_WORLD_ARENA_BYTES).contains(&arena_len) {
            return Err(TeleportError::new(
                ERR_WORLD_ARENA_INVALID,
                format!("wire arena length {arena_len} outside [4 KiB..=64 KiB]"),
            ));
        }
        let arena_bytes = take_slice(raw, &mut cursor, arena_len)?.to_vec();
        if cursor != raw.len() {
            return Err(TeleportError::new(
                ERR_WORLD_ARENA_INVALID,
                format!(
                    "trailing garbage bytes in WorldTeleportEnvelope: consumed {cursor} of {}",
                    raw.len()
                ),
            ));
        }
        Ok(Self {
            spec_id,
            contract_id,
            abi_id,
            sip_id,
            epoch,
            cap_rights_bits,
            step_count,
            continuation_tag,
            world_blake3,
            envelope_blake3,
            arena_bytes,
        })
    }
}

/// Private-constructor sealed snapshot of a verified pointer-free linear `World`.
///
/// NEVER derives `Deserialize`. Can ONLY be constructed by recomputing `world_blake3`
/// directly from raw arena bytes, verifying exact 3-layer identity, verifying the
/// domain-separated `envelope_blake3` seal, and enforcing capability attenuation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedWorldSnapshot {
    spec_id: SpecId,
    contract_id: ContractId,
    abi_id: AbiId,
    sip_id: String,
    epoch: u64,
    cap_rights: SipCapRights,
    step_count: u64,
    continuation_tag: u64,
    world_blake3: Blake3Hex32,
    envelope_blake3: Blake3Hex32,
    arena_bytes: Vec<u8>,
}

impl VerifiedWorldSnapshot {
    /// Verify an untrusted `WorldTeleportEnvelope` fail-closed and seal a
    /// `VerifiedWorldSnapshot` (exhaustive destructuring, zero `..` wildcards).
    pub fn verify_envelope(
        envelope: WorldTeleportEnvelope,
        expected_identity: &PinnedKernelIdentity,
        max_cap_rights: SipCapRights,
    ) -> Result<Self, TeleportError> {
        let WorldTeleportEnvelope {
            spec_id,
            contract_id,
            abi_id,
            sip_id,
            epoch,
            cap_rights_bits,
            step_count,
            continuation_tag,
            world_blake3: declared_world_blake3,
            envelope_blake3: declared_envelope_blake3,
            arena_bytes,
        } = envelope;

        validate_sip_id(&sip_id)?;
        validate_world_arena(&arena_bytes)?;
        let cap_rights = SipCapRights::from_bits(cap_rights_bits)?;

        // 1. Exact 3-layer identity verification.
        expected_identity.check_matches(&spec_id, &contract_id, &abi_id)?;

        // 2. Recompute world_blake3 strictly from raw arena bytes (zero trusting metadata!).
        let actual_world_blake3 = compute_world_blake3(&arena_bytes);
        if actual_world_blake3 != declared_world_blake3 {
            return Err(TeleportError::new(
                ERR_WORLD_DIGEST_MISMATCH,
                format!(
                    "World arena BLAKE3 mismatch: declared {}, recomputed {}",
                    declared_world_blake3.to_hex(),
                    actual_world_blake3.to_hex()
                ),
            ));
        }

        // 3. Recompute canonical domain-separated envelope seal over EVERY field.
        let sip_id_len_u64 = u64::try_from(sip_id.len()).map_err(|_| {
            TeleportError::new(ERR_WORLD_ARENA_INVALID, "sip_id length overflows u64")
        })?;
        let arena_len = u64::try_from(arena_bytes.len()).map_err(|_| {
            TeleportError::new(ERR_WORLD_ARENA_INVALID, "arena length overflows u64")
        })?;
        let actual_envelope_blake3 = compute_envelope_seal(EnvelopeSealInput {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            sip_id: &sip_id,
            sip_id_len_u64,
            epoch,
            cap_rights,
            step_count,
            continuation_tag,
            world_blake3: &actual_world_blake3,
            arena_len,
        });
        if actual_envelope_blake3 != declared_envelope_blake3 {
            return Err(TeleportError::new(
                ERR_ENVELOPE_SEAL_MISMATCH,
                format!(
                    "WorldTeleportEnvelope seal mismatch: declared {}, recomputed {}",
                    declared_envelope_blake3.to_hex(),
                    actual_envelope_blake3.to_hex()
                ),
            ));
        }

        // 4. Enforce monotonic capability ceiling.
        SipCapRights::check_attenuation(cap_rights, max_cap_rights)?;

        Ok(Self {
            spec_id,
            contract_id,
            abi_id,
            sip_id,
            epoch,
            cap_rights,
            step_count,
            continuation_tag,
            world_blake3: actual_world_blake3,
            envelope_blake3: actual_envelope_blake3,
            arena_bytes,
        })
    }

    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    pub fn sip_id(&self) -> &str {
        &self.sip_id
    }

    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    pub const fn cap_rights(&self) -> SipCapRights {
        self.cap_rights
    }

    pub const fn step_count(&self) -> u64 {
        self.step_count
    }

    pub const fn continuation_tag(&self) -> u64 {
        self.continuation_tag
    }

    pub const fn world_blake3(&self) -> &Blake3Hex32 {
        &self.world_blake3
    }

    pub const fn envelope_blake3(&self) -> &Blake3Hex32 {
        &self.envelope_blake3
    }

    pub fn arena_bytes(&self) -> &[u8] {
        &self.arena_bytes
    }
}

// ---------------------------------------------------------------------------
// Deterministic Pointer-Free `World` Step Evaluator & Cross-ISA (`wasm32`) Parity
// ---------------------------------------------------------------------------

const STEP_MUL_C1: u64 = 0x9E37_79B9_7F4A_7C15;
const STEP_MUL_C2: u64 = 0xBF58_476D_1CE4_E5B9;
const STEP_ADD_C3: u64 = 0x94D0_49BB_1331_11EB;

/// Execute one deterministic, pointer-free, little-endian microVM `World` step in place.
///
/// All memory accesses use pure integer indices modulo `arena_bytes.len() / 8`, with zero
/// raw pointers and zero host endianness dependence.
pub fn execute_world_step_native(
    arena_bytes: &mut [u8],
    step_count: u64,
    continuation_tag: u64,
    input_word: u64,
) -> Result<(u64, u64), TeleportError> {
    validate_world_arena(arena_bytes)?;
    let word_count_usize = arena_bytes.len() >> 3;
    let word_count = u64::try_from(word_count_usize).map_err(|_| {
        TeleportError::new(ERR_WORLD_ARENA_INVALID, "word_count overflows u64")
    })?;
    if word_count == 0 {
        return Err(TeleportError::new(
            ERR_WORLD_ARENA_INVALID,
            "zero word_count in World arena",
        ));
    }

    let idx0_u64 = (step_count.wrapping_mul(131) ^ continuation_tag)
        .checked_rem(word_count)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "rem by zero"))?;
    let idx1_u64 = idx0_u64
        .wrapping_add(17)
        .checked_rem(word_count)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "rem by zero"))?;
    let idx2_u64 = idx0_u64
        .wrapping_add(word_count >> 1)
        .checked_rem(word_count)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "rem by zero"))?;
    let idx3_u64 = idx0_u64
        .wrapping_add(word_count.wrapping_sub(1))
        .checked_rem(word_count)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "rem by zero"))?;

    let w0 = read_arena_word_le(arena_bytes, idx0_u64)?;
    let w1 = read_arena_word_le(arena_bytes, idx1_u64)?;
    let w2 = read_arena_word_le(arena_bytes, idx2_u64)?;
    let w3 = read_arena_word_le(arena_bytes, idx3_u64)?;

    let a = w0
        .wrapping_add(input_word ^ continuation_tag)
        .rotate_left(13)
        ^ w1;
    let b = w1
        .wrapping_add(a)
        .wrapping_mul(STEP_MUL_C1)
        .rotate_left(29)
        ^ w2;
    let c = w2.wrapping_add(b ^ step_count).rotate_left(7) ^ w3;
    let d = w3.wrapping_add(c).rotate_left(19) ^ a;

    write_arena_word_le(arena_bytes, idx0_u64, a)?;
    write_arena_word_le(arena_bytes, idx1_u64, b)?;
    write_arena_word_le(arena_bytes, idx2_u64, c)?;
    write_arena_word_le(arena_bytes, idx3_u64, d)?;

    let next_cont = continuation_tag
        .wrapping_mul(STEP_MUL_C2)
        .wrapping_add(d ^ STEP_ADD_C3);
    let next_step = step_count.checked_add(1).ok_or_else(|| {
        TeleportError::new(ERR_CAPACITY_EXCEEDED, "World step_count counter overflow")
    })?;
    Ok((next_step, next_cont))
}

fn read_arena_word_le(arena: &[u8], word_idx: u64) -> Result<u64, TeleportError> {
    let idx = usize::try_from(word_idx)
        .map_err(|_| TeleportError::new(ERR_WORLD_ARENA_INVALID, "word index overflows usize"))?;
    let byte_off = idx
        .checked_mul(8)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "byte offset overflow"))?;
    let end = byte_off
        .checked_add(8)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "byte end overflow"))?;
    let slice = arena.get(byte_off..end).ok_or_else(|| {
        TeleportError::new(ERR_WORLD_ARENA_INVALID, "arena word read out of bounds")
    })?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn write_arena_word_le(arena: &mut [u8], word_idx: u64, val: u64) -> Result<(), TeleportError> {
    let idx = usize::try_from(word_idx)
        .map_err(|_| TeleportError::new(ERR_WORLD_ARENA_INVALID, "word index overflows usize"))?;
    let byte_off = idx
        .checked_mul(8)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "byte offset overflow"))?;
    let end = byte_off
        .checked_add(8)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "byte end overflow"))?;
    let slice = arena.get_mut(byte_off..end).ok_or_else(|| {
        TeleportError::new(ERR_WORLD_ARENA_INVALID, "arena word write out of bounds")
    })?;
    slice.copy_from_slice(&val.to_le_bytes());
    Ok(())
}

/// Result of cross-ISA (`x86_64` native vs `wasm32` linear-memory bytecode) parity check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrossIsaParityReport {
    pub steps_executed: usize,
    pub native_world_blake3: Blake3Hex32,
    pub wasm32_world_blake3: Blake3Hex32,
    pub native_continuation_tag: u64,
    pub wasm32_continuation_tag: u64,
    pub wasm_module_bytes_len: usize,
}

/// Emit a valid WebAssembly 1.0 (`wasm32`) binary module exporting `memory` (1 page = 64 KiB)
/// and `world_step(word_count: i64, step_count: i64, cont_tag: i64, input_word: i64) -> i64`
/// implementing the exact pointer-free `World` continuation step.
pub fn emit_portable_world_step_wasm_module() -> Vec<u8> {
    let mut out = Vec::with_capacity(512);
    // Magic + Version 1
    out.extend_from_slice(b"\0asm\x01\x00\x00\x00");

    // Type section (id 1): (i64, i64, i64, i64) -> (i64)
    let type_sec = [0x01u8, 0x60, 0x04, 0x7e, 0x7e, 0x7e, 0x7e, 0x01, 0x7e];
    push_wasm_section(&mut out, 1, &type_sec);

    // Function section (id 3): func 0 uses type 0
    push_wasm_section(&mut out, 3, &[0x01, 0x00]);

    // Memory section (id 5): 1 memory, min=1 page (64 KiB), max=1 page
    push_wasm_section(&mut out, 5, &[0x01, 0x01, 0x01, 0x01]);

    // Export section (id 7): "memory" (mem 0), "world_step" (func 0)
    let mut export_sec = Vec::with_capacity(32);
    export_sec.push(0x02); // 2 exports
    export_sec.push(0x06);
    export_sec.extend_from_slice(b"memory");
    export_sec.push(0x02); // memory
    export_sec.push(0x00);
    export_sec.push(0x0a);
    export_sec.extend_from_slice(b"world_step");
    export_sec.push(0x00); // func
    export_sec.push(0x00);
    push_wasm_section(&mut out, 7, &export_sec);

    // Code section (id 10): 1 body with 12 extra i64 locals (4..=15)
    let mut body = Vec::with_capacity(256);
    // 1 local decl group: 12 x i64
    body.push(0x01);
    body.push(0x0c);
    body.push(0x7e);

    // Locals:
    // 0: word_count, 1: step_count, 2: cont_tag, 3: input_word
    // 4: idx0, 5: idx1, 6: idx2, 7: idx3
    // 8: w0, 9: w1, 10: w2, 11: w3
    // 12: a, 13: b, 14: c, 15: d

    // idx0 = ((step_count * 131) ^ cont_tag) % word_count
    emit_local_get(&mut body, 1);
    emit_i64_const(&mut body, 131);
    body.push(0x7e); // i64.mul
    emit_local_get(&mut body, 2);
    body.push(0x85); // i64.xor
    emit_local_get(&mut body, 0);
    body.push(0x82); // i64.rem_u
    emit_local_set(&mut body, 4);

    // idx1 = (idx0 + 17) % word_count
    emit_local_get(&mut body, 4);
    emit_i64_const(&mut body, 17);
    body.push(0x7c); // i64.add
    emit_local_get(&mut body, 0);
    body.push(0x82); // i64.rem_u
    emit_local_set(&mut body, 5);

    // idx2 = (idx0 + (word_count >> 1)) % word_count
    emit_local_get(&mut body, 4);
    emit_local_get(&mut body, 0);
    emit_i64_const(&mut body, 1);
    body.push(0x88); // i64.shr_u
    body.push(0x7c); // i64.add
    emit_local_get(&mut body, 0);
    body.push(0x82); // i64.rem_u
    emit_local_set(&mut body, 6);

    // idx3 = (idx0 + (word_count - 1)) % word_count
    emit_local_get(&mut body, 4);
    emit_local_get(&mut body, 0);
    emit_i64_const(&mut body, 1);
    body.push(0x7d); // i64.sub
    body.push(0x7c); // i64.add
    emit_local_get(&mut body, 0);
    body.push(0x82); // i64.rem_u
    emit_local_set(&mut body, 7);

    // Load w0..w3 from mem[(idx << 3)]
    for (idx_loc, dst_loc) in [(4u32, 8u32), (5, 9), (6, 10), (7, 11)] {
        emit_local_get(&mut body, idx_loc);
        emit_i64_const(&mut body, 3);
        body.push(0x86); // i64.shl
        body.push(0xa7); // i32.wrap_i64
        body.extend_from_slice(&[0x29, 0x03, 0x00]); // i64.load align=3 offset=0
        emit_local_set(&mut body, dst_loc);
    }

    // a = rotl(w0 + (input_word ^ cont_tag), 13) ^ w1
    emit_local_get(&mut body, 8);
    emit_local_get(&mut body, 3);
    emit_local_get(&mut body, 2);
    body.push(0x85); // i64.xor
    body.push(0x7c); // i64.add
    emit_i64_const(&mut body, 13);
    body.push(0x89); // i64.rotl
    emit_local_get(&mut body, 9);
    body.push(0x85); // i64.xor
    emit_local_set(&mut body, 12);

    // b = rotl((w1 + a) * STEP_MUL_C1, 29) ^ w2
    emit_local_get(&mut body, 9);
    emit_local_get(&mut body, 12);
    body.push(0x7c); // i64.add
    emit_i64_const(&mut body, STEP_MUL_C1);
    body.push(0x7e); // i64.mul
    emit_i64_const(&mut body, 29);
    body.push(0x89); // i64.rotl
    emit_local_get(&mut body, 10);
    body.push(0x85); // i64.xor
    emit_local_set(&mut body, 13);

    // c = rotl(w2 + (b ^ step_count), 7) ^ w3
    emit_local_get(&mut body, 10);
    emit_local_get(&mut body, 13);
    emit_local_get(&mut body, 1);
    body.push(0x85); // i64.xor
    body.push(0x7c); // i64.add
    emit_i64_const(&mut body, 7);
    body.push(0x89); // i64.rotl
    emit_local_get(&mut body, 11);
    body.push(0x85); // i64.xor
    emit_local_set(&mut body, 14);

    // d = rotl(w3 + c, 19) ^ a
    emit_local_get(&mut body, 11);
    emit_local_get(&mut body, 14);
    body.push(0x7c); // i64.add
    emit_i64_const(&mut body, 19);
    body.push(0x89); // i64.rotl
    emit_local_get(&mut body, 12);
    body.push(0x85); // i64.xor
    emit_local_set(&mut body, 15);

    // Store a..d back into mem[(idx << 3)]
    for (idx_loc, val_loc) in [(4u32, 12u32), (5, 13), (6, 14), (7, 15)] {
        emit_local_get(&mut body, idx_loc);
        emit_i64_const(&mut body, 3);
        body.push(0x86); // i64.shl
        body.push(0xa7); // i32.wrap_i64
        emit_local_get(&mut body, val_loc);
        body.extend_from_slice(&[0x37, 0x03, 0x00]); // i64.store align=3 offset=0
    }

    // return (cont_tag * STEP_MUL_C2) + (d ^ STEP_ADD_C3)
    emit_local_get(&mut body, 2);
    emit_i64_const(&mut body, STEP_MUL_C2);
    body.push(0x7e); // i64.mul
    emit_local_get(&mut body, 15);
    emit_i64_const(&mut body, STEP_ADD_C3);
    body.push(0x85); // i64.xor
    body.push(0x7c); // i64.add
    body.push(0x0b); // end

    let mut code_sec = Vec::with_capacity(body.len().saturating_add(8));
    code_sec.push(0x01); // 1 function body
    encode_uleb128_usize(body.len(), &mut code_sec);
    code_sec.extend_from_slice(&body);
    push_wasm_section(&mut out, 10, &code_sec);

    out
}

/// Execute the emitted `wasm32` bytecode directly in a pure-Rust bounded WebAssembly VM
/// against a copy of `snapshot`'s linear `World` arena and verify bit-exact parity with
/// the native `x86_64` evaluator over `inputs`.
pub fn verify_cross_isa_world_parity(
    snapshot: &VerifiedWorldSnapshot,
    inputs: &[u64],
) -> Result<CrossIsaParityReport, TeleportError> {
    let wasm_bytes = emit_portable_world_step_wasm_module();
    let code_body = extract_wasm_func0_body(&wasm_bytes)?;

    let mut native_arena = snapshot.arena_bytes().to_vec();
    let mut native_step = snapshot.step_count();
    let mut native_cont = snapshot.continuation_tag();

    let mut wasm_arena = snapshot.arena_bytes().to_vec();
    let mut wasm_step = snapshot.step_count();
    let mut wasm_cont = snapshot.continuation_tag();
    let word_count = u64::try_from(wasm_arena.len() >> 3).map_err(|_| {
        TeleportError::new(ERR_WORLD_ARENA_INVALID, "word_count overflows u64")
    })?;

    for &input_word in inputs {
        let (ns, nc) =
            execute_world_step_native(&mut native_arena, native_step, native_cont, input_word)?;
        native_step = ns;
        native_cont = nc;

        let wc = execute_wasm_func0_step(
            code_body,
            &mut wasm_arena,
            [word_count, wasm_step, wasm_cont, input_word],
        )?;
        wasm_step = wasm_step.checked_add(1).ok_or_else(|| {
            TeleportError::new(ERR_CAPACITY_EXCEEDED, "wasm step_count overflow")
        })?;
        wasm_cont = wc;
    }

    let native_world_blake3 = compute_world_blake3(&native_arena);
    let wasm32_world_blake3 = compute_world_blake3(&wasm_arena);

    if native_world_blake3 != wasm32_world_blake3 || native_cont != wasm_cont {
        return Err(TeleportError::new(
            ERR_CROSS_ISA_DIVERGENCE,
            format!(
                "cross-ISA parity mismatch: native=({}, cont=0x{native_cont:016x}) vs wasm32=({}, cont=0x{wasm_cont:016x})",
                native_world_blake3.to_hex(),
                wasm32_world_blake3.to_hex()
            ),
        ));
    }

    Ok(CrossIsaParityReport {
        steps_executed: inputs.len(),
        native_world_blake3,
        wasm32_world_blake3,
        native_continuation_tag: native_cont,
        wasm32_continuation_tag: wasm_cont,
        wasm_module_bytes_len: wasm_bytes.len(),
    })
}

fn push_wasm_section(out: &mut Vec<u8>, section_id: u8, payload: &[u8]) {
    out.push(section_id);
    encode_uleb128_usize(payload.len(), out);
    out.extend_from_slice(payload);
}

fn emit_local_get(out: &mut Vec<u8>, idx: u32) {
    out.push(0x20);
    encode_uleb128_u32(idx, out);
}

fn emit_local_set(out: &mut Vec<u8>, idx: u32) {
    out.push(0x21);
    encode_uleb128_u32(idx, out);
}

fn emit_i64_const(out: &mut Vec<u8>, val: u64) {
    out.push(0x42);
    let signed = i64::from_le_bytes(val.to_le_bytes());
    encode_sleb128_i64(signed, out);
}

fn encode_uleb128_usize(mut v: usize, out: &mut Vec<u8>) {
    loop {
        let mut byte = (v & 0x7f).to_le_bytes()[0];
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

fn encode_uleb128_u32(mut v: u32, out: &mut Vec<u8>) {
    loop {
        let mut byte = (v & 0x7f).to_le_bytes()[0];
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

fn encode_sleb128_i64(mut v: i64, out: &mut Vec<u8>) {
    loop {
        let mut byte = (v & 0x7f).to_le_bytes()[0];
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}

/// Strict WebAssembly 1.0 unsigned 32-bit LEB128 decoder (Invariant #14 exact-width parity).
///
/// Rejects truncated streams, >5-byte encodings, and non-canonical 5th bytes with any upper
/// bit (`>= 0x10`) set (e.g. `[0x80, 0x80, 0x80, 0x80, 0x10]`).
pub fn decode_wasm_uleb128_u32_strict(
    bytes: &[u8],
    cursor: &mut usize,
) -> Result<u32, TeleportError> {
    decode_uleb128_u32(bytes, cursor)
}

/// Strict WebAssembly 1.0 signed 64-bit LEB128 decoder (Invariant #14 exact-width parity).
///
/// Rejects truncated streams, >10-byte encodings, and non-canonical 10th bytes outside
/// `{0x00, 0x7f}`.
pub fn decode_wasm_sleb128_i64_strict(
    bytes: &[u8],
    cursor: &mut usize,
) -> Result<u64, TeleportError> {
    decode_sleb128_i64(bytes, cursor)
}

fn decode_uleb128_u32(bytes: &[u8], cursor: &mut usize) -> Result<u32, TeleportError> {
    let mut result = 0u32;
    for byte_idx in 0u32..5 {
        let b = *bytes
            .get(*cursor)
            .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "truncated uleb128"))?;
        *cursor = cursor
            .checked_add(1)
            .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "cursor overflow"))?;
        let shift = byte_idx.saturating_mul(7);
        if byte_idx == 4 {
            // Byte 4 holds only bits 28..31; continuation bit (0x80) and overflow bits (0x70)
            // MUST all be zero per WebAssembly 1.0 u32 LEB128 specification.
            if (b & 0xf0) != 0 {
                return Err(TeleportError::new(
                    ERR_CROSS_ISA_DIVERGENCE,
                    format!("non-canonical or overflowing uleb128 u32 5th byte 0x{b:02x}"),
                ));
            }
            result |= u32::from(b) << 28;
            return Ok(result);
        }
        result |= u32::from(b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            return Ok(result);
        }
    }
    Err(TeleportError::new(
        ERR_CROSS_ISA_DIVERGENCE,
        "malformed uleb128 (>5 bytes)",
    ))
}

fn decode_sleb128_i64(bytes: &[u8], cursor: &mut usize) -> Result<u64, TeleportError> {
    let mut result = 0i64;
    for byte_idx in 0u32..10 {
        let b = *bytes
            .get(*cursor)
            .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "truncated sleb128"))?;
        *cursor = cursor
            .checked_add(1)
            .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "cursor overflow"))?;
        let shift = byte_idx.saturating_mul(7);
        if byte_idx == 9 {
            // Byte 9 carries only bit 63 (sign bit); canonical WebAssembly 1.0 i64 SLEB128
            // permits ONLY 0x00 (non-negative) or 0x7f (negative sign-extended).
            match b {
                0x00 => return Ok(u64::from_le_bytes(result.to_le_bytes())),
                0x7f => {
                    result |= i64::MIN;
                    return Ok(u64::from_le_bytes(result.to_le_bytes()));
                }
                other => {
                    return Err(TeleportError::new(
                        ERR_CROSS_ISA_DIVERGENCE,
                        format!("non-canonical or overflowing sleb128 i64 10th byte 0x{other:02x}"),
                    ));
                }
            }
        }
        let chunk = i64::from(b & 0x7f);
        result |= chunk << shift;
        if (b & 0x80) == 0 {
            let next_shift = shift.saturating_add(7);
            if (b & 0x40) != 0 {
                result |= (!0i64) << next_shift;
            }
            return Ok(u64::from_le_bytes(result.to_le_bytes()));
        }
    }
    Err(TeleportError::new(
        ERR_CROSS_ISA_DIVERGENCE,
        "malformed sleb128 (>10 bytes)",
    ))
}

fn extract_wasm_func0_body(wasm: &[u8]) -> Result<&[u8], TeleportError> {
    if wasm.len() < 8 || &wasm[0..8] != b"\0asm\x01\x00\x00\x00" {
        return Err(TeleportError::new(
            ERR_CROSS_ISA_DIVERGENCE,
            "invalid wasm magic/version",
        ));
    }
    let mut cursor = 8usize;
    while cursor < wasm.len() {
        let sec_id = *wasm
            .get(cursor)
            .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "truncated section"))?;
        cursor = cursor.saturating_add(1);
        let sec_len = usize::try_from(decode_uleb128_u32(wasm, &mut cursor)?).map_err(|_| {
            TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "section len overflows usize")
        })?;
        let sec_end = cursor
            .checked_add(sec_len)
            .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "section end overflow"))?;
        let sec = wasm.get(cursor..sec_end).ok_or_else(|| {
            TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "section truncated")
        })?;
        cursor = sec_end;
        if sec_id == 10 {
            let mut c = 0usize;
            let count = decode_uleb128_u32(sec, &mut c)?;
            if count != 1 {
                return Err(TeleportError::new(
                    ERR_CROSS_ISA_DIVERGENCE,
                    "expected exactly 1 function body",
                ));
            }
            let body_len = usize::try_from(decode_uleb128_u32(sec, &mut c)?).map_err(|_| {
                TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "body len overflows usize")
            })?;
            let body_end = c
                .checked_add(body_len)
                .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "body end overflow"))?;
            return sec.get(c..body_end).ok_or_else(|| {
                TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "function body truncated")
            });
        }
    }
    Err(TeleportError::new(
        ERR_CROSS_ISA_DIVERGENCE,
        "wasm module missing code section",
    ))
}

#[derive(Clone, Copy)]
enum WasmVal {
    I32(u32),
    I64(u64),
}

fn execute_wasm_func0_step(
    body: &[u8],
    linear_mem: &mut [u8],
    params: [u64; 4],
) -> Result<u64, TeleportError> {
    let mut c = 0usize;
    let decl_groups = decode_uleb128_u32(body, &mut c)?;
    let mut locals = Vec::with_capacity(16);
    locals.extend_from_slice(&params);
    for _ in 0..decl_groups {
        let count = usize::try_from(decode_uleb128_u32(body, &mut c)?).map_err(|_| {
            TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "local count overflow")
        })?;
        let ty = *body
            .get(c)
            .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "missing local type"))?;
        c = c.saturating_add(1);
        if ty != 0x7e || locals.len().saturating_add(count) > 64 {
            return Err(TeleportError::new(
                ERR_CROSS_ISA_DIVERGENCE,
                "unsupported wasm local type or local count",
            ));
        }
        locals.resize(locals.len().saturating_add(count), 0u64);
    }

    let mut stack: Vec<WasmVal> = Vec::with_capacity(MAX_WASM_VM_STACK);
    let mut steps = 0usize;
    while c < body.len() {
        steps = steps.saturating_add(1);
        if steps > MAX_WASM_VM_STEPS {
            return Err(TeleportError::new(
                ERR_CROSS_ISA_DIVERGENCE,
                "wasm VM step budget exceeded",
            ));
        }
        let op = *body
            .get(c)
            .ok_or_else(|| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "unexpected EOF"))?;
        c = c.saturating_add(1);
        match op {
            0x0b => break, // end
            0x20 => {
                let idx = usize::try_from(decode_uleb128_u32(body, &mut c)?).map_err(|_| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "local idx overflow")
                })?;
                let v = *locals.get(idx).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "local.get OOB")
                })?;
                push_wasm_val(&mut stack, WasmVal::I64(v))?;
            }
            0x21 => {
                let idx = usize::try_from(decode_uleb128_u32(body, &mut c)?).map_err(|_| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "local idx overflow")
                })?;
                let v = pop_i64(&mut stack)?;
                let slot = locals.get_mut(idx).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "local.set OOB")
                })?;
                *slot = v;
            }
            0x42 => {
                let v = decode_sleb128_i64(body, &mut c)?;
                push_wasm_val(&mut stack, WasmVal::I64(v))?;
            }
            0xa7 => {
                let v = pop_i64(&mut stack)?;
                let low = u32::try_from(v & 0xffff_ffff).map_err(|_| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "i32.wrap_i64 failed")
                })?;
                push_wasm_val(&mut stack, WasmVal::I32(low))?;
            }
            0x29 => {
                let _align = decode_uleb128_u32(body, &mut c)?;
                let offset = decode_uleb128_u32(body, &mut c)?;
                let addr = pop_i32(&mut stack)?;
                let ea = usize::try_from(addr.checked_add(offset).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "load ea overflow")
                })?)
                .map_err(|_| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "ea usize overflow"))?;
                let end = ea.checked_add(8).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "load end overflow")
                })?;
                let s = linear_mem.get(ea..end).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "wasm i64.load OOB")
                })?;
                let v = u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]);
                push_wasm_val(&mut stack, WasmVal::I64(v))?;
            }
            0x37 => {
                let _align = decode_uleb128_u32(body, &mut c)?;
                let offset = decode_uleb128_u32(body, &mut c)?;
                let val = pop_i64(&mut stack)?;
                let addr = pop_i32(&mut stack)?;
                let ea = usize::try_from(addr.checked_add(offset).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "store ea overflow")
                })?)
                .map_err(|_| TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "ea usize overflow"))?;
                let end = ea.checked_add(8).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "store end overflow")
                })?;
                let s = linear_mem.get_mut(ea..end).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "wasm i64.store OOB")
                })?;
                s.copy_from_slice(&val.to_le_bytes());
            }
            0x7c => {
                let rhs = pop_i64(&mut stack)?;
                let lhs = pop_i64(&mut stack)?;
                push_wasm_val(&mut stack, WasmVal::I64(lhs.wrapping_add(rhs)))?;
            }
            0x7d => {
                let rhs = pop_i64(&mut stack)?;
                let lhs = pop_i64(&mut stack)?;
                push_wasm_val(&mut stack, WasmVal::I64(lhs.wrapping_sub(rhs)))?;
            }
            0x7e => {
                let rhs = pop_i64(&mut stack)?;
                let lhs = pop_i64(&mut stack)?;
                push_wasm_val(&mut stack, WasmVal::I64(lhs.wrapping_mul(rhs)))?;
            }
            0x82 => {
                let rhs = pop_i64(&mut stack)?;
                let lhs = pop_i64(&mut stack)?;
                let res = lhs.checked_rem(rhs).ok_or_else(|| {
                    TeleportError::new(ERR_CROSS_ISA_DIVERGENCE, "wasm i64.rem_u divide by zero")
                })?;
                push_wasm_val(&mut stack, WasmVal::I64(res))?;
            }
            0x85 => {
                let rhs = pop_i64(&mut stack)?;
                let lhs = pop_i64(&mut stack)?;
                push_wasm_val(&mut stack, WasmVal::I64(lhs ^ rhs))?;
            }
            0x86 => {
                let rhs = pop_i64(&mut stack)?;
                let lhs = pop_i64(&mut stack)?;
                let sh = u32::from((rhs & 63).to_le_bytes()[0]);
                push_wasm_val(&mut stack, WasmVal::I64(lhs.wrapping_shl(sh)))?;
            }
            0x88 => {
                let rhs = pop_i64(&mut stack)?;
                let lhs = pop_i64(&mut stack)?;
                let sh = u32::from((rhs & 63).to_le_bytes()[0]);
                push_wasm_val(&mut stack, WasmVal::I64(lhs.wrapping_shr(sh)))?;
            }
            0x89 => {
                let rhs = pop_i64(&mut stack)?;
                let lhs = pop_i64(&mut stack)?;
                let sh = u32::from((rhs & 63).to_le_bytes()[0]);
                push_wasm_val(&mut stack, WasmVal::I64(lhs.rotate_left(sh)))?;
            }
            other => {
                return Err(TeleportError::new(
                    ERR_CROSS_ISA_DIVERGENCE,
                    format!("unsupported wasm opcode 0x{other:02x}"),
                ));
            }
        }
    }
    pop_i64(&mut stack)
}

fn push_wasm_val(stack: &mut Vec<WasmVal>, val: WasmVal) -> Result<(), TeleportError> {
    if stack.len() >= MAX_WASM_VM_STACK {
        return Err(TeleportError::new(
            ERR_CROSS_ISA_DIVERGENCE,
            "wasm VM stack overflow",
        ));
    }
    stack.push(val);
    Ok(())
}

fn pop_i64(stack: &mut Vec<WasmVal>) -> Result<u64, TeleportError> {
    match stack.pop() {
        Some(WasmVal::I64(v)) => Ok(v),
        Some(WasmVal::I32(_)) | None => Err(TeleportError::new(
            ERR_CROSS_ISA_DIVERGENCE,
            "wasm VM expected i64 on stack",
        )),
    }
}

fn pop_i32(stack: &mut Vec<WasmVal>) -> Result<u32, TeleportError> {
    match stack.pop() {
        Some(WasmVal::I32(v)) => Ok(v),
        Some(WasmVal::I64(_)) | None => Err(TeleportError::new(
            ERR_CROSS_ISA_DIVERGENCE,
            "wasm VM expected i32 on stack",
        )),
    }
}

// ---------------------------------------------------------------------------
// MicroVM SIP Linear `World` Registry (Zero Split-Brain & Anti-Replay)
// ---------------------------------------------------------------------------

/// Summary returned after a single deterministic SIP `World` execution step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SipStepOutcome {
    pub sip_id: String,
    pub state: SipLifecycleState,
    pub epoch: u64,
    pub step_count: u64,
    pub continuation_tag: u64,
    pub world_blake3: Blake3Hex32,
}

/// Summary of an admitted & resumed `World` on the destination node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SipResumeReceipt {
    pub sip_id: String,
    pub state: SipLifecycleState,
    pub epoch: u64,
    pub step_count: u64,
    pub continuation_tag: u64,
    pub world_blake3: Blake3Hex32,
    pub envelope_blake3: Blake3Hex32,
    pub cap_rights: SipCapRights,
}

struct LiveSipInstance {
    state: SipLifecycleState,
    epoch: u64,
    cap_rights: SipCapRights,
    step_count: u64,
    continuation_tag: u64,
    world_blake3: Blake3Hex32,
    arena_bytes: Vec<u8>,
}

struct WorldRegistryState {
    sips: BTreeMap<String, LiveSipInstance>,
    highest_epoch_seen: BTreeMap<String, u64>,
}

/// Thread-safe registry of live microVM SIP linear `World` instances enforcing:
/// - Strict `RUNNING -> FROZEN -> TRANSFERRED -> RESUMED` state machine
/// - Zero split-brain (`TRANSFERRED` permanently rejects all local step/freeze/teleport)
/// - Strictly monotonic per-SIP anti-replay epoch enforcement (`ERR_SIP_REPLAY`)
/// - Bounded table capacities (`MAX_TRACKED_SIPS`, `MAX_REPLAY_EPOCHS`).
pub struct MicroVmWorldRegistry {
    pinned_identity: PinnedKernelIdentity,
    max_cap_rights: SipCapRights,
    state: RwLock<WorldRegistryState>,
}

impl MicroVmWorldRegistry {
    pub fn new(pinned_identity: PinnedKernelIdentity, max_cap_rights: SipCapRights) -> Self {
        Self {
            pinned_identity,
            max_cap_rights,
            state: RwLock::new(WorldRegistryState {
                sips: BTreeMap::new(),
                highest_epoch_seen: BTreeMap::new(),
            }),
        }
    }

    pub const fn pinned_identity(&self) -> &PinnedKernelIdentity {
        &self.pinned_identity
    }

    pub const fn max_cap_rights(&self) -> SipCapRights {
        self.max_cap_rights
    }

    /// Spawn a new SIP instance in `RUNNING` state with a validated `4 KiB..=64 KiB` flat arena.
    pub fn spawn_sip(
        &self,
        sip_id: impl Into<String>,
        arena_bytes: Vec<u8>,
        cap_rights: SipCapRights,
        initial_continuation_tag: u64,
    ) -> Result<SipStepOutcome, TeleportError> {
        let sip_id = sip_id.into();
        validate_sip_id(&sip_id)?;
        validate_world_arena(&arena_bytes)?;
        SipCapRights::check_attenuation(cap_rights, self.max_cap_rights)?;
        let world_blake3 = compute_world_blake3(&arena_bytes);

        let mut guard = self
            .state
            .write()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "world registry lock poisoned"))?;
        if guard.sips.contains_key(&sip_id) {
            return Err(TeleportError::new(
                ERR_INVALID_STATE_TRANSITION,
                format!("SIP `{sip_id}` already exists on this node"),
            ));
        }
        if guard.sips.len() >= MAX_TRACKED_SIPS {
            return Err(TeleportError::new(
                ERR_CAPACITY_EXCEEDED,
                format!("tracked SIP cap ({MAX_TRACKED_SIPS}) exceeded"),
            ));
        }
        guard.sips.insert(
            sip_id.clone(),
            LiveSipInstance {
                state: SipLifecycleState::Running,
                epoch: 0,
                cap_rights,
                step_count: 0,
                continuation_tag: initial_continuation_tag,
                world_blake3: world_blake3.clone(),
                arena_bytes,
            },
        );
        Ok(SipStepOutcome {
            sip_id,
            state: SipLifecycleState::Running,
            epoch: 0,
            step_count: 0,
            continuation_tag: initial_continuation_tag,
            world_blake3,
        })
    }

    /// Query the current lifecycle state of a SIP on this node.
    pub fn sip_state(&self, sip_id: &str) -> Result<SipLifecycleState, TeleportError> {
        let guard = self
            .state
            .read()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "world registry lock poisoned"))?;
        let sip = guard.sips.get(sip_id).ok_or_else(|| {
            TeleportError::new(ERR_SIP_UNKNOWN, format!("unknown SIP `{sip_id}`"))
        })?;
        Ok(sip.state)
    }

    /// Query the current summary of a SIP (including its `world_blake3` and `step_count`).
    pub fn sip_summary(&self, sip_id: &str) -> Result<SipStepOutcome, TeleportError> {
        let guard = self
            .state
            .read()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "world registry lock poisoned"))?;
        let sip = guard.sips.get(sip_id).ok_or_else(|| {
            TeleportError::new(ERR_SIP_UNKNOWN, format!("unknown SIP `{sip_id}`"))
        })?;
        Ok(SipStepOutcome {
            sip_id: sip_id.to_string(),
            state: sip.state,
            epoch: sip.epoch,
            step_count: sip.step_count,
            continuation_tag: sip.continuation_tag,
            world_blake3: sip.world_blake3.clone(),
        })
    }

    /// Capture a sealed read-only [`VerifiedWorldSnapshot`] of a non-transferred SIP for
    /// local auditing or cross-ISA parity verification.
    pub fn snapshot_sip(&self, sip_id: &str) -> Result<VerifiedWorldSnapshot, TeleportError> {
        let guard = self
            .state
            .read()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "world registry lock poisoned"))?;
        let sip = guard.sips.get(sip_id).ok_or_else(|| {
            TeleportError::new(ERR_SIP_UNKNOWN, format!("unknown SIP `{sip_id}`"))
        })?;
        match sip.state {
            SipLifecycleState::Transferred => {
                return Err(TeleportError::new(
                    ERR_SIP_TRANSFERRED,
                    format!("SIP `{sip_id}` has already been transferred away"),
                ));
            }
            SipLifecycleState::Running | SipLifecycleState::Frozen | SipLifecycleState::Resumed => {
            }
        }
        let env = WorldTeleportEnvelope::seal(WorldEnvelopeSealParams {
            identity: self.pinned_identity.clone(),
            sip_id: sip_id.to_string(),
            epoch: sip.epoch,
            cap_rights: sip.cap_rights,
            step_count: sip.step_count,
            continuation_tag: sip.continuation_tag,
            arena_bytes: sip.arena_bytes.clone(),
        })?;
        VerifiedWorldSnapshot::verify_envelope(env, &self.pinned_identity, self.max_cap_rights)
    }

    /// Advance a SIP by one deterministic pointer-free step.
    ///
    /// Strictly refuses `TRANSFERRED` SIPs with `ERR_SIP_TRANSFERRED` (zero split-brain)
    /// and `FROZEN` SIPs with `ERR_INVALID_STATE_TRANSITION`.
    pub fn step_sip(&self, sip_id: &str, input_word: u64) -> Result<SipStepOutcome, TeleportError> {
        let mut guard = self
            .state
            .write()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "world registry lock poisoned"))?;
        let sip = guard.sips.get_mut(sip_id).ok_or_else(|| {
            TeleportError::new(ERR_SIP_UNKNOWN, format!("unknown SIP `{sip_id}`"))
        })?;
        match sip.state {
            SipLifecycleState::Transferred => {
                return Err(TeleportError::new(
                    ERR_SIP_TRANSFERRED,
                    format!("SIP `{sip_id}` was transferred; local execution forbidden"),
                ));
            }
            SipLifecycleState::Frozen => {
                return Err(TeleportError::new(
                    ERR_INVALID_STATE_TRANSITION,
                    format!("SIP `{sip_id}` is FROZEN and cannot step"),
                ));
            }
            SipLifecycleState::Running | SipLifecycleState::Resumed => {}
        }

        let (next_step, next_cont) = execute_world_step_native(
            &mut sip.arena_bytes,
            sip.step_count,
            sip.continuation_tag,
            input_word,
        )?;
        sip.step_count = next_step;
        sip.continuation_tag = next_cont;
        sip.world_blake3 = compute_world_blake3(&sip.arena_bytes);
        Ok(SipStepOutcome {
            sip_id: sip_id.to_string(),
            state: sip.state,
            epoch: sip.epoch,
            step_count: sip.step_count,
            continuation_tag: sip.continuation_tag,
            world_blake3: sip.world_blake3.clone(),
        })
    }

    /// Freeze a SIP (`RUNNING | RESUMED -> FROZEN`), advancing its monotonic epoch by 1.
    pub fn freeze_sip(&self, sip_id: &str) -> Result<SipStepOutcome, TeleportError> {
        let mut guard = self
            .state
            .write()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "world registry lock poisoned"))?;
        let sip = guard.sips.get_mut(sip_id).ok_or_else(|| {
            TeleportError::new(ERR_SIP_UNKNOWN, format!("unknown SIP `{sip_id}`"))
        })?;
        match sip.state {
            SipLifecycleState::Transferred => {
                return Err(TeleportError::new(
                    ERR_SIP_TRANSFERRED,
                    format!("SIP `{sip_id}` was already transferred; freeze forbidden"),
                ));
            }
            SipLifecycleState::Frozen => {
                return Err(TeleportError::new(
                    ERR_INVALID_STATE_TRANSITION,
                    format!("SIP `{sip_id}` is already FROZEN"),
                ));
            }
            SipLifecycleState::Running | SipLifecycleState::Resumed => {}
        }
        let next_epoch = sip.epoch.checked_add(1).ok_or_else(|| {
            TeleportError::new(ERR_CAPACITY_EXCEEDED, "SIP epoch counter overflow")
        })?;
        sip.epoch = next_epoch;
        sip.state = SipLifecycleState::Frozen;
        sip.world_blake3 = compute_world_blake3(&sip.arena_bytes);
        Ok(SipStepOutcome {
            sip_id: sip_id.to_string(),
            state: sip.state,
            epoch: sip.epoch,
            step_count: sip.step_count,
            continuation_tag: sip.continuation_tag,
            world_blake3: sip.world_blake3.clone(),
        })
    }

    /// Atomically seal a `FROZEN` SIP into a `WorldTeleportEnvelope`, transition it
    /// permanently to `TRANSFERRED`, wipe its local live arena bytes, and record the
    /// transferred epoch to prevent replay back onto the source node (zero split-brain!).
    pub fn seal_and_mark_transferred(
        &self,
        sip_id: &str,
    ) -> Result<WorldTeleportEnvelope, TeleportError> {
        let mut guard = self
            .state
            .write()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "world registry lock poisoned"))?;

        // Validate ALL fallible preconditions BEFORE mutating sip.state or taking arena_bytes
        // so any error leaves the Frozen SIP and its arena completely intact (atomic error path).
        let (epoch, cap_rights, step_count, continuation_tag) = {
            let sip = guard.sips.get(sip_id).ok_or_else(|| {
                TeleportError::new(ERR_SIP_UNKNOWN, format!("unknown SIP `{sip_id}`"))
            })?;
            match sip.state {
                SipLifecycleState::Transferred => {
                    return Err(TeleportError::new(
                        ERR_SIP_TRANSFERRED,
                        format!("SIP `{sip_id}` was already transferred; double-teleport forbidden"),
                    ));
                }
                SipLifecycleState::Running | SipLifecycleState::Resumed => {
                    return Err(TeleportError::new(
                        ERR_INVALID_STATE_TRANSITION,
                        format!(
                            "SIP `{sip_id}` must be FROZEN before teleport (currently {})",
                            sip.state.as_str()
                        ),
                    ));
                }
                SipLifecycleState::Frozen => {}
            }
            if (sip.cap_rights.bits() & SipCapRights::CAP_TELEPORT_MIGRATE) == 0 {
                return Err(TeleportError::new(
                    ERR_HOTSWAP_ESCALATION,
                    format!("SIP `{sip_id}` lacks CAP_TELEPORT_MIGRATE right"),
                ));
            }
            validate_sip_id(sip_id)?;
            validate_world_arena(&sip.arena_bytes)?;
            (
                sip.epoch,
                sip.cap_rights,
                sip.step_count,
                sip.continuation_tag,
            )
        };

        // Check bounded replay-epoch table capacity BEFORE taking arena or marking Transferred.
        if !guard.highest_epoch_seen.contains_key(sip_id)
            && guard.highest_epoch_seen.len() >= MAX_REPLAY_EPOCHS
        {
            return Err(TeleportError::new(
                ERR_CAPACITY_EXCEEDED,
                format!("replay epoch table cap ({MAX_REPLAY_EPOCHS}) exceeded"),
            ));
        }

        let arena_bytes = match guard.sips.get_mut(sip_id) {
            Some(sip) => {
                let taken_arena = std::mem::take(&mut sip.arena_bytes);
                sip.state = SipLifecycleState::Transferred;
                taken_arena
            }
            None => {
                return Err(TeleportError::new(
                    ERR_SIP_UNKNOWN,
                    format!("unknown SIP `{sip_id}`"),
                ));
            }
        };

        let _prev = guard.highest_epoch_seen.insert(sip_id.to_string(), epoch);
        WorldTeleportEnvelope::seal(WorldEnvelopeSealParams {
            identity: self.pinned_identity.clone(),
            sip_id: sip_id.to_string(),
            epoch,
            cap_rights,
            step_count,
            continuation_tag,
            arena_bytes,
        })
    }

    /// Verify an untrusted incoming `WorldTeleportEnvelope`, enforce anti-replay epoch
    /// monotonicity (`ERR_SIP_REPLAY`), and install the SIP in `RESUMED` state.
    pub fn admit_teleported_world(
        &self,
        envelope: WorldTeleportEnvelope,
    ) -> Result<(VerifiedWorldSnapshot, SipResumeReceipt), TeleportError> {
        let snapshot = VerifiedWorldSnapshot::verify_envelope(
            envelope,
            &self.pinned_identity,
            self.max_cap_rights,
        )?;
        let mut guard = self
            .state
            .write()
            .map_err(|_| TeleportError::new(ERR_TRANSPORT, "world registry lock poisoned"))?;

        if let Some(&prev_epoch) = guard.highest_epoch_seen.get(snapshot.sip_id()) {
            if snapshot.epoch() <= prev_epoch {
                return Err(TeleportError::new(
                    ERR_SIP_REPLAY,
                    format!(
                        "replay rejected for SIP `{}`: incoming epoch {} <= highest seen {prev_epoch}",
                        snapshot.sip_id(),
                        snapshot.epoch()
                    ),
                ));
            }
        }
        if snapshot.epoch() == 0 {
            return Err(TeleportError::new(
                ERR_SIP_REPLAY,
                format!(
                    "teleport epoch must be >= 1 for SIP `{}`",
                    snapshot.sip_id()
                ),
            ));
        }

        if let Some(existing) = guard.sips.get(snapshot.sip_id()) {
            match existing.state {
                SipLifecycleState::Running | SipLifecycleState::Frozen | SipLifecycleState::Resumed => {
                    return Err(TeleportError::new(
                        ERR_SIP_REPLAY,
                        format!(
                            "SIP `{}` is already active locally in state {}",
                            snapshot.sip_id(),
                            existing.state.as_str()
                        ),
                    ));
                }
                SipLifecycleState::Transferred => {
                    // Returning to a node after a higher epoch transfer is permitted because
                    // snapshot.epoch() > prev_epoch was already verified above, PROVIDED the
                    // returning SIP never re-escalates capabilities above what it held here.
                    SipCapRights::check_attenuation(snapshot.cap_rights(), existing.cap_rights)?;
                }
            }
        } else if guard.sips.len() >= MAX_TRACKED_SIPS {
            return Err(TeleportError::new(
                ERR_CAPACITY_EXCEEDED,
                format!("tracked SIP cap ({MAX_TRACKED_SIPS}) exceeded"),
            ));
        }

        record_epoch_bounded(&mut guard.highest_epoch_seen, snapshot.sip_id(), snapshot.epoch())?;
        guard.sips.insert(
            snapshot.sip_id().to_string(),
            LiveSipInstance {
                state: SipLifecycleState::Resumed,
                epoch: snapshot.epoch(),
                cap_rights: snapshot.cap_rights(),
                step_count: snapshot.step_count(),
                continuation_tag: snapshot.continuation_tag(),
                world_blake3: snapshot.world_blake3().clone(),
                arena_bytes: snapshot.arena_bytes().to_vec(),
            },
        );

        let receipt = SipResumeReceipt {
            sip_id: snapshot.sip_id().to_string(),
            state: SipLifecycleState::Resumed,
            epoch: snapshot.epoch(),
            step_count: snapshot.step_count(),
            continuation_tag: snapshot.continuation_tag(),
            world_blake3: snapshot.world_blake3().clone(),
            envelope_blake3: snapshot.envelope_blake3().clone(),
            cap_rights: snapshot.cap_rights(),
        };
        Ok((snapshot, receipt))
    }
}

fn record_epoch_bounded(
    map: &mut BTreeMap<String, u64>,
    sip_id: &str,
    epoch: u64,
) -> Result<(), TeleportError> {
    if !map.contains_key(sip_id) && map.len() >= MAX_REPLAY_EPOCHS {
        return Err(TeleportError::new(
            ERR_CAPACITY_EXCEEDED,
            format!("replay epoch table cap ({MAX_REPLAY_EPOCHS}) exceeded"),
        ));
    }
    let _ = map.insert(sip_id.to_string(), epoch);
    Ok(())
}

// ---------------------------------------------------------------------------
// Real Iroh QUIC Transport (`NOBLE_WORLD_TELEPORT_ALPN`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireErrorResponse {
    code: String,
    message: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HotSwapWireAck {
    pub previous_generation: u64,
    pub new_generation: u64,
    pub previous_version: u64,
    pub new_version: u64,
    pub new_step_bound: u64,
    pub new_stack_bytes: u64,
    pub new_cap_rights_bits: u32,
    pub new_artifact_blake3: String,
    pub receipt_blake3: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TeleportWorldWireAck {
    pub sip_id: String,
    pub state: SipLifecycleState,
    pub epoch: u64,
    pub step_count: u64,
    pub continuation_tag: u64,
    pub world_blake3: String,
    pub envelope_blake3: String,
}

/// Real Iroh QUIC microVM node supporting both live verified kernel hot-swap and
/// sub-ms pointer-free `World` teleport over `NOBLE_WORLD_TELEPORT_ALPN`.
pub struct MicroVmTeleportNode {
    endpoint: Endpoint,
    state_dir: PathBuf,
    hotswap: Arc<LiveKernelHotSwapController>,
    world_registry: Arc<MicroVmWorldRegistry>,
    verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
}

/// Owned handle to a running background QUIC accept loop for clean shutdown.
pub struct TeleportServerHandle {
    endpoint: Endpoint,
    accept_task: JoinHandle<()>,
}

impl TeleportServerHandle {
    /// Gracefully close the QUIC endpoint and await the background accept loop.
    pub async fn shutdown(self) {
        self.endpoint.close().await;
        match self.accept_task.await {
            Ok(()) | Err(_) => {}
        }
    }
}

/// Reusable established Iroh QUIC connection to a remote `MicroVmTeleportNode` for
/// sub-millisecond multi-stream hot-swap and `World` teleportation.
#[derive(Clone)]
pub struct TeleportPeerLink {
    conn: Connection,
}

impl TeleportPeerLink {
    /// Stream a candidate verified kernel over this established QUIC connection.
    pub async fn send_hotswap_candidate(
        &self,
        candidate: &HotSwapCandidate,
    ) -> Result<HotSwapWireAck, TeleportError> {
        let payload = candidate.to_wire_bytes()?;
        let resp_bytes = send_quic_op(&self.conn, OP_HOTSWAP_CANDIDATE, &payload).await?;
        parse_json_strict(&resp_bytes)
    }

    /// Stream a sealed (or test-tampered) `WorldTeleportEnvelope` over this established
    /// QUIC connection.
    pub async fn send_world_envelope(
        &self,
        envelope: &WorldTeleportEnvelope,
    ) -> Result<TeleportWorldWireAck, TeleportError> {
        let payload = envelope.to_wire_bytes()?;
        let resp_bytes = send_quic_op(&self.conn, OP_TELEPORT_WORLD, &payload).await?;
        parse_json_strict(&resp_bytes)
    }
}

impl MicroVmTeleportNode {
    /// Bind a real `iroh::Endpoint` (`presets::Minimal`, offline/loopback-safe) backed by
    /// an isolated caller-provided `state_dir` (always use a fresh tempdir!).
    pub async fn bind_loopback(
        state_dir: impl Into<PathBuf>,
        hotswap: Arc<LiveKernelHotSwapController>,
        world_registry: Arc<MicroVmWorldRegistry>,
        verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
    ) -> Result<Self, TeleportError> {
        let state_dir = state_dir.into();
        fs::create_dir_all(&state_dir).map_err(|e| {
            TeleportError::new(
                ERR_TRANSPORT,
                format!("create state_dir `{}` failed: {e}", state_dir.display()),
            )
        })?;
        let endpoint = Endpoint::builder(presets::Minimal)
            .alpns(vec![NOBLE_WORLD_TELEPORT_ALPN.to_vec()])
            .bind()
            .await
            .map_err(|e| {
                TeleportError::new(ERR_TRANSPORT, format!("iroh endpoint bind failed: {e}"))
            })?;
        Ok(Self {
            endpoint,
            state_dir,
            hotswap,
            world_registry,
            verifier,
        })
    }

    pub fn endpoint_addr(&self) -> EndpointAddr {
        self.endpoint.addr()
    }

    pub fn state_dir(&self) -> &Path {
        &self.state_dir
    }

    pub fn hotswap(&self) -> &Arc<LiveKernelHotSwapController> {
        &self.hotswap
    }

    pub fn world_registry(&self) -> &Arc<MicroVmWorldRegistry> {
        &self.world_registry
    }

    /// Spawn the bounded QUIC accept loop (connection cap, stream cap, per-peer cap,
    /// and strict per-stream timeout) and return a shutdown handle.
    pub fn spawn_server(&self) -> TeleportServerHandle {
        let endpoint = self.endpoint.clone();
        let endpoint_for_handle = self.endpoint.clone();
        let state_dir = self.state_dir.clone();
        let hotswap = Arc::clone(&self.hotswap);
        let world_registry = Arc::clone(&self.world_registry);
        let verifier = Arc::clone(&self.verifier);
        let conn_sem = Arc::new(Semaphore::new(MAX_TELEPORT_CONCURRENT_CONNS));
        let stream_sem = Arc::new(Semaphore::new(MAX_TELEPORT_CONCURRENT_STREAMS));
        let peer_limiter =
            PerPeerStreamLimiter::new(MAX_TELEPORT_STREAMS_PER_PEER, MAX_TRACKED_TELEPORT_PEERS);

        let accept_task = tokio::spawn(async move {
            let mut conn_tasks: JoinSet<()> = JoinSet::new();
            while let Some(incoming) = endpoint.accept().await {
                while conn_tasks.try_join_next().is_some() {}
                let Ok(conn_permit) = Arc::clone(&conn_sem).try_acquire_owned() else {
                    drop(incoming);
                    continue;
                };
                let state_dir_conn = state_dir.clone();
                let hotswap_conn = Arc::clone(&hotswap);
                let world_conn = Arc::clone(&world_registry);
                let verifier_conn = Arc::clone(&verifier);
                let stream_sem_conn = Arc::clone(&stream_sem);
                let peer_limiter_conn = peer_limiter.clone();

                conn_tasks.spawn(async move {
                    let _conn_permit = conn_permit;
                    let Ok(Ok(conn)) =
                        tokio::time::timeout(TELEPORT_STREAM_TIMEOUT, incoming).await
                    else {
                        return;
                    };
                    let remote_id = conn.remote_id();
                    let mut stream_tasks: JoinSet<()> = JoinSet::new();
                    while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                        while stream_tasks.try_join_next().is_some() {}
                        let Ok(stream_permit) =
                            Arc::clone(&stream_sem_conn).try_acquire_owned()
                        else {
                            continue;
                        };
                        let Some(peer_guard) = peer_limiter_conn.try_acquire(remote_id) else {
                            drop(stream_permit);
                            continue;
                        };
                        let state_dir_s = state_dir_conn.clone();
                        let hotswap_s = Arc::clone(&hotswap_conn);
                        let world_s = Arc::clone(&world_conn);
                        let verifier_s = Arc::clone(&verifier_conn);
                        stream_tasks.spawn(async move {
                            let _stream_permit = stream_permit;
                            let _peer_guard = peer_guard;
                            match tokio::time::timeout(
                                TELEPORT_STREAM_TIMEOUT,
                                handle_teleport_bi_stream(
                                    &state_dir_s,
                                    &hotswap_s,
                                    &world_s,
                                    verifier_s.as_ref(),
                                    &mut send,
                                    &mut recv,
                                ),
                            )
                            .await
                            {
                                Ok(Ok(())) | Ok(Err(_)) | Err(_) => {}
                            }
                        });
                    }
                    while stream_tasks.join_next().await.is_some() {}
                });
            }
            while conn_tasks.join_next().await.is_some() {}
        });

        TeleportServerHandle {
            endpoint: endpoint_for_handle,
            accept_task,
        }
    }

    /// Establish a reusable Iroh QUIC connection to a remote peer.
    pub async fn connect_peer(
        &self,
        peer_addr: EndpointAddr,
    ) -> Result<TeleportPeerLink, TeleportError> {
        let conn = self
            .endpoint
            .connect(peer_addr, NOBLE_WORLD_TELEPORT_ALPN)
            .await
            .map_err(|e| {
                TeleportError::new(ERR_TRANSPORT, format!("iroh QUIC connect failed: {e}"))
            })?;
        Ok(TeleportPeerLink { conn })
    }

    /// Push a `HotSwapCandidate` to a remote peer over a fresh Iroh QUIC connection.
    pub async fn push_hotswap_candidate_to_peer(
        &self,
        peer_addr: EndpointAddr,
        candidate: &HotSwapCandidate,
    ) -> Result<HotSwapWireAck, TeleportError> {
        let link = self.connect_peer(peer_addr).await?;
        link.send_hotswap_candidate(candidate).await
    }

    /// Seal a `FROZEN` SIP on this node (`FROZEN -> TRANSFERRED`), persist the local
    /// transfer tombstone in `state_dir`, and teleport its pointer-free `World` over an
    /// established `TeleportPeerLink` to the destination node (`-> RESUMED`).
    pub async fn teleport_frozen_sip_via_link(
        &self,
        link: &TeleportPeerLink,
        sip_id: &str,
    ) -> Result<(WorldTeleportEnvelope, TeleportWorldWireAck), TeleportError> {
        let envelope = self.world_registry.seal_and_mark_transferred(sip_id)?;
        let sip_hash = Blake3Hex32::of_bytes(sip_id.as_bytes()).to_hex();
        persist_atomic_marker(
            &self.state_dir,
            &format!("transferred-{sip_hash}-e{}.marker", envelope.epoch),
            envelope.envelope_blake3.to_hex().as_bytes(),
        )?;
        let ack = link.send_world_envelope(&envelope).await?;
        Ok((envelope, ack))
    }

    /// Seal a `FROZEN` SIP on this node (`FROZEN -> TRANSFERRED`) and teleport it over
    /// a fresh Iroh QUIC connection to `peer_addr`.
    pub async fn teleport_frozen_sip_to_peer(
        &self,
        peer_addr: EndpointAddr,
        sip_id: &str,
    ) -> Result<(WorldTeleportEnvelope, TeleportWorldWireAck), TeleportError> {
        let link = self.connect_peer(peer_addr).await?;
        self.teleport_frozen_sip_via_link(&link, sip_id).await
    }
}

async fn send_quic_op(
    conn: &Connection,
    op_tag: u8,
    payload: &[u8],
) -> Result<Vec<u8>, TeleportError> {
    let (mut send, mut recv) = conn
        .open_bi()
        .await
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, format!("iroh open_bi failed: {e}")))?;

    let len_u32 = u32::try_from(payload.len())
        .map_err(|_| TeleportError::new(ERR_TRANSPORT, "wire payload length overflows u32"))?;
    let mut header = [0u8; 5];
    header[0] = op_tag;
    header[1..5].copy_from_slice(&len_u32.to_be_bytes());

    send.write_all(&header)
        .await
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, format!("QUIC write header failed: {e}")))?;
    send.write_all(payload)
        .await
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, format!("QUIC write payload failed: {e}")))?;
    send.finish()
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, format!("QUIC finish failed: {e}")))?;

    let (status, resp_buf) = read_bounded_payload(&mut recv, MAX_TELEPORT_RESPONSE_BYTES)
        .await
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, e.to_string()))?;

    match status {
        RESP_STATUS_OK => Ok(resp_buf),
        RESP_STATUS_ERR => {
            let err_wire: WireErrorResponse = parse_json_strict(&resp_buf)?;
            Err(TeleportError::new(
                map_wire_error_code(&err_wire.code),
                err_wire.message,
            ))
        }
        other => Err(TeleportError::new(
            ERR_TRANSPORT,
            format!("unexpected QUIC response status 0x{other:02x}"),
        )),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TeleportWireOp {
    HotSwapCandidate,
    TeleportWorld,
}

async fn handle_teleport_bi_stream(
    state_dir: &Path,
    hotswap: &LiveKernelHotSwapController,
    world_registry: &MicroVmWorldRegistry,
    verifier: &(dyn AdmissionVerifierPort + Send + Sync),
    send: &mut iroh::endpoint::SendStream,
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<(), TeleportError> {
    let mut header = [0u8; 5];
    recv.read_exact(&mut header)
        .await
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, format!("QUIC read header failed: {e}")))?;
    let op = match header[0] {
        OP_HOTSWAP_CANDIDATE => TeleportWireOp::HotSwapCandidate,
        OP_TELEPORT_WORLD => TeleportWireOp::TeleportWorld,
        other => {
            let err = TeleportError::new(
                ERR_WORLD_ARENA_INVALID,
                format!("unknown microvm teleport op 0x{other:02x}"),
            );
            return write_wire_error(send, &err).await;
        }
    };
    let payload_len = usize::try_from(u32::from_be_bytes([
        header[1], header[2], header[3], header[4],
    ]))
    .map_err(|_| TeleportError::new(ERR_TRANSPORT, "payload length overflows usize"))?;

    let max_len = match op {
        TeleportWireOp::HotSwapCandidate => MAX_HOTSWAP_WIRE_BYTES,
        TeleportWireOp::TeleportWorld => MAX_WORLD_ENVELOPE_WIRE_BYTES,
    };
    if payload_len > max_len {
        let err = TeleportError::new(
            ERR_WORLD_ARENA_INVALID,
            format!("payload length {payload_len} exceeds cap {max_len}"),
        );
        return write_wire_error(send, &err).await;
    }

    let payload = read_exact_chunked(recv, payload_len)
        .await
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, e.to_string()))?;

    match op {
        TeleportWireOp::HotSwapCandidate => {
            let result = HotSwapCandidate::from_wire_bytes(&payload)
                .and_then(|cand| hotswap.try_hotswap(cand, verifier));
            match result {
                Ok(receipt) => {
                    if let Err(err) = persist_atomic_marker(
                        state_dir,
                        &format!("hotswap-gen{}.marker", receipt.new_generation()),
                        receipt.receipt_blake3().to_hex().as_bytes(),
                    ) {
                        return write_wire_error(send, &err).await;
                    }
                    let ack = HotSwapWireAck {
                        previous_generation: receipt.previous_generation(),
                        new_generation: receipt.new_generation(),
                        previous_version: receipt.previous_version(),
                        new_version: receipt.new_version(),
                        new_step_bound: receipt.new_step_bound(),
                        new_stack_bytes: receipt.new_stack_bytes(),
                        new_cap_rights_bits: receipt.new_cap_rights().bits(),
                        new_artifact_blake3: receipt.new_artifact_blake3().to_hex(),
                        receipt_blake3: receipt.receipt_blake3().to_hex(),
                    };
                    let bytes = serde_json::to_vec(&ack).map_err(|e| {
                        TeleportError::new(ERR_TRANSPORT, format!("encode ack failed: {e}"))
                    })?;
                    write_frame(send, RESP_STATUS_OK, &bytes)
                        .await
                        .map_err(|e| TeleportError::new(ERR_TRANSPORT, e.to_string()))
                }
                Err(err) => write_wire_error(send, &err).await,
            }
        }
        TeleportWireOp::TeleportWorld => {
            let result = WorldTeleportEnvelope::from_wire_bytes(&payload)
                .and_then(|env| world_registry.admit_teleported_world(env));
            match result {
                Ok((_snapshot, receipt)) => {
                    let sip_hash = Blake3Hex32::of_bytes(receipt.sip_id.as_bytes()).to_hex();
                    if let Err(err) = persist_atomic_marker(
                        state_dir,
                        &format!("resumed-{sip_hash}-e{}.marker", receipt.epoch),
                        receipt.envelope_blake3.to_hex().as_bytes(),
                    ) {
                        return write_wire_error(send, &err).await;
                    }
                    let ack = TeleportWorldWireAck {
                        sip_id: receipt.sip_id.clone(),
                        state: receipt.state,
                        epoch: receipt.epoch,
                        step_count: receipt.step_count,
                        continuation_tag: receipt.continuation_tag,
                        world_blake3: receipt.world_blake3.to_hex(),
                        envelope_blake3: receipt.envelope_blake3.to_hex(),
                    };
                    let bytes = serde_json::to_vec(&ack).map_err(|e| {
                        TeleportError::new(ERR_TRANSPORT, format!("encode ack failed: {e}"))
                    })?;
                    write_frame(send, RESP_STATUS_OK, &bytes)
                        .await
                        .map_err(|e| TeleportError::new(ERR_TRANSPORT, e.to_string()))
                }
                Err(err) => write_wire_error(send, &err).await,
            }
        }
    }
}

async fn write_wire_error(
    send: &mut iroh::endpoint::SendStream,
    err: &TeleportError,
) -> Result<(), TeleportError> {
    let wire = WireErrorResponse {
        code: err.code().to_string(),
        message: err.message().to_string(),
    };
    let bytes = serde_json::to_vec(&wire)
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, format!("encode err failed: {e}")))?;
    write_frame(send, RESP_STATUS_ERR, &bytes)
        .await
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, e.to_string()))
}

fn parse_json_strict<T: for<'de> Deserialize<'de>>(bytes: &[u8]) -> Result<T, TeleportError> {
    reject_duplicate_json_keys(bytes)
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, e.to_string()))?;
    serde_json::from_slice(bytes)
        .map_err(|e| TeleportError::new(ERR_TRANSPORT, format!("decode JSON failed: {e}")))
}

fn persist_atomic_marker(
    state_dir: &Path,
    filename: &str,
    contents: &[u8],
) -> Result<(), TeleportError> {
    let tmp_path = state_dir.join(format!("{filename}.tmp"));
    let final_path = state_dir.join(filename);
    fs::write(&tmp_path, contents).map_err(|e| {
        TeleportError::new(
            ERR_TRANSPORT,
            format!("write marker `{}` failed: {e}", tmp_path.display()),
        )
    })?;
    fs::rename(&tmp_path, &final_path).map_err(|e| {
        TeleportError::new(
            ERR_TRANSPORT,
            format!("rename marker `{}` failed: {e}", final_path.display()),
        )
    })?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Strict Binary Cursor Helpers (Zero Unchecked Indexing / Narrowing)
// ---------------------------------------------------------------------------

fn take_slice<'a>(raw: &'a [u8], cursor: &mut usize, len: usize) -> Result<&'a [u8], TeleportError> {
    let end = cursor
        .checked_add(len)
        .ok_or_else(|| TeleportError::new(ERR_WORLD_ARENA_INVALID, "wire cursor overflow"))?;
    let slice = raw.get(*cursor..end).ok_or_else(|| {
        TeleportError::new(
            ERR_WORLD_ARENA_INVALID,
            format!("truncated binary envelope: need {end}, have {}", raw.len()),
        )
    })?;
    *cursor = end;
    Ok(slice)
}

fn take_array32(raw: &[u8], cursor: &mut usize) -> Result<[u8; 32], TeleportError> {
    let slice = take_slice(raw, cursor, 32)?;
    let mut arr = [0u8; 32];
    arr.copy_from_slice(slice);
    Ok(arr)
}

fn take_u32_be(raw: &[u8], cursor: &mut usize) -> Result<u32, TeleportError> {
    let s = take_slice(raw, cursor, 4)?;
    Ok(u32::from_be_bytes([s[0], s[1], s[2], s[3]]))
}

fn take_u64_be(raw: &[u8], cursor: &mut usize) -> Result<u64, TeleportError> {
    let s = take_slice(raw, cursor, 8)?;
    Ok(u64::from_be_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}

fn read_u32_be(raw: &[u8], offset: usize) -> Result<u32, TeleportError> {
    let mut c = offset;
    take_u32_be(raw, &mut c)
}

fn read_u64_be(raw: &[u8], offset: usize) -> Result<u64, TeleportError> {
    let mut c = offset;
    take_u64_be(raw, &mut c)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seal_and_mark_transferred_preserves_frozen_arena_when_replay_table_full() -> Result<(), TeleportError> {
        let id = PinnedKernelIdentity::new(
            SpecId::from_digest(Blake3Hex32::of_bytes(b"spec:atomic-err")),
            ContractId::from_digest(Blake3Hex32::of_bytes(b"contract:atomic-err")),
            AbiId::from_digest(Blake3Hex32::of_bytes(b"abi:atomic-err")),
        );
        let caps = SipCapRights::from_bits(
            SipCapRights::CAP_READ_ARENA
                | SipCapRights::CAP_WRITE_ARENA
                | SipCapRights::CAP_TELEPORT_MIGRATE,
        )?;
        let reg = MicroVmWorldRegistry::new(id, caps);
        let arena = vec![0x5Au8; MIN_WORLD_ARENA_BYTES];
        let expected_b3 = compute_world_blake3(&arena);
        let _spawned = reg.spawn_sip("sip:victim", arena, caps, 7)?;
        let _frozen = reg.freeze_sip("sip:victim")?;

        // Fill highest_epoch_seen to MAX_REPLAY_EPOCHS with unrelated SIP tombstones.
        {
            let mut guard = reg
                .state
                .write()
                .map_err(|_| TeleportError::new(ERR_TRANSPORT, "lock poisoned"))?;
            for i in 0..MAX_REPLAY_EPOCHS {
                let _prev = guard.highest_epoch_seen.insert(format!("sip:fill-{i}"), 1);
            }
        }

        let err = match reg.seal_and_mark_transferred("sip:victim") {
            Ok(_) => {
                return Err(TeleportError::new(
                    ERR_CAPACITY_EXCEEDED,
                    "expected ERR_CAPACITY_EXCEEDED when replay table is full",
                ));
            }
            Err(e) => e,
        };
        assert_eq!(err.code(), ERR_CAPACITY_EXCEEDED);

        // Verify atomic rollback invariant: SIP is STILL Frozen with its arena 100% intact!
        assert_eq!(reg.sip_state("sip:victim")?, SipLifecycleState::Frozen);
        let snap = reg.snapshot_sip("sip:victim")?;
        assert_eq!(snap.arena_bytes().len(), MIN_WORLD_ARENA_BYTES);
        assert_eq!(snap.world_blake3(), &expected_b3);
        Ok(())
    }
}
