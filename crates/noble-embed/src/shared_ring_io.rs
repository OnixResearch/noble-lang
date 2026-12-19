#![forbid(unsafe_code)]
//! Zero-VM-Exit Shared-Memory SPSC Ring & Cloud Hypervisor `virtio-vsock` Data Plane.
//!
//! Hexagonal FCIS (`#![no_std]` + `alloc`) zero-copy host<->MicroVM I/O engine:
//! - **Verus-Verified Bounds & Linear Ring Invariants:**
//!   - Every descriptor extent `(offset, len)` is validated against the shared arena via
//!     Verus-verified [`noble_pcc_elf_core::interval_math::range_end_checked`] (pre-wrap
//!     checked arithmetic, zero `offset + len` overflow).
//!   - Every ring capacity is validated as a bounded power of two (`16..=4096`) via
//!     Verus-verified [`noble_pcc_elf_core::extent_math::is_valid_pow2_align`].
//!   - Mirrors Noble's Verus-verified `noble_pcc_core::linear_ring` exact modular cursor
//!     invariants (`in_flight = prod_idx.wrapping_sub(cons_idx) <= cap`, `(idx as usize) & mask`,
//!     exact `u32::MAX -> 0` wraparound, linear `SlotOwner::{Producer, Consumer}` conservation
//!     `prod_count + cons_count == cap`, and positional slot ownership audit).
//! - **Zero Double-Fetch (Copy-Out -> Validate -> Dispatch):**
//!   - Consumer copies all fields out of an atomic shared descriptor slot exactly once into
//!     a stack-local [`DescriptorSlot`], validates only the private copy into a sealed
//!     [`ValidatedDescriptor`], and dispatches verified kernels directly over `&arena[offset..end]`
//!     with zero intermediate heap allocation in the hot loop.
//! - **Batched Doorbell Coalescing ([`BatchDoorbellPolicy`]):**
//!   - Amortizes host<->guest notification doorbells (VM exits / eventfd kicks) across batches
//!     of descriptors while guaranteeing exact Acquire/Release visibility and zero stranded
//!     messages via explicit flush and ring-full backpressure.
//! - **Cloud Hypervisor `--vsock` UDS Framing Codec:**
//!   - Strict `#![no_std]` `CONNECT <port>\n` / `OK <host_port>\n` handshake codec plus
//!     length-prefixed, domain-separated BLAKE3-authenticated binary frames (anti-OOM bounded
//!     header validation before payload read), with a thin `#[cfg(feature = "std")]` Unix
//!     domain socket transport adapter.
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digest,
//!   validation, or receipt code, ZERO `Deserialize` on validated/verified types, ZERO
//!   `unwrap()`/`panic!()` in production paths.

use alloc::{boxed::Box, format, string::String, sync::Arc, vec::Vec};
use core::fmt;
use core::sync::atomic::{AtomicU16, AtomicU32, AtomicU64, AtomicU8, Ordering};

use noble_pcc_elf_core::extent_math::is_valid_pow2_align;
use noble_pcc_elf_core::interval_math::range_end_checked;
use serde::Serialize;

/// Minimum supported power-of-two ring capacity (matches `noble_pcc_core::linear_ring`).
pub const RING_MIN_CAPACITY: usize = 16;

/// Maximum supported power-of-two ring capacity (`4096` slots).
pub const RING_MAX_CAPACITY: usize = 4096;

/// RFC 1950 Adler-32 prime modulus (`65521 = 2^16 - 15`).
pub const ADLER32_MODULUS: u32 = 65_521;

/// RFC 1950 default initial Adler-32 state (`s1 = 1, s2 = 0`).
pub const ADLER32_INIT: u64 = 1;

/// Maximum Adler-32 chunk length before deferred modulo reduction (`NMAX = 5552`, guaranteeing
/// `s2 < 2^32` without overflow).
const ADLER32_NMAX: usize = 5552;

/// Maximum Adler-32 input slice length (matches `kernels/crypto/adler32_swar.nssa`).
pub const ADLER32_MAX_LEN: usize = 1_073_741_824;

/// Maximum `LiteralFind` needle length in bytes (matches `kernels/search/literal_find.nssa`).
pub const LITERAL_FIND_MAX_NEEDLE_LEN: usize = 64;

/// Maximum `LiteralFind` haystack length in bytes (matches `kernels/search/literal_find.nssa`).
pub const LITERAL_FIND_MAX_HAYSTACK_LEN: usize = 65_536;

/// Completion sentinel returned in `CompletionSlot.result_u64` when `LiteralFind` finds no match.
pub const LITERAL_FIND_NOT_FOUND: u64 = u64::MAX;

/// Descriptor flag bit: `tag_blake3_prefix` authenticates descriptor metadata + arena payload.
pub const DESC_FLAG_AUTHENTICATED_TAG: u16 = 0x0001;

/// Bitmask of all recognized descriptor flags; any bit outside this mask is rejected fail-closed.
pub const DESC_FLAG_ALLOWED_MASK: u16 = DESC_FLAG_AUTHENTICATED_TAG;

/// Completion flag bit: operation succeeded (`status == 0`).
pub const COMP_FLAG_OK: u16 = 0x0001;

/// Completion flag bit: `LiteralFind` matched a needle at offset `result_u64`.
pub const COMP_FLAG_MATCH_FOUND: u16 = 0x0002;

/// Completion status code for successful execution.
pub const COMP_STATUS_OK: u32 = 0;

/// Completion status code for fail-closed validation/dispatch rejection.
pub const COMP_STATUS_ERR: u32 = 1;

/// Domain separator for `DescriptorSlot.tag_blake3_prefix` authentication.
pub const RING_DESCRIPTOR_TAG_DOMAIN: &[u8] = b"noble-shared-ring-desc-tag/v1\0";

/// Magic bytes for length-prefixed BLAKE3-authenticated `virtio-vsock` frames.
pub const VSOCK_FRAME_MAGIC: [u8; 4] = *b"NVSK";

/// Protocol version for `virtio-vsock` frames.
pub const VSOCK_FRAME_VERSION: u16 = 1;

/// Fixed binary header size of a `virtio-vsock` frame in bytes.
pub const VSOCK_FRAME_HEADER_BYTES: usize = 60;

/// Maximum accepted Cloud Hypervisor UDS handshake line length (`CONNECT <port>\n` / `OK <port>\n`).
pub const VSOCK_MAX_HANDSHAKE_LINE_BYTES: usize = 64;

/// Hard upper bound on `virtio-vsock` frame payload length (`1 MiB`).
pub const VSOCK_MAX_FRAME_PAYLOAD_BYTES: u32 = 1024 * 1024;

/// Domain separator for `virtio-vsock` binary frame authentication.
pub const VSOCK_FRAME_AUTH_DOMAIN: &[u8] = b"noble-vsock-frame/v1\0";

/// Recognized `virtio-vsock` frame flag: request expects kernel dispatch.
pub const VSOCK_FLAG_REQUEST: u16 = 0x0001;

/// Recognized `virtio-vsock` frame flag: frame carries a completion response.
pub const VSOCK_FLAG_RESPONSE: u16 = 0x0002;

/// Recognized `virtio-vsock` frame flag: response matched a `LiteralFind` needle.
pub const VSOCK_FLAG_MATCH_FOUND: u16 = 0x0004;

/// Bitmask of all recognized `virtio-vsock` frame flags.
pub const VSOCK_FLAG_ALLOWED_MASK: u16 =
    VSOCK_FLAG_REQUEST | VSOCK_FLAG_RESPONSE | VSOCK_FLAG_MATCH_FOUND;

/// Linear slot ownership state matching `noble_pcc_core::linear_ring::SlotOwner`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[repr(u8)]
pub enum SlotOwner {
    Producer = 0,
    Consumer = 1,
}

impl SlotOwner {
    pub const fn to_u8(self) -> u8 {
        match self {
            Self::Producer => 0,
            Self::Consumer => 1,
        }
    }

    pub const fn from_u8(raw: u8) -> Result<Self, SharedRingErrorKind> {
        match raw {
            0 => Ok(Self::Producer),
            1 => Ok(Self::Consumer),
            _ => Err(SharedRingErrorKind::OwnershipCorrupted),
        }
    }
}

/// Verified kernel operation dispatched over the zero-copy shared ring or `virtio-vsock` channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[repr(u16)]
pub enum RingKernelOp {
    Adler32 = 1,
    Blake3Hash = 2,
    LiteralFind = 3,
    Echo = 4,
}

impl RingKernelOp {
    pub const fn to_u16(self) -> u16 {
        match self {
            Self::Adler32 => 1,
            Self::Blake3Hash => 2,
            Self::LiteralFind => 3,
            Self::Echo => 4,
        }
    }

    pub const fn from_u16(raw: u16) -> Result<Self, SharedRingErrorKind> {
        match raw {
            1 => Ok(Self::Adler32),
            2 => Ok(Self::Blake3Hash),
            3 => Ok(Self::LiteralFind),
            4 => Ok(Self::Echo),
            _ => Err(SharedRingErrorKind::UnknownOpcode),
        }
    }
}

/// Security policy governing descriptor authentication on the shared ring.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum RingSecurityPolicy {
    /// Require `DESC_FLAG_AUTHENTICATED_TAG` and verify `tag_blake3_prefix` on every descriptor.
    RequireAuthenticatedTag,
    /// Verify `tag_blake3_prefix` whenever `DESC_FLAG_AUTHENTICATED_TAG` is set; allow untagged
    /// descriptors on trusted host-owned read-only arenas for raw dispatch benchmarking.
    VerifyTagIfPresent,
}

/// Exhaustive machine-readable error kind for shared-ring and `virtio-vsock` operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum SharedRingErrorKind {
    InvalidCapacity,
    InvalidDoorbellBatch,
    RingFull,
    RingEmpty,
    CorruptedRingIndices,
    SlotNotOwnedByProducer,
    SlotNotOwnedByConsumer,
    OwnershipCorrupted,
    DescriptorOffsetOverflow,
    DescriptorOutOfBounds,
    UnknownOpcode,
    UnknownFlags,
    MissingAuthenticationTag,
    PayloadTagMismatch,
    InvalidKernelParams,
    OutputBufferTooSmall,
    VsockHandshakeTooLong,
    VsockHandshakeMalformed,
    VsockPortMismatch,
    VsockFrameTruncated,
    VsockFrameBadMagic,
    VsockFrameBadVersion,
    VsockFrameNonZeroReserved,
    VsockFrameOversized,
    VsockFrameAuthMismatch,
    VsockIoError,
}

impl SharedRingErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::InvalidCapacity => "E_RING_INVALID_CAPACITY",
            Self::InvalidDoorbellBatch => "E_RING_INVALID_DOORBELL_BATCH",
            Self::RingFull => "E_RING_FULL",
            Self::RingEmpty => "E_RING_EMPTY",
            Self::CorruptedRingIndices => "E_RING_CORRUPTED_INDICES",
            Self::SlotNotOwnedByProducer => "E_RING_SLOT_NOT_PRODUCER",
            Self::SlotNotOwnedByConsumer => "E_RING_SLOT_NOT_CONSUMER",
            Self::OwnershipCorrupted => "E_RING_OWNERSHIP_CORRUPTED",
            Self::DescriptorOffsetOverflow => "E_RING_DESC_OFFSET_OVERFLOW",
            Self::DescriptorOutOfBounds => "E_RING_DESC_OUT_OF_BOUNDS",
            Self::UnknownOpcode => "E_RING_UNKNOWN_OPCODE",
            Self::UnknownFlags => "E_RING_UNKNOWN_FLAGS",
            Self::MissingAuthenticationTag => "E_RING_MISSING_AUTH_TAG",
            Self::PayloadTagMismatch => "E_RING_PAYLOAD_TAG_MISMATCH",
            Self::InvalidKernelParams => "E_RING_INVALID_KERNEL_PARAMS",
            Self::OutputBufferTooSmall => "E_RING_OUTPUT_TOO_SMALL",
            Self::VsockHandshakeTooLong => "E_VSOCK_HANDSHAKE_TOO_LONG",
            Self::VsockHandshakeMalformed => "E_VSOCK_HANDSHAKE_MALFORMED",
            Self::VsockPortMismatch => "E_VSOCK_PORT_MISMATCH",
            Self::VsockFrameTruncated => "E_VSOCK_FRAME_TRUNCATED",
            Self::VsockFrameBadMagic => "E_VSOCK_FRAME_BAD_MAGIC",
            Self::VsockFrameBadVersion => "E_VSOCK_FRAME_BAD_VERSION",
            Self::VsockFrameNonZeroReserved => "E_VSOCK_FRAME_NONZERO_RESERVED",
            Self::VsockFrameOversized => "E_VSOCK_FRAME_OVERSIZED",
            Self::VsockFrameAuthMismatch => "E_VSOCK_FRAME_AUTH_MISMATCH",
            Self::VsockIoError => "E_VSOCK_IO_ERROR",
        }
    }
}

/// Fail-closed structured error for shared-ring and `virtio-vsock` operations.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SharedRingError {
    pub kind: SharedRingErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl SharedRingError {
    pub fn new(kind: SharedRingErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for SharedRingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for SharedRingError {}

/// Validated power-of-two ring capacity (`16..=4096`) backed by Verus-verified
/// [`is_valid_pow2_align`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct RingCapacity {
    cap: usize,
    mask: usize,
}

impl RingCapacity {
    pub fn new(cap: usize) -> Result<Self, SharedRingError> {
        let cap_u64 = u64::try_from(cap).map_err(|_| {
            SharedRingError::new(
                SharedRingErrorKind::InvalidCapacity,
                format!("ring capacity {cap} does not fit in u64"),
            )
        })?;
        if !(RING_MIN_CAPACITY..=RING_MAX_CAPACITY).contains(&cap) || !is_valid_pow2_align(cap_u64) {
            return Err(SharedRingError::new(
                SharedRingErrorKind::InvalidCapacity,
                format!(
                    "ring capacity must be a power of two in [{RING_MIN_CAPACITY}, {RING_MAX_CAPACITY}], got {cap}"
                ),
            ));
        }
        Ok(Self {
            cap,
            mask: cap.saturating_sub(1),
        })
    }

    pub const fn cap(self) -> usize {
        self.cap
    }

    pub const fn mask(self) -> usize {
        self.mask
    }

    pub const fn slot_index(self, idx: u32) -> usize {
        (idx as usize) & self.mask
    }
}

/// Batched doorbell coalescing policy avoiding per-packet host<->guest VM exits.
///
/// Doorbells (cursor publication / kick notifications) are coalesced until either
/// `batch_threshold` descriptors are queued, the ring reaches backpressure, or the caller
/// invokes an explicit flush at the end of a burst.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct BatchDoorbellPolicy {
    batch_threshold: u32,
    ring_cap: usize,
}

impl BatchDoorbellPolicy {
    pub fn new(ring_cap: RingCapacity, batch_threshold: u32) -> Result<Self, SharedRingError> {
        let cap = ring_cap.cap();
        if batch_threshold == 0 || (batch_threshold as usize) > cap {
            return Err(SharedRingError::new(
                SharedRingErrorKind::InvalidDoorbellBatch,
                format!("doorbell batch_threshold must be in [1, {cap}], got {batch_threshold}"),
            ));
        }
        Ok(Self {
            batch_threshold,
            ring_cap: cap,
        })
    }

    pub const fn batch_threshold(self) -> u32 {
        self.batch_threshold
    }

    pub const fn ring_cap(self) -> usize {
        self.ring_cap
    }
}

/// Telemetry counters proving batched doorbell coalescing (`vm_exits_saved_ratio`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct DoorbellCoalescingStats {
    pub messages_submitted: u64,
    pub doorbell_kicks: u64,
    pub backpressure_stalls: u64,
}

impl DoorbellCoalescingStats {
    /// Fraction of per-message VM-exit doorbells eliminated by batching (`[0.0, 1.0)`).
    pub fn vm_exits_saved_ratio(&self) -> f64 {
        let DoorbellCoalescingStats {
            messages_submitted,
            doorbell_kicks,
            backpressure_stalls: _,
        } = *self;
        if messages_submitted == 0 {
            return 0.0;
        }
        let saved = messages_submitted.saturating_sub(doorbell_kicks);
        (saved as f64) / (messages_submitted as f64)
    }
}

/// Untrusted raw ring header (as observed across host<->guest shared memory) validated fail-closed
/// against [`RingCapacity`] and `noble_pcc_core::linear_ring` wrap invariants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct RawRingCursorHeader {
    pub cap: usize,
    pub mask: usize,
    pub prod_idx: u32,
    pub cons_idx: u32,
}

/// Validate a raw shared-memory ring cursor header fail-closed, returning `(RingCapacity, in_flight)`.
pub fn validate_raw_ring_header(
    header: &RawRingCursorHeader,
) -> Result<(RingCapacity, u32), SharedRingError> {
    let RawRingCursorHeader {
        cap,
        mask,
        prod_idx,
        cons_idx,
    } = *header;
    let ring_cap = RingCapacity::new(cap)?;
    if mask != ring_cap.mask() {
        return Err(SharedRingError::new(
            SharedRingErrorKind::CorruptedRingIndices,
            format!("ring mask 0x{mask:x} != expected 0x{:x}", ring_cap.mask()),
        ));
    }
    let in_flight = prod_idx.wrapping_sub(cons_idx);
    if (in_flight as usize) > ring_cap.cap() {
        return Err(SharedRingError::new(
            SharedRingErrorKind::CorruptedRingIndices,
            format!(
                "corrupted wrapping ring distance: prod_idx={prod_idx}, cons_idx={cons_idx}, in_flight={in_flight} > cap={}",
                ring_cap.cap()
            ),
        ));
    }
    Ok((ring_cap, in_flight))
}

/// Audit exact linear ownership conservation (`Producer + Consumer == cap`) and positional slot
/// ownership (`((i as u32).wrapping_sub(cons_idx) & mask) < in_flight` iff `Consumer`),
/// matching Verus-verified `noble_pcc_core::linear_ring::validate_ring_ownership`.
pub fn audit_linear_ring_ownership(
    header: &RawRingCursorHeader,
    owners: &[SlotOwner],
) -> Result<(), SharedRingError> {
    let (ring_cap, in_flight) = validate_raw_ring_header(header)?;
    let RawRingCursorHeader {
        cap,
        mask,
        prod_idx: _,
        cons_idx,
    } = *header;
    if owners.len() != cap {
        return Err(SharedRingError::new(
            SharedRingErrorKind::InvalidCapacity,
            format!("slot owner slice len {} != ring cap {cap}", owners.len()),
        ));
    }
    let mask_u32 = u32::try_from(mask).map_err(|_| {
        SharedRingError::new(
            SharedRingErrorKind::InvalidCapacity,
            "ring mask does not fit in u32",
        )
    })?;
    let mut cons_count: usize = 0;
    let mut prod_count: usize = 0;
    for (idx, owner) in owners.iter().enumerate() {
        let idx_u32 = u32::try_from(idx).map_err(|_| {
            SharedRingError::new(
                SharedRingErrorKind::InvalidCapacity,
                "slot index does not fit in u32",
            )
        })?;
        let dist = idx_u32.wrapping_sub(cons_idx) & mask_u32;
        let expected = if dist < in_flight {
            SlotOwner::Consumer
        } else {
            SlotOwner::Producer
        };
        if *owner != expected {
            return Err(SharedRingError::new(
                SharedRingErrorKind::OwnershipCorrupted,
                format!(
                    "slot {idx} owner {:?} != expected {:?} (dist={dist}, in_flight={in_flight})",
                    *owner, expected
                ),
            ));
        }
        match *owner {
            SlotOwner::Producer => prod_count = prod_count.saturating_add(1),
            SlotOwner::Consumer => cons_count = cons_count.saturating_add(1),
        }
    }
    if cons_count != (in_flight as usize) || prod_count.saturating_add(cons_count) != ring_cap.cap()
    {
        return Err(SharedRingError::new(
            SharedRingErrorKind::OwnershipCorrupted,
            format!(
                "linear ownership conservation violated: prod={prod_count}, cons={cons_count}, in_flight={in_flight}, cap={}",
                ring_cap.cap()
            ),
        ));
    }
    Ok(())
}

/// Fixed-layout shared-memory submission descriptor copied out ONCE before validation
/// (zero double-fetch).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct DescriptorSlot {
    pub offset: u64,
    pub len: u32,
    pub flags: u16,
    pub opcode: u16,
    pub aux_param: u64,
    pub tag_blake3_prefix: [u8; 8],
    pub seq: u32,
}

impl DescriptorSlot {
    /// Construct an authenticated submission descriptor binding ALL metadata fields and the
    /// exact arena payload bytes under [`RING_DESCRIPTOR_TAG_DOMAIN`].
    pub fn authenticated(
        offset: u64,
        len: u32,
        opcode: RingKernelOp,
        aux_param: u64,
        payload: &[u8],
    ) -> Result<Self, SharedRingError> {
        if payload.len() != (len as usize) {
            return Err(SharedRingError::new(
                SharedRingErrorKind::DescriptorOutOfBounds,
                format!(
                    "descriptor len {len} != supplied payload slice len {}",
                    payload.len()
                ),
            ));
        }
        let flags = DESC_FLAG_AUTHENTICATED_TAG;
        let raw_opcode = opcode.to_u16();
        let tag_blake3_prefix = compute_descriptor_tag_prefix(
            offset,
            len,
            flags,
            raw_opcode,
            aux_param,
            payload,
        );
        Ok(Self {
            offset,
            len,
            flags,
            opcode: raw_opcode,
            aux_param,
            tag_blake3_prefix,
            seq: 0,
        })
    }

    /// Construct an untagged submission descriptor for trusted read-only arena dispatch
    /// benchmarks (`RingSecurityPolicy::VerifyTagIfPresent` only).
    pub const fn untagged(
        offset: u64,
        len: u32,
        opcode: RingKernelOp,
        aux_param: u64,
    ) -> Self {
        Self {
            offset,
            len,
            flags: 0,
            opcode: opcode.to_u16(),
            aux_param,
            tag_blake3_prefix: [0u8; 8],
            seq: 0,
        }
    }
}

/// Constant-time 8-byte comparison preventing timing leaks on tag checks.
fn ct_eq_8(a: &[u8; 8], b: &[u8; 8]) -> bool {
    let mut diff = 0u8;
    for i in 0..8 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// Constant-time 32-byte comparison preventing timing leaks on BLAKE3 frame MAC checks.
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// Compute the canonical 8-byte domain-separated BLAKE3 tag prefix binding EVERY descriptor
/// metadata field plus the exact arena payload slice.
pub fn compute_descriptor_tag_prefix(
    offset: u64,
    len: u32,
    flags: u16,
    opcode: u16,
    aux_param: u64,
    payload: &[u8],
) -> [u8; 8] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(RING_DESCRIPTOR_TAG_DOMAIN);
    hasher.update(&offset.to_le_bytes());
    hasher.update(&len.to_le_bytes());
    hasher.update(&flags.to_le_bytes());
    hasher.update(&opcode.to_le_bytes());
    hasher.update(&aux_param.to_le_bytes());
    hasher.update(payload);
    let digest = hasher.finalize();
    let bytes = digest.as_bytes();
    [
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]
}

/// Sealed post-validation descriptor newtype (private fields, ZERO `Deserialize`, ZERO `Default`).
///
/// Minted SOLELY by [`validate_descriptor_for_arena`] after:
/// 1. Exhaustive field destructuring (zero `..` wildcards),
/// 2. Unknown flag rejection,
/// 3. Closed-enum `RingKernelOp` decoding,
/// 4. Pre-wrap checked `offset + len` via Verus-verified [`range_end_checked`],
/// 5. Strict arena upper-bound check (`end <= arena.len()`), and
/// 6. Constant-time `tag_blake3_prefix` verification according to [`RingSecurityPolicy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct ValidatedDescriptor {
    start: usize,
    end: usize,
    flags: u16,
    op: RingKernelOp,
    aux_param: u64,
    tag_blake3_prefix: [u8; 8],
    seq: u32,
}

impl ValidatedDescriptor {
    pub const fn start(&self) -> usize {
        self.start
    }

    pub const fn end(&self) -> usize {
        self.end
    }

    pub const fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }

    pub const fn is_empty(&self) -> bool {
        self.end == self.start
    }

    pub const fn flags(&self) -> u16 {
        self.flags
    }

    pub const fn op(&self) -> RingKernelOp {
        self.op
    }

    pub const fn aux_param(&self) -> u64 {
        self.aux_param
    }

    pub const fn tag_blake3_prefix(&self) -> [u8; 8] {
        self.tag_blake3_prefix
    }

    pub const fn seq(&self) -> u32 {
        self.seq
    }
}

/// Validate a private stack-copied [`DescriptorSlot`] against `arena` under `policy`,
/// returning a sealed [`ValidatedDescriptor`]. Zero double-fetch: `slot` is taken by value.
pub fn validate_descriptor_for_arena(
    slot: DescriptorSlot,
    arena: &[u8],
    policy: RingSecurityPolicy,
) -> Result<ValidatedDescriptor, SharedRingError> {
    let DescriptorSlot {
        offset,
        len,
        flags,
        opcode,
        aux_param,
        tag_blake3_prefix,
        seq,
    } = slot;

    if (flags & !DESC_FLAG_ALLOWED_MASK) != 0 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::UnknownFlags,
            format!("descriptor has unknown flag bits: 0x{flags:04x}"),
        ));
    }

    let op = RingKernelOp::from_u16(opcode).map_err(|kind| {
        SharedRingError::new(kind, format!("unknown descriptor opcode {opcode}"))
    })?;

    let len_u64 = u64::from(len);
    let end_u64 = range_end_checked(offset, len_u64).ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::DescriptorOffsetOverflow,
            format!("descriptor offset={offset} + len={len} overflowed u64"),
        )
    })?;

    let arena_len_u64 = u64::try_from(arena.len()).map_err(|_| {
        SharedRingError::new(
            SharedRingErrorKind::DescriptorOutOfBounds,
            "arena length does not fit in u64",
        )
    })?;
    if end_u64 > arena_len_u64 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::DescriptorOutOfBounds,
            format!("descriptor range [{offset}, {end_u64}) exceeds arena len {arena_len_u64}"),
        ));
    }

    let start = usize::try_from(offset).map_err(|_| {
        SharedRingError::new(
            SharedRingErrorKind::DescriptorOutOfBounds,
            format!("descriptor offset {offset} does not fit in usize"),
        )
    })?;
    let end = usize::try_from(end_u64).map_err(|_| {
        SharedRingError::new(
            SharedRingErrorKind::DescriptorOutOfBounds,
            format!("descriptor end {end_u64} does not fit in usize"),
        )
    })?;

    let slice = arena.get(start..end).ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::DescriptorOutOfBounds,
            format!("arena slice [{start}, {end}) out of bounds"),
        )
    })?;

    let has_tag = (flags & DESC_FLAG_AUTHENTICATED_TAG) != 0;
    match policy {
        RingSecurityPolicy::RequireAuthenticatedTag => {
            if !has_tag {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::MissingAuthenticationTag,
                    "policy requires DESC_FLAG_AUTHENTICATED_TAG on every descriptor",
                ));
            }
            let expected =
                compute_descriptor_tag_prefix(offset, len, flags, opcode, aux_param, slice);
            if !ct_eq_8(&tag_blake3_prefix, &expected) {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::PayloadTagMismatch,
                    "descriptor tag_blake3_prefix mismatch (payload or header tampered)",
                ));
            }
        }
        RingSecurityPolicy::VerifyTagIfPresent => {
            if has_tag {
                let expected =
                    compute_descriptor_tag_prefix(offset, len, flags, opcode, aux_param, slice);
                if !ct_eq_8(&tag_blake3_prefix, &expected) {
                    return Err(SharedRingError::new(
                        SharedRingErrorKind::PayloadTagMismatch,
                        "descriptor tag_blake3_prefix mismatch (payload or header tampered)",
                    ));
                }
            }
        }
    }

    Ok(ValidatedDescriptor {
        start,
        end,
        flags,
        op,
        aux_param,
        tag_blake3_prefix,
        seq,
    })
}

/// Fixed-layout completion entry written to `CQ` with zero heap allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct CompletionSlot {
    pub seq: u32,
    pub status: u32,
    pub flags: u16,
    pub opcode: u16,
    pub bytes_processed: u32,
    pub result_u64: u64,
    pub digest: [u8; 32],
}

impl CompletionSlot {
    pub const fn zeroed() -> Self {
        Self {
            seq: 0,
            status: COMP_STATUS_OK,
            flags: 0,
            opcode: 0,
            bytes_processed: 0,
            result_u64: 0,
            digest: [0u8; 32],
        }
    }

    /// Construct an error completion slot preserving the originating `seq` and `opcode`.
    pub const fn error(seq: u32, opcode: u16) -> Self {
        Self {
            seq,
            status: COMP_STATUS_ERR,
            flags: 0,
            opcode,
            bytes_processed: 0,
            result_u64: 0,
            digest: [0u8; 32],
        }
    }
}

/// Exact RFC 1950 Adler-32 matching `kernels/crypto/adler32_swar.nssa` with deferred modulo
/// chunks (`NMAX = 5552`) and zero heap allocation.
pub fn verified_adler32(data: &[u8], init_adler: u64) -> Result<u32, SharedRingError> {
    if data.len() > ADLER32_MAX_LEN {
        return Err(SharedRingError::new(
            SharedRingErrorKind::InvalidKernelParams,
            format!("Adler32 input len {} exceeds max {ADLER32_MAX_LEN}", data.len()),
        ));
    }
    let init_u32 = u32::try_from(init_adler).map_err(|_| {
        SharedRingError::new(
            SharedRingErrorKind::InvalidKernelParams,
            format!("Adler32 init_adler 0x{init_adler:x} exceeds u32::MAX"),
        )
    })?;
    let mut s1: u32 = init_u32 & 0xFFFF;
    if s1 >= ADLER32_MODULUS {
        s1 = s1.saturating_sub(ADLER32_MODULUS);
    }
    let mut s2: u32 = (init_u32 >> 16) & 0xFFFF;
    if s2 >= ADLER32_MODULUS {
        s2 = s2.saturating_sub(ADLER32_MODULUS);
    }

    for chunk in data.chunks(ADLER32_NMAX) {
        for &byte in chunk {
            s1 = s1.wrapping_add(u32::from(byte));
            s2 = s2.wrapping_add(s1);
        }
        s1 %= ADLER32_MODULUS;
        s2 %= ADLER32_MODULUS;
    }

    Ok((s2 << 16) | s1)
}

/// Exact `LiteralFind` matching `kernels/search/literal_find.nssa`:
/// - `1 <= needle.len() <= 64`,
/// - `haystack.len() <= 65536`,
/// - returns `Ok(Some(first_match_offset))` or `Ok(None)`,
/// - zero heap allocation, first-byte + last-byte prefilter.
pub fn verified_literal_find(
    needle: &[u8],
    haystack: &[u8],
) -> Result<Option<usize>, SharedRingError> {
    let nlen = needle.len();
    if nlen == 0 || nlen > LITERAL_FIND_MAX_NEEDLE_LEN {
        return Err(SharedRingError::new(
            SharedRingErrorKind::InvalidKernelParams,
            format!(
                "LiteralFind needle length must be in [1, {LITERAL_FIND_MAX_NEEDLE_LEN}], got {nlen}"
            ),
        ));
    }
    if haystack.len() > LITERAL_FIND_MAX_HAYSTACK_LEN {
        return Err(SharedRingError::new(
            SharedRingErrorKind::InvalidKernelParams,
            format!(
                "LiteralFind haystack length {} exceeds max {LITERAL_FIND_MAX_HAYSTACK_LEN}",
                haystack.len()
            ),
        ));
    }
    if nlen > haystack.len() {
        return Ok(None);
    }
    let first = needle[0];
    let last = needle[nlen.saturating_sub(1)];
    let span = nlen.saturating_sub(1);
    let max_start = haystack.len().saturating_sub(nlen);

    if nlen == 1 {
        for (i, &b) in haystack.iter().enumerate() {
            if b == first {
                return Ok(Some(i));
            }
        }
        return Ok(None);
    }

    let middle = &needle[1..span];
    for start in 0..=max_start {
        if haystack[start] == first && haystack[start.saturating_add(span)] == last {
            let mid_start = start.saturating_add(1);
            let mid_end = start.saturating_add(span);
            if let Some(cand) = haystack.get(mid_start..mid_end) {
                if cand == middle {
                    return Ok(Some(start));
                }
            }
        }
    }
    Ok(None)
}

/// Execute a verified [`RingKernelOp`] directly over a payload slice with ZERO intermediate heap
/// allocation.
pub fn execute_ring_kernel_op(
    op: RingKernelOp,
    aux_param: u64,
    seq: u32,
    payload: &[u8],
) -> Result<CompletionSlot, SharedRingError> {
    let bytes_processed = u32::try_from(payload.len()).map_err(|_| {
        SharedRingError::new(
            SharedRingErrorKind::DescriptorOutOfBounds,
            format!("payload len {} exceeds u32::MAX", payload.len()),
        )
    })?;
    match op {
        RingKernelOp::Adler32 => {
            let checksum = verified_adler32(payload, aux_param)?;
            Ok(CompletionSlot {
                seq,
                status: COMP_STATUS_OK,
                flags: COMP_FLAG_OK,
                opcode: op.to_u16(),
                bytes_processed,
                result_u64: u64::from(checksum),
                digest: [0u8; 32],
            })
        }
        RingKernelOp::Blake3Hash => {
            let digest = *blake3::hash(payload).as_bytes();
            let prefix = u64::from_le_bytes([
                digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6],
                digest[7],
            ]);
            Ok(CompletionSlot {
                seq,
                status: COMP_STATUS_OK,
                flags: COMP_FLAG_OK,
                opcode: op.to_u16(),
                bytes_processed,
                result_u64: prefix,
                digest,
            })
        }
        RingKernelOp::LiteralFind => {
            let needle_len = usize::try_from(aux_param).map_err(|_| {
                SharedRingError::new(
                    SharedRingErrorKind::InvalidKernelParams,
                    format!("LiteralFind needle_len {aux_param} does not fit in usize"),
                )
            })?;
            if needle_len == 0
                || needle_len > LITERAL_FIND_MAX_NEEDLE_LEN
                || needle_len > payload.len()
            {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::InvalidKernelParams,
                    format!(
                        "LiteralFind needle_len={needle_len} invalid for payload len={}",
                        payload.len()
                    ),
                ));
            }
            let (needle, haystack) = payload.split_at(needle_len);
            let found = verified_literal_find(needle, haystack)?;
            let (result_u64, flags) = match found {
                Some(pos) => {
                    let pos_u64 = u64::try_from(pos).map_err(|_| {
                        SharedRingError::new(
                            SharedRingErrorKind::InvalidKernelParams,
                            "match offset does not fit in u64",
                        )
                    })?;
                    (pos_u64, COMP_FLAG_OK | COMP_FLAG_MATCH_FOUND)
                }
                None => (LITERAL_FIND_NOT_FOUND, COMP_FLAG_OK),
            };
            Ok(CompletionSlot {
                seq,
                status: COMP_STATUS_OK,
                flags,
                opcode: op.to_u16(),
                bytes_processed,
                result_u64,
                digest: [0u8; 32],
            })
        }
        RingKernelOp::Echo => {
            let digest = *blake3::hash(payload).as_bytes();
            Ok(CompletionSlot {
                seq,
                status: COMP_STATUS_OK,
                flags: COMP_FLAG_OK,
                opcode: op.to_u16(),
                bytes_processed,
                result_u64: u64::from(bytes_processed),
                digest,
            })
        }
    }
}

/// Dispatch a sealed [`ValidatedDescriptor`] directly over `arena` with zero intermediate heap
/// allocation.
pub fn dispatch_validated_descriptor(
    validated: &ValidatedDescriptor,
    arena: &[u8],
) -> Result<CompletionSlot, SharedRingError> {
    let ValidatedDescriptor {
        start,
        end,
        flags: _,
        op,
        aux_param,
        tag_blake3_prefix: _,
        seq,
    } = *validated;
    let payload = arena.get(start..end).ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::DescriptorOutOfBounds,
            format!("validated slice [{start}, {end}) out of bounds for arena len {}", arena.len()),
        )
    })?;
    execute_ring_kernel_op(op, aux_param, seq, payload)
}

/// Zero-allocation echo copy helper when the caller supplies a destination slice.
pub fn dispatch_echo_into(
    validated: &ValidatedDescriptor,
    arena: &[u8],
    out_buf: &mut [u8],
) -> Result<CompletionSlot, SharedRingError> {
    let ValidatedDescriptor {
        start,
        end,
        flags: _,
        op,
        aux_param,
        tag_blake3_prefix: _,
        seq,
    } = *validated;
    if op != RingKernelOp::Echo {
        return Err(SharedRingError::new(
            SharedRingErrorKind::InvalidKernelParams,
            format!("dispatch_echo_into requires RingKernelOp::Echo, got {op:?}"),
        ));
    }
    let payload = arena.get(start..end).ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::DescriptorOutOfBounds,
            format!("validated slice [{start}, {end}) out of bounds for arena len {}", arena.len()),
        )
    })?;
    let out_len = out_buf.len();
    let dst = out_buf.get_mut(..payload.len()).ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::OutputBufferTooSmall,
            format!(
                "echo output buffer len {out_len} < payload len {}",
                payload.len()
            ),
        )
    })?;
    dst.copy_from_slice(payload);
    execute_ring_kernel_op(op, aux_param, seq, payload)
}

// ============================================================================
// Lock-Free Multi-Threaded Shared-Memory SPSC Ring Pair (SQ + CQ)
// ============================================================================

/// Cache-line-padded atomic cursor preventing false sharing between producer and consumer cores.
#[repr(align(64))]
#[derive(Debug)]
struct CachePaddedAtomicU32 {
    value: AtomicU32,
}

impl CachePaddedAtomicU32 {
    const fn new(v: u32) -> Self {
        Self {
            value: AtomicU32::new(v),
        }
    }
}

/// Cache-line-padded atomic doorbell counter modeling host<->guest notification kicks.
#[repr(align(64))]
#[derive(Debug)]
struct CachePaddedAtomicU64 {
    value: AtomicU64,
}

impl CachePaddedAtomicU64 {
    const fn new(v: u64) -> Self {
        Self {
            value: AtomicU64::new(v),
        }
    }
}

/// Cache-line-aligned lock-free atomic submission descriptor slot (`SQ`).
///
/// Every consumer read copies all fields out once into a stack-local [`DescriptorSlot`]
/// (zero double-fetch).
#[repr(align(64))]
#[derive(Debug)]
struct AtomicDescriptorSlot {
    owner: AtomicU8,
    flags: AtomicU16,
    opcode: AtomicU16,
    len: AtomicU32,
    seq: AtomicU32,
    offset: AtomicU64,
    aux_param: AtomicU64,
    tag_u64: AtomicU64,
}

impl AtomicDescriptorSlot {
    const fn new_producer_owned() -> Self {
        Self {
            owner: AtomicU8::new(SlotOwner::Producer.to_u8()),
            flags: AtomicU16::new(0),
            opcode: AtomicU16::new(0),
            len: AtomicU32::new(0),
            seq: AtomicU32::new(0),
            offset: AtomicU64::new(0),
            aux_param: AtomicU64::new(0),
            tag_u64: AtomicU64::new(0),
        }
    }

    fn write_and_release(&self, slot: DescriptorSlot) {
        let DescriptorSlot {
            offset,
            len,
            flags,
            opcode,
            aux_param,
            tag_blake3_prefix,
            seq,
        } = slot;
        self.offset.store(offset, Ordering::Relaxed);
        self.len.store(len, Ordering::Relaxed);
        self.flags.store(flags, Ordering::Relaxed);
        self.opcode.store(opcode, Ordering::Relaxed);
        self.aux_param.store(aux_param, Ordering::Relaxed);
        self.tag_u64
            .store(u64::from_le_bytes(tag_blake3_prefix), Ordering::Relaxed);
        self.seq.store(seq, Ordering::Relaxed);
        self.owner
            .store(SlotOwner::Consumer.to_u8(), Ordering::Release);
    }

    /// Strict single copy-out from shared memory into a private stack-local [`DescriptorSlot`].
    fn copy_out_once(&self) -> DescriptorSlot {
        let offset = self.offset.load(Ordering::Relaxed);
        let len = self.len.load(Ordering::Relaxed);
        let flags = self.flags.load(Ordering::Relaxed);
        let opcode = self.opcode.load(Ordering::Relaxed);
        let aux_param = self.aux_param.load(Ordering::Relaxed);
        let tag_blake3_prefix = self.tag_u64.load(Ordering::Relaxed).to_le_bytes();
        let seq = self.seq.load(Ordering::Relaxed);
        DescriptorSlot {
            offset,
            len,
            flags,
            opcode,
            aux_param,
            tag_blake3_prefix,
            seq,
        }
    }
}

/// Cache-line-aligned lock-free atomic completion slot (`CQ`).
#[repr(align(64))]
#[derive(Debug)]
struct AtomicCompletionSlot {
    owner: AtomicU8,
    flags: AtomicU16,
    opcode: AtomicU16,
    seq: AtomicU32,
    status: AtomicU32,
    bytes_processed: AtomicU32,
    result_u64: AtomicU64,
    digest_words: [AtomicU64; 4],
}

impl AtomicCompletionSlot {
    const fn new_producer_owned() -> Self {
        Self {
            owner: AtomicU8::new(SlotOwner::Producer.to_u8()),
            flags: AtomicU16::new(0),
            opcode: AtomicU16::new(0),
            seq: AtomicU32::new(0),
            status: AtomicU32::new(COMP_STATUS_OK),
            bytes_processed: AtomicU32::new(0),
            result_u64: AtomicU64::new(0),
            digest_words: [
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
            ],
        }
    }

    fn write_and_release(&self, slot: CompletionSlot) {
        let CompletionSlot {
            seq,
            status,
            flags,
            opcode,
            bytes_processed,
            result_u64,
            digest,
        } = slot;
        self.seq.store(seq, Ordering::Relaxed);
        self.status.store(status, Ordering::Relaxed);
        self.flags.store(flags, Ordering::Relaxed);
        self.opcode.store(opcode, Ordering::Relaxed);
        self.bytes_processed
            .store(bytes_processed, Ordering::Relaxed);
        self.result_u64.store(result_u64, Ordering::Relaxed);
        let w0 = u64::from_le_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]);
        let w1 = u64::from_le_bytes([
            digest[8], digest[9], digest[10], digest[11], digest[12], digest[13], digest[14],
            digest[15],
        ]);
        let w2 = u64::from_le_bytes([
            digest[16], digest[17], digest[18], digest[19], digest[20], digest[21], digest[22],
            digest[23],
        ]);
        let w3 = u64::from_le_bytes([
            digest[24], digest[25], digest[26], digest[27], digest[28], digest[29], digest[30],
            digest[31],
        ]);
        self.digest_words[0].store(w0, Ordering::Relaxed);
        self.digest_words[1].store(w1, Ordering::Relaxed);
        self.digest_words[2].store(w2, Ordering::Relaxed);
        self.digest_words[3].store(w3, Ordering::Relaxed);
        self.owner
            .store(SlotOwner::Consumer.to_u8(), Ordering::Release);
    }

    fn copy_out_once(&self) -> CompletionSlot {
        let seq = self.seq.load(Ordering::Relaxed);
        let status = self.status.load(Ordering::Relaxed);
        let flags = self.flags.load(Ordering::Relaxed);
        let opcode = self.opcode.load(Ordering::Relaxed);
        let bytes_processed = self.bytes_processed.load(Ordering::Relaxed);
        let result_u64 = self.result_u64.load(Ordering::Relaxed);
        let b0 = self.digest_words[0].load(Ordering::Relaxed).to_le_bytes();
        let b1 = self.digest_words[1].load(Ordering::Relaxed).to_le_bytes();
        let b2 = self.digest_words[2].load(Ordering::Relaxed).to_le_bytes();
        let b3 = self.digest_words[3].load(Ordering::Relaxed).to_le_bytes();
        let digest = [
            b0[0], b0[1], b0[2], b0[3], b0[4], b0[5], b0[6], b0[7], b1[0], b1[1], b1[2], b1[3],
            b1[4], b1[5], b1[6], b1[7], b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7],
            b3[0], b3[1], b3[2], b3[3], b3[4], b3[5], b3[6], b3[7],
        ];
        CompletionSlot {
            seq,
            status,
            flags,
            opcode,
            bytes_processed,
            result_u64,
            digest,
        }
    }
}

/// Shared memory backing a bidirectional zero-VM-exit `SQ` + `CQ` SPSC ring pair plus read-only
/// zero-copy DMA payload arena.
#[derive(Debug)]
struct SharedRingPairState {
    cap: RingCapacity,
    policy: RingSecurityPolicy,
    arena: Arc<[u8]>,
    // Submission Queue (Host -> Guest)
    sq_prod_idx: CachePaddedAtomicU32,
    sq_cons_idx: CachePaddedAtomicU32,
    sq_doorbell_kicks: CachePaddedAtomicU64,
    sq_slots: Box<[AtomicDescriptorSlot]>,
    // Completion Queue (Guest -> Host)
    cq_prod_idx: CachePaddedAtomicU32,
    cq_cons_idx: CachePaddedAtomicU32,
    cq_doorbell_kicks: CachePaddedAtomicU64,
    cq_slots: Box<[AtomicCompletionSlot]>,
}

/// Host endpoint of the zero-VM-exit shared-memory SPSC ring pair (`SQ` producer + `CQ` consumer).
#[derive(Debug)]
pub struct HostRingEndpoint {
    shared: Arc<SharedRingPairState>,
    sq_policy: BatchDoorbellPolicy,
    sq_local_prod: u32,
    sq_cached_cons: u32,
    sq_pending_doorbell: u32,
    sq_messages_submitted: u64,
    sq_backpressure_stalls: u64,
    cq_local_cons: u32,
    cq_cached_prod: u32,
    cq_pending_release: u32,
    cq_release_threshold: u32,
}

/// Guest/MicroVM worker endpoint of the zero-VM-exit shared-memory SPSC ring pair
/// (`SQ` consumer + `CQ` producer).
#[derive(Debug)]
pub struct GuestRingEndpoint {
    shared: Arc<SharedRingPairState>,
    cq_policy: BatchDoorbellPolicy,
    sq_local_cons: u32,
    sq_cached_prod: u32,
    sq_pending_release: u32,
    sq_release_threshold: u32,
    cq_local_prod: u32,
    cq_cached_cons: u32,
    cq_pending_doorbell: u32,
    cq_messages_submitted: u64,
    cq_backpressure_stalls: u64,
}

/// Create a paired lock-free zero-VM-exit host<->guest SPSC ring pair (`SQ` + `CQ`) sharing
/// `arena` with explicit initial wrapping cursor `initial_cursor` (normally `0`; also allows
/// deterministic `u32::MAX` wraparound testing without backdoors).
pub fn create_shared_spsc_ring_pair_with_cursor(
    cap: RingCapacity,
    doorbell_policy: BatchDoorbellPolicy,
    security_policy: RingSecurityPolicy,
    arena: Arc<[u8]>,
    initial_cursor: u32,
) -> Result<(HostRingEndpoint, GuestRingEndpoint), SharedRingError> {
    if doorbell_policy.ring_cap() != cap.cap() {
        return Err(SharedRingError::new(
            SharedRingErrorKind::InvalidDoorbellBatch,
            format!(
                "doorbell policy ring_cap {} != ring capacity {}",
                doorbell_policy.ring_cap(),
                cap.cap()
            ),
        ));
    }

    let mut sq_vec = Vec::with_capacity(cap.cap());
    let mut cq_vec = Vec::with_capacity(cap.cap());
    for _ in 0..cap.cap() {
        sq_vec.push(AtomicDescriptorSlot::new_producer_owned());
        cq_vec.push(AtomicCompletionSlot::new_producer_owned());
    }

    let shared = Arc::new(SharedRingPairState {
        cap,
        policy: security_policy,
        arena,
        sq_prod_idx: CachePaddedAtomicU32::new(initial_cursor),
        sq_cons_idx: CachePaddedAtomicU32::new(initial_cursor),
        sq_doorbell_kicks: CachePaddedAtomicU64::new(0),
        sq_slots: sq_vec.into_boxed_slice(),
        cq_prod_idx: CachePaddedAtomicU32::new(initial_cursor),
        cq_cons_idx: CachePaddedAtomicU32::new(initial_cursor),
        cq_doorbell_kicks: CachePaddedAtomicU64::new(0),
        cq_slots: cq_vec.into_boxed_slice(),
    });

    let batch = doorbell_policy.batch_threshold();
    let host = HostRingEndpoint {
        shared: Arc::clone(&shared),
        sq_policy: doorbell_policy,
        sq_local_prod: initial_cursor,
        sq_cached_cons: initial_cursor,
        sq_pending_doorbell: 0,
        sq_messages_submitted: 0,
        sq_backpressure_stalls: 0,
        cq_local_cons: initial_cursor,
        cq_cached_prod: initial_cursor,
        cq_pending_release: 0,
        cq_release_threshold: batch,
    };
    let guest = GuestRingEndpoint {
        shared,
        cq_policy: doorbell_policy,
        sq_local_cons: initial_cursor,
        sq_cached_prod: initial_cursor,
        sq_pending_release: 0,
        sq_release_threshold: batch,
        cq_local_prod: initial_cursor,
        cq_cached_cons: initial_cursor,
        cq_pending_doorbell: 0,
        cq_messages_submitted: 0,
        cq_backpressure_stalls: 0,
    };
    Ok((host, guest))
}

/// Create a paired lock-free zero-VM-exit host<->guest SPSC ring pair starting at cursor `0`.
pub fn create_shared_spsc_ring_pair(
    cap: RingCapacity,
    doorbell_policy: BatchDoorbellPolicy,
    security_policy: RingSecurityPolicy,
    arena: Arc<[u8]>,
) -> Result<(HostRingEndpoint, GuestRingEndpoint), SharedRingError> {
    create_shared_spsc_ring_pair_with_cursor(cap, doorbell_policy, security_policy, arena, 0)
}

impl HostRingEndpoint {
    pub fn capacity(&self) -> RingCapacity {
        self.shared.cap
    }

    pub fn arena(&self) -> &[u8] {
        &self.shared.arena
    }

    /// Submit one descriptor into `SQ`, coalescing doorbell publication per [`BatchDoorbellPolicy`].
    ///
    /// Never overwrites an unread slot: returns `Err(RingFull)` on backpressure after flushing
    /// any pending batch doorbell so the consumer can drain.
    pub fn try_submit(&mut self, mut descriptor: DescriptorSlot) -> Result<u32, SharedRingError> {
        let cap = self.shared.cap;
        let mut in_flight = self.sq_local_prod.wrapping_sub(self.sq_cached_cons);
        if (in_flight as usize) >= cap.cap() {
            if self.sq_pending_doorbell > 0 {
                self.flush_sq_doorbell();
            }
            self.sq_cached_cons = self.shared.sq_cons_idx.value.load(Ordering::Acquire);
            in_flight = self.sq_local_prod.wrapping_sub(self.sq_cached_cons);
            if (in_flight as usize) > cap.cap() {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::CorruptedRingIndices,
                    format!(
                        "SQ corrupted wrapping distance: prod={}, cons={}, in_flight={in_flight} > cap={}",
                        self.sq_local_prod,
                        self.sq_cached_cons,
                        cap.cap()
                    ),
                ));
            }
            if (in_flight as usize) >= cap.cap() {
                self.sq_backpressure_stalls = self.sq_backpressure_stalls.saturating_add(1);
                return Err(SharedRingError::new(
                    SharedRingErrorKind::RingFull,
                    "SQ ring full (backpressure active; unread slots preserved)",
                ));
            }
        }

        let slot_idx = cap.slot_index(self.sq_local_prod);
        let slot = self.shared.sq_slots.get(slot_idx).ok_or_else(|| {
            SharedRingError::new(
                SharedRingErrorKind::InvalidCapacity,
                format!("SQ slot index {slot_idx} out of range"),
            )
        })?;
        let owner = SlotOwner::from_u8(slot.owner.load(Ordering::Acquire)).map_err(|kind| {
            SharedRingError::new(kind, "SQ slot carries corrupted ownership tag")
        })?;
        if owner != SlotOwner::Producer {
            return Err(SharedRingError::new(
                SharedRingErrorKind::SlotNotOwnedByProducer,
                format!("SQ slot {slot_idx} not owned by Producer"),
            ));
        }

        let seq = self.sq_local_prod;
        descriptor.seq = seq;
        slot.write_and_release(descriptor);
        self.sq_local_prod = self.sq_local_prod.wrapping_add(1);
        self.sq_messages_submitted = self.sq_messages_submitted.saturating_add(1);
        self.sq_pending_doorbell = self.sq_pending_doorbell.saturating_add(1);

        if self.sq_pending_doorbell >= self.sq_policy.batch_threshold() {
            self.flush_sq_doorbell();
        }
        Ok(seq)
    }

    /// Publish any pending `SQ` descriptors and ring the host->guest doorbell once.
    pub fn flush_sq_doorbell(&mut self) {
        if self.sq_pending_doorbell > 0 {
            self.shared
                .sq_prod_idx
                .value
                .store(self.sq_local_prod, Ordering::Release);
            self.shared
                .sq_doorbell_kicks
                .value
                .fetch_add(1, Ordering::Relaxed);
            self.sq_pending_doorbell = 0;
        }
    }

    /// Try to consume one completion from `CQ` (strict single copy-out, batched cursor release).
    pub fn try_recv_completion(&mut self) -> Result<CompletionSlot, SharedRingError> {
        let cap = self.shared.cap;
        let mut available = self.cq_cached_prod.wrapping_sub(self.cq_local_cons);
        if available == 0 {
            if self.cq_pending_release > 0 {
                self.flush_cq_release();
            }
            self.cq_cached_prod = self.shared.cq_prod_idx.value.load(Ordering::Acquire);
            available = self.cq_cached_prod.wrapping_sub(self.cq_local_cons);
            if (available as usize) > cap.cap() {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::CorruptedRingIndices,
                    format!(
                        "CQ corrupted wrapping distance: prod={}, cons={}, in_flight={available} > cap={}",
                        self.cq_cached_prod,
                        self.cq_local_cons,
                        cap.cap()
                    ),
                ));
            }
            if available == 0 {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::RingEmpty,
                    "CQ ring empty",
                ));
            }
        }

        let slot_idx = cap.slot_index(self.cq_local_cons);
        let slot = self.shared.cq_slots.get(slot_idx).ok_or_else(|| {
            SharedRingError::new(
                SharedRingErrorKind::InvalidCapacity,
                format!("CQ slot index {slot_idx} out of range"),
            )
        })?;
        let owner = SlotOwner::from_u8(slot.owner.load(Ordering::Acquire)).map_err(|kind| {
            SharedRingError::new(kind, "CQ slot carries corrupted ownership tag")
        })?;
        if owner != SlotOwner::Consumer {
            return Err(SharedRingError::new(
                SharedRingErrorKind::SlotNotOwnedByConsumer,
                format!("CQ slot {slot_idx} not owned by Consumer"),
            ));
        }

        let completion = slot.copy_out_once();
        slot.owner
            .store(SlotOwner::Producer.to_u8(), Ordering::Release);
        self.cq_local_cons = self.cq_local_cons.wrapping_add(1);
        self.cq_pending_release = self.cq_pending_release.saturating_add(1);

        if self.cq_pending_release >= self.cq_release_threshold {
            self.flush_cq_release();
        }
        Ok(completion)
    }

    /// Publish consumed `CQ` slots back to the guest producer.
    pub fn flush_cq_release(&mut self) {
        if self.cq_pending_release > 0 {
            self.shared
                .cq_cons_idx
                .value
                .store(self.cq_local_cons, Ordering::Release);
            self.cq_pending_release = 0;
        }
    }

    /// Snapshot doorbell coalescing statistics for `SQ`.
    pub fn sq_doorbell_stats(&self) -> DoorbellCoalescingStats {
        DoorbellCoalescingStats {
            messages_submitted: self.sq_messages_submitted,
            doorbell_kicks: self.shared.sq_doorbell_kicks.value.load(Ordering::Relaxed),
            backpressure_stalls: self.sq_backpressure_stalls,
        }
    }

    /// Snapshot raw `SQ` cursor header and slot owners for ownership conservation auditing
    /// (valid when quiescent / after flush).
    pub fn snapshot_sq_for_audit(&self) -> Result<(RawRingCursorHeader, Vec<SlotOwner>), SharedRingError> {
        let cap = self.shared.cap;
        let header = RawRingCursorHeader {
            cap: cap.cap(),
            mask: cap.mask(),
            prod_idx: self.shared.sq_prod_idx.value.load(Ordering::Acquire),
            cons_idx: self.shared.sq_cons_idx.value.load(Ordering::Acquire),
        };
        let mut owners = Vec::with_capacity(cap.cap());
        for slot in self.shared.sq_slots.iter() {
            let owner = SlotOwner::from_u8(slot.owner.load(Ordering::Acquire)).map_err(|kind| {
                SharedRingError::new(kind, "SQ slot carries corrupted ownership tag")
            })?;
            owners.push(owner);
        }
        Ok((header, owners))
    }
}

impl GuestRingEndpoint {
    pub fn capacity(&self) -> RingCapacity {
        self.shared.cap
    }

    /// Consume one `SQ` descriptor (single copy-out -> validate -> dispatch) and submit its
    /// [`CompletionSlot`] into `CQ`.
    ///
    /// On descriptor validation/tamper failure, the `SQ` slot is still cleanly released back
    /// to `Producer` ownership (preserving linear conservation) and the fail-closed error is
    /// returned to the caller.
    pub fn try_poll_and_dispatch_one(&mut self) -> Result<CompletionSlot, SharedRingError> {
        let cap = self.shared.cap;
        let mut available = self.sq_cached_prod.wrapping_sub(self.sq_local_cons);
        if available == 0 {
            if self.sq_pending_release > 0 {
                self.flush_sq_release();
            }
            self.sq_cached_prod = self.shared.sq_prod_idx.value.load(Ordering::Acquire);
            available = self.sq_cached_prod.wrapping_sub(self.sq_local_cons);
            if (available as usize) > cap.cap() {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::CorruptedRingIndices,
                    format!(
                        "SQ corrupted wrapping distance: prod={}, cons={}, in_flight={available} > cap={}",
                        self.sq_cached_prod,
                        self.sq_local_cons,
                        cap.cap()
                    ),
                ));
            }
            if available == 0 {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::RingEmpty,
                    "SQ ring empty",
                ));
            }
        }

        // Ensure CQ has space BEFORE consuming from SQ so no descriptor is ever dropped on CQ
        // backpressure.
        let mut cq_in_flight = self.cq_local_prod.wrapping_sub(self.cq_cached_cons);
        if (cq_in_flight as usize) >= cap.cap() {
            if self.cq_pending_doorbell > 0 {
                self.flush_cq_doorbell();
            }
            self.cq_cached_cons = self.shared.cq_cons_idx.value.load(Ordering::Acquire);
            cq_in_flight = self.cq_local_prod.wrapping_sub(self.cq_cached_cons);
            if (cq_in_flight as usize) > cap.cap() {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::CorruptedRingIndices,
                    format!(
                        "CQ corrupted wrapping distance: prod={}, cons={}, in_flight={cq_in_flight} > cap={}",
                        self.cq_local_prod,
                        self.cq_cached_cons,
                        cap.cap()
                    ),
                ));
            }
            if (cq_in_flight as usize) >= cap.cap() {
                self.cq_backpressure_stalls = self.cq_backpressure_stalls.saturating_add(1);
                return Err(SharedRingError::new(
                    SharedRingErrorKind::RingFull,
                    "CQ ring full (backpressure active)",
                ));
            }
        }

        let sq_slot_idx = cap.slot_index(self.sq_local_cons);
        let sq_slot = self.shared.sq_slots.get(sq_slot_idx).ok_or_else(|| {
            SharedRingError::new(
                SharedRingErrorKind::InvalidCapacity,
                format!("SQ slot index {sq_slot_idx} out of range"),
            )
        })?;
        let sq_owner =
            SlotOwner::from_u8(sq_slot.owner.load(Ordering::Acquire)).map_err(|kind| {
                SharedRingError::new(kind, "SQ slot carries corrupted ownership tag")
            })?;
        if sq_owner != SlotOwner::Consumer {
            return Err(SharedRingError::new(
                SharedRingErrorKind::SlotNotOwnedByConsumer,
                format!("SQ slot {sq_slot_idx} not owned by Consumer"),
            ));
        }

        // Strict single copy-out (ZERO double-fetch!).
        let expected_seq = self.sq_local_cons;
        let copied_desc = sq_slot.copy_out_once();
        sq_slot
            .owner
            .store(SlotOwner::Producer.to_u8(), Ordering::Release);
        self.sq_local_cons = self.sq_local_cons.wrapping_add(1);
        self.sq_pending_release = self.sq_pending_release.saturating_add(1);
        if self.sq_pending_release >= self.sq_release_threshold {
            self.flush_sq_release();
        }
        if copied_desc.seq != expected_seq {
            self.flush_sq_release();
            return Err(SharedRingError::new(
                SharedRingErrorKind::CorruptedRingIndices,
                format!(
                    "SQ descriptor seq {} != expected consumer cursor {expected_seq}",
                    copied_desc.seq
                ),
            ));
        }

        // Validate private copy ONLY, then dispatch zero-allocation verified kernel.
        let validated = match validate_descriptor_for_arena(
            copied_desc,
            &self.shared.arena,
            self.shared.policy,
        ) {
            Ok(v) => v,
            Err(err) => {
                self.flush_sq_release();
                return Err(err);
            }
        };
        let completion = match dispatch_validated_descriptor(&validated, &self.shared.arena) {
            Ok(c) => c,
            Err(err) => {
                self.flush_sq_release();
                return Err(err);
            }
        };

        // Publish completion into CQ.
        let cq_slot_idx = cap.slot_index(self.cq_local_prod);
        let cq_slot = self.shared.cq_slots.get(cq_slot_idx).ok_or_else(|| {
            SharedRingError::new(
                SharedRingErrorKind::InvalidCapacity,
                format!("CQ slot index {cq_slot_idx} out of range"),
            )
        })?;
        let cq_owner =
            SlotOwner::from_u8(cq_slot.owner.load(Ordering::Acquire)).map_err(|kind| {
                SharedRingError::new(kind, "CQ slot carries corrupted ownership tag")
            })?;
        if cq_owner != SlotOwner::Producer {
            return Err(SharedRingError::new(
                SharedRingErrorKind::SlotNotOwnedByProducer,
                format!("CQ slot {cq_slot_idx} not owned by Producer"),
            ));
        }
        cq_slot.write_and_release(completion);
        self.cq_local_prod = self.cq_local_prod.wrapping_add(1);
        self.cq_messages_submitted = self.cq_messages_submitted.saturating_add(1);
        self.cq_pending_doorbell = self.cq_pending_doorbell.saturating_add(1);
        if self.cq_pending_doorbell >= self.cq_policy.batch_threshold() {
            self.flush_cq_doorbell();
        }

        Ok(completion)
    }

    /// Publish consumed `SQ` slots back to the host producer.
    pub fn flush_sq_release(&mut self) {
        if self.sq_pending_release > 0 {
            self.shared
                .sq_cons_idx
                .value
                .store(self.sq_local_cons, Ordering::Release);
            self.sq_pending_release = 0;
        }
    }

    /// Publish pending `CQ` completions and ring the guest->host completion doorbell once.
    pub fn flush_cq_doorbell(&mut self) {
        if self.cq_pending_doorbell > 0 {
            self.shared
                .cq_prod_idx
                .value
                .store(self.cq_local_prod, Ordering::Release);
            self.shared
                .cq_doorbell_kicks
                .value
                .fetch_add(1, Ordering::Relaxed);
            self.cq_pending_doorbell = 0;
        }
    }

    /// Snapshot doorbell coalescing statistics for `CQ`.
    pub fn cq_doorbell_stats(&self) -> DoorbellCoalescingStats {
        DoorbellCoalescingStats {
            messages_submitted: self.cq_messages_submitted,
            doorbell_kicks: self.shared.cq_doorbell_kicks.value.load(Ordering::Relaxed),
            backpressure_stalls: self.cq_backpressure_stalls,
        }
    }
}

// ============================================================================
// Cloud Hypervisor `--vsock` UDS Framing Codec (Pure `#![no_std]` + `alloc`)
// ============================================================================

/// Encode Cloud Hypervisor host->guest UDS handshake line: `CONNECT <guest_port>\n`.
pub fn encode_vsock_connect_line(guest_port: u32) -> Result<Vec<u8>, SharedRingError> {
    if guest_port == 0 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock guest_port must be non-zero",
        ));
    }
    Ok(format!("CONNECT {guest_port}\n").into_bytes())
}

/// Parse strict decimal `u32` port with zero leading zeros and non-zero value.
fn parse_strict_vsock_port(raw: &[u8]) -> Result<u32, SharedRingError> {
    if raw.is_empty() || raw.len() > 10 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock port field empty or too long",
        ));
    }
    if raw[0] == b'0' {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock port must be non-zero with no leading zeros",
        ));
    }
    let mut acc: u32 = 0;
    for &b in raw {
        if !b.is_ascii_digit() {
            return Err(SharedRingError::new(
                SharedRingErrorKind::VsockHandshakeMalformed,
                "vsock port contains non-ASCII-digit byte",
            ));
        }
        let digit = u32::from(b.saturating_sub(b'0'));
        acc = acc
            .checked_mul(10)
            .and_then(|v| v.checked_add(digit))
            .ok_or_else(|| {
                SharedRingError::new(
                    SharedRingErrorKind::VsockHandshakeMalformed,
                    "vsock port overflows u32",
                )
            })?;
    }
    if acc == 0 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock port must be non-zero",
        ));
    }
    Ok(acc)
}

/// Parse exact Cloud Hypervisor UDS handshake line `CONNECT <guest_port>\n`.
pub fn parse_vsock_connect_line(line: &[u8]) -> Result<u32, SharedRingError> {
    if line.len() > VSOCK_MAX_HANDSHAKE_LINE_BYTES {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeTooLong,
            format!(
                "vsock CONNECT line len {} exceeds max {VSOCK_MAX_HANDSHAKE_LINE_BYTES}",
                line.len()
            ),
        ));
    }
    let body = line.strip_suffix(b"\n").ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock CONNECT line missing trailing LF",
        )
    })?;
    let port_bytes = body.strip_prefix(b"CONNECT ").ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock CONNECT line missing `CONNECT ` prefix",
        )
    })?;
    parse_strict_vsock_port(port_bytes)
}

/// Encode Cloud Hypervisor UDS handshake reply line: `OK <host_port>\n`.
pub fn encode_vsock_ok_line(host_port: u32) -> Result<Vec<u8>, SharedRingError> {
    if host_port == 0 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock host_port must be non-zero",
        ));
    }
    Ok(format!("OK {host_port}\n").into_bytes())
}

/// Parse exact Cloud Hypervisor UDS handshake reply line `OK <host_port>\n`.
pub fn parse_vsock_ok_line(line: &[u8]) -> Result<u32, SharedRingError> {
    if line.len() > VSOCK_MAX_HANDSHAKE_LINE_BYTES {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeTooLong,
            format!(
                "vsock OK line len {} exceeds max {VSOCK_MAX_HANDSHAKE_LINE_BYTES}",
                line.len()
            ),
        ));
    }
    let body = line.strip_suffix(b"\n").ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock OK line missing trailing LF",
        )
    })?;
    let port_bytes = body.strip_prefix(b"OK ").ok_or_else(|| {
        SharedRingError::new(
            SharedRingErrorKind::VsockHandshakeMalformed,
            "vsock OK line missing `OK ` prefix",
        )
    })?;
    parse_strict_vsock_port(port_bytes)
}

/// Decoded fixed 60-byte `virtio-vsock` binary frame header validated before reading payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct VsockFrameHeader {
    pub version: u16,
    pub op: RingKernelOp,
    pub flags: u16,
    pub seq: u32,
    pub aux_param: u64,
    pub payload_len: u32,
    pub auth_blake3: [u8; 32],
}

/// Compute domain-separated BLAKE3 MAC over the 28-byte header prefix and exact payload bytes.
pub fn compute_vsock_frame_auth(header_prefix_28: &[u8; 28], payload: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(VSOCK_FRAME_AUTH_DOMAIN);
    hasher.update(header_prefix_28);
    hasher.update(payload);
    *hasher.finalize().as_bytes()
}

/// Sealed BLAKE3-authenticated `virtio-vsock` binary frame (private fields, ZERO `Deserialize`,
/// ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedVsockFrame {
    op: RingKernelOp,
    flags: u16,
    seq: u32,
    aux_param: u64,
    auth_blake3: [u8; 32],
    payload: Vec<u8>,
}

impl VerifiedVsockFrame {
    pub const fn op(&self) -> RingKernelOp {
        self.op
    }

    pub const fn flags(&self) -> u16 {
        self.flags
    }

    pub const fn seq(&self) -> u32 {
        self.seq
    }

    pub const fn aux_param(&self) -> u64 {
        self.aux_param
    }

    pub const fn auth_blake3(&self) -> [u8; 32] {
        self.auth_blake3
    }

    pub fn payload(&self) -> &[u8] {
        &self.payload
    }
}

/// Encode a length-prefixed, domain-separated BLAKE3-authenticated `virtio-vsock` binary frame.
pub fn encode_vsock_frame(
    op: RingKernelOp,
    flags: u16,
    seq: u32,
    aux_param: u64,
    payload: &[u8],
    max_payload_bytes: u32,
) -> Result<Vec<u8>, SharedRingError> {
    if (flags & !VSOCK_FLAG_ALLOWED_MASK) != 0 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::UnknownFlags,
            format!("vsock frame has unknown flag bits: 0x{flags:04x}"),
        ));
    }
    let effective_max = max_payload_bytes.min(VSOCK_MAX_FRAME_PAYLOAD_BYTES);
    let payload_len = u32::try_from(payload.len()).map_err(|_| {
        SharedRingError::new(
            SharedRingErrorKind::VsockFrameOversized,
            format!("vsock payload len {} exceeds u32::MAX", payload.len()),
        )
    })?;
    if payload_len > effective_max {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockFrameOversized,
            format!("vsock payload len {payload_len} exceeds max {effective_max}"),
        ));
    }

    let mut prefix = [0u8; 28];
    prefix[0..4].copy_from_slice(&VSOCK_FRAME_MAGIC);
    prefix[4..6].copy_from_slice(&VSOCK_FRAME_VERSION.to_le_bytes());
    prefix[6..8].copy_from_slice(&op.to_u16().to_le_bytes());
    prefix[8..10].copy_from_slice(&flags.to_le_bytes());
    prefix[10..12].copy_from_slice(&0u16.to_le_bytes());
    prefix[12..16].copy_from_slice(&seq.to_le_bytes());
    prefix[16..24].copy_from_slice(&aux_param.to_le_bytes());
    prefix[24..28].copy_from_slice(&payload_len.to_le_bytes());

    let auth_blake3 = compute_vsock_frame_auth(&prefix, payload);

    let total_len = VSOCK_FRAME_HEADER_BYTES
        .checked_add(payload.len())
        .ok_or_else(|| {
            SharedRingError::new(
                SharedRingErrorKind::VsockFrameOversized,
                "vsock frame total length overflow",
            )
        })?;
    let mut wire = Vec::with_capacity(total_len);
    wire.extend_from_slice(&prefix);
    wire.extend_from_slice(&auth_blake3);
    wire.extend_from_slice(payload);
    Ok(wire)
}

/// Validate a 60-byte `virtio-vsock` frame header BEFORE allocating or reading any payload bytes.
pub fn parse_vsock_frame_header(
    raw_header: &[u8; VSOCK_FRAME_HEADER_BYTES],
    max_payload_bytes: u32,
) -> Result<(VsockFrameHeader, [u8; 28]), SharedRingError> {
    let mut magic = [0u8; 4];
    magic.copy_from_slice(&raw_header[0..4]);
    if magic != VSOCK_FRAME_MAGIC {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockFrameBadMagic,
            format!("vsock frame bad magic {magic:?}"),
        ));
    }
    let version = u16::from_le_bytes([raw_header[4], raw_header[5]]);
    if version != VSOCK_FRAME_VERSION {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockFrameBadVersion,
            format!("vsock frame unsupported version {version}"),
        ));
    }
    let raw_op = u16::from_le_bytes([raw_header[6], raw_header[7]]);
    let op = RingKernelOp::from_u16(raw_op).map_err(|kind| {
        SharedRingError::new(kind, format!("vsock frame unknown opcode {raw_op}"))
    })?;
    let flags = u16::from_le_bytes([raw_header[8], raw_header[9]]);
    if (flags & !VSOCK_FLAG_ALLOWED_MASK) != 0 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::UnknownFlags,
            format!("vsock frame has unknown flag bits: 0x{flags:04x}"),
        ));
    }
    let reserved = u16::from_le_bytes([raw_header[10], raw_header[11]]);
    if reserved != 0 {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockFrameNonZeroReserved,
            format!("vsock frame reserved field must be 0, got 0x{reserved:04x}"),
        ));
    }
    let seq = u32::from_le_bytes([
        raw_header[12],
        raw_header[13],
        raw_header[14],
        raw_header[15],
    ]);
    let aux_param = u64::from_le_bytes([
        raw_header[16],
        raw_header[17],
        raw_header[18],
        raw_header[19],
        raw_header[20],
        raw_header[21],
        raw_header[22],
        raw_header[23],
    ]);
    let payload_len = u32::from_le_bytes([
        raw_header[24],
        raw_header[25],
        raw_header[26],
        raw_header[27],
    ]);
    let effective_max = max_payload_bytes.min(VSOCK_MAX_FRAME_PAYLOAD_BYTES);
    if payload_len > effective_max {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockFrameOversized,
            format!("vsock frame payload_len {payload_len} exceeds max {effective_max}"),
        ));
    }

    let mut prefix = [0u8; 28];
    prefix.copy_from_slice(&raw_header[0..28]);
    let mut auth_blake3 = [0u8; 32];
    auth_blake3.copy_from_slice(&raw_header[28..60]);

    Ok((
        VsockFrameHeader {
            version,
            op,
            flags,
            seq,
            aux_param,
            payload_len,
            auth_blake3,
        },
        prefix,
    ))
}

/// Decode and authenticate a complete length-prefixed `virtio-vsock` frame from a byte slice,
/// enforcing whole-input exhaustion (no trailing bytes) and constant-time BLAKE3 verification.
pub fn decode_and_verify_vsock_frame(
    wire: &[u8],
    max_payload_bytes: u32,
) -> Result<VerifiedVsockFrame, SharedRingError> {
    if wire.len() < VSOCK_FRAME_HEADER_BYTES {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockFrameTruncated,
            format!(
                "vsock frame len {} < header size {VSOCK_FRAME_HEADER_BYTES}",
                wire.len()
            ),
        ));
    }
    let mut raw_header = [0u8; VSOCK_FRAME_HEADER_BYTES];
    raw_header.copy_from_slice(&wire[0..VSOCK_FRAME_HEADER_BYTES]);
    let (header, prefix) = parse_vsock_frame_header(&raw_header, max_payload_bytes)?;
    let VsockFrameHeader {
        version: _,
        op,
        flags,
        seq,
        aux_param,
        payload_len,
        auth_blake3,
    } = header;

    let expected_total = VSOCK_FRAME_HEADER_BYTES
        .checked_add(payload_len as usize)
        .ok_or_else(|| {
            SharedRingError::new(
                SharedRingErrorKind::VsockFrameOversized,
                "vsock frame expected total length overflow",
            )
        })?;
    if wire.len() != expected_total {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockFrameTruncated,
            format!(
                "vsock frame wire len {} != expected exact len {expected_total}",
                wire.len()
            ),
        ));
    }
    let payload_slice = &wire[VSOCK_FRAME_HEADER_BYTES..expected_total];
    let expected_auth = compute_vsock_frame_auth(&prefix, payload_slice);
    if !ct_eq_32(&auth_blake3, &expected_auth) {
        return Err(SharedRingError::new(
            SharedRingErrorKind::VsockFrameAuthMismatch,
            "vsock frame BLAKE3 authentication mismatch",
        ));
    }
    Ok(VerifiedVsockFrame {
        op,
        flags,
        seq,
        aux_param,
        auth_blake3,
        payload: payload_slice.to_vec(),
    })
}

/// Execute a verified `virtio-vsock` request frame through [`execute_ring_kernel_op`] and encode
/// the BLAKE3-authenticated response frame.
pub fn dispatch_vsock_request_frame(
    req: &VerifiedVsockFrame,
    max_payload_bytes: u32,
) -> Result<(CompletionSlot, Vec<u8>), SharedRingError> {
    if req.flags() != VSOCK_FLAG_REQUEST {
        return Err(SharedRingError::new(
            SharedRingErrorKind::UnknownFlags,
            format!(
                "vsock request frame must carry exact VSOCK_FLAG_REQUEST (0x{VSOCK_FLAG_REQUEST:04x}), got 0x{:04x}",
                req.flags()
            ),
        ));
    }
    let completion =
        execute_ring_kernel_op(req.op(), req.aux_param(), req.seq(), req.payload())?;
    let CompletionSlot {
        seq,
        status: _,
        flags: comp_flags,
        opcode: _,
        bytes_processed: _,
        result_u64,
        digest,
    } = completion;
    let mut resp_flags = VSOCK_FLAG_RESPONSE;
    if (comp_flags & COMP_FLAG_MATCH_FOUND) != 0 {
        resp_flags |= VSOCK_FLAG_MATCH_FOUND;
    }
    let resp_payload: &[u8] = match req.op() {
        RingKernelOp::Blake3Hash => &digest,
        RingKernelOp::Echo => req.payload(),
        RingKernelOp::Adler32 | RingKernelOp::LiteralFind => &[],
    };
    let wire = encode_vsock_frame(
        req.op(),
        resp_flags,
        seq,
        result_u64,
        resp_payload,
        max_payload_bytes,
    )?;
    Ok((completion, wire))
}

// ============================================================================
// Thin `#[cfg(feature = "std")]` Unix Domain Socket `virtio-vsock` Adapter
// ============================================================================

#[cfg(feature = "std")]
pub mod vsock_uds {
    use std::io::{Read, Write};
    use std::os::unix::net::{UnixListener, UnixStream};
    use std::path::Path;

    use super::{
        compute_vsock_frame_auth, ct_eq_32, dispatch_vsock_request_frame,
        encode_vsock_connect_line, encode_vsock_frame, encode_vsock_ok_line,
        parse_vsock_connect_line, parse_vsock_frame_header, parse_vsock_ok_line, CompletionSlot,
        RingKernelOp, SharedRingError, SharedRingErrorKind, VerifiedVsockFrame, VsockFrameHeader,
        VSOCK_FLAG_REQUEST, VSOCK_FRAME_HEADER_BYTES, VSOCK_MAX_HANDSHAKE_LINE_BYTES,
    };

    fn map_io_err(context: &str, err: std::io::Error) -> SharedRingError {
        SharedRingError::new(SharedRingErrorKind::VsockIoError, format!("{context}: {err}"))
    }

    fn read_bounded_handshake_line(stream: &mut UnixStream) -> Result<Vec<u8>, SharedRingError> {
        let mut line = Vec::with_capacity(32);
        let mut byte = [0u8; 1];
        loop {
            stream
                .read_exact(&mut byte)
                .map_err(|e| map_io_err("reading vsock handshake line", e))?;
            line.push(byte[0]);
            if byte[0] == b'\n' {
                return Ok(line);
            }
            if line.len() >= VSOCK_MAX_HANDSHAKE_LINE_BYTES {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::VsockHandshakeTooLong,
                    format!(
                        "vsock handshake line exceeded {VSOCK_MAX_HANDSHAKE_LINE_BYTES} bytes without LF"
                    ),
                ));
            }
        }
    }

    /// Read one length-prefixed BLAKE3-authenticated frame from a connected stream, checking the
    /// 60-byte header and `max_payload_bytes` BEFORE allocating any payload buffer.
    pub fn read_verified_vsock_frame(
        stream: &mut UnixStream,
        max_payload_bytes: u32,
    ) -> Result<VerifiedVsockFrame, SharedRingError> {
        let mut raw_header = [0u8; VSOCK_FRAME_HEADER_BYTES];
        stream
            .read_exact(&mut raw_header)
            .map_err(|e| map_io_err("reading vsock frame header", e))?;
        let (header, prefix) = parse_vsock_frame_header(&raw_header, max_payload_bytes)?;
        let VsockFrameHeader {
            version: _,
            op,
            flags,
            seq,
            aux_param,
            payload_len,
            auth_blake3,
        } = header;

        let mut payload = std::vec![0u8; payload_len as usize];
        if !payload.is_empty() {
            stream
                .read_exact(&mut payload)
                .map_err(|e| map_io_err("reading vsock frame payload", e))?;
        }
        let expected_auth = compute_vsock_frame_auth(&prefix, &payload);
        if !ct_eq_32(&auth_blake3, &expected_auth) {
            return Err(SharedRingError::new(
                SharedRingErrorKind::VsockFrameAuthMismatch,
                "vsock stream frame BLAKE3 authentication mismatch",
            ));
        }
        Ok(VerifiedVsockFrame {
            op,
            flags,
            seq,
            aux_param,
            auth_blake3,
            payload,
        })
    }

    /// Host-side Cloud Hypervisor `--vsock` UDS client speaking `CONNECT <port>\n` / `OK <port>\n`
    /// followed by BLAKE3-authenticated framed kernel RPCs.
    #[derive(Debug)]
    pub struct VsockUdsClient {
        stream: UnixStream,
        host_port: u32,
        max_payload_bytes: u32,
    }

    impl VsockUdsClient {
        pub fn connect(
            uds_path: &Path,
            guest_port: u32,
            max_payload_bytes: u32,
        ) -> Result<Self, SharedRingError> {
            let mut stream = UnixStream::connect(uds_path)
                .map_err(|e| map_io_err("connecting to vsock UDS", e))?;
            let connect_line = encode_vsock_connect_line(guest_port)?;
            stream
                .write_all(&connect_line)
                .map_err(|e| map_io_err("writing vsock CONNECT line", e))?;
            stream
                .flush()
                .map_err(|e| map_io_err("flushing vsock CONNECT line", e))?;
            let ok_line = read_bounded_handshake_line(&mut stream)?;
            let host_port = parse_vsock_ok_line(&ok_line)?;
            Ok(Self {
                stream,
                host_port,
                max_payload_bytes,
            })
        }

        pub const fn host_port(&self) -> u32 {
            self.host_port
        }

        pub fn call_kernel_op(
            &mut self,
            op: RingKernelOp,
            seq: u32,
            aux_param: u64,
            payload: &[u8],
        ) -> Result<VerifiedVsockFrame, SharedRingError> {
            let wire = encode_vsock_frame(
                op,
                VSOCK_FLAG_REQUEST,
                seq,
                aux_param,
                payload,
                self.max_payload_bytes,
            )?;
            self.stream
                .write_all(&wire)
                .map_err(|e| map_io_err("writing vsock request frame", e))?;
            self.stream
                .flush()
                .map_err(|e| map_io_err("flushing vsock request frame", e))?;
            let resp = read_verified_vsock_frame(&mut self.stream, self.max_payload_bytes)?;
            if (resp.flags() & super::VSOCK_FLAG_RESPONSE) == 0
                || (resp.flags() & VSOCK_FLAG_REQUEST) != 0
            {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::UnknownFlags,
                    format!(
                        "vsock response frame carries invalid flags 0x{:04x}",
                        resp.flags()
                    ),
                ));
            }
            if resp.seq() != seq || resp.op() != op {
                return Err(SharedRingError::new(
                    SharedRingErrorKind::VsockFrameAuthMismatch,
                    format!(
                        "vsock response correlation mismatch: got (op={:?}, seq={}), expected (op={op:?}, seq={seq})",
                        resp.op(),
                        resp.seq()
                    ),
                ));
            }
            Ok(resp)
        }

        /// Send raw bytes directly over the established vsock channel (useful for negative
        /// adversarial frame tests against a live server).
        pub fn write_raw_bytes(&mut self, raw: &[u8]) -> Result<(), SharedRingError> {
            self.stream
                .write_all(raw)
                .map_err(|e| map_io_err("writing raw vsock bytes", e))?;
            self.stream
                .flush()
                .map_err(|e| map_io_err("flushing raw vsock bytes", e))
        }
    }

    /// Guest/CHV-side `virtio-vsock` UDS server accepting `CONNECT <port>\n`, replying
    /// `OK <assigned_host_port>\n`, and serving `frame_count` authenticated kernel RPCs.
    pub fn serve_vsock_uds_session(
        listener: &UnixListener,
        expected_guest_port: u32,
        assigned_host_port: u32,
        max_payload_bytes: u32,
        frame_count: usize,
    ) -> Result<Vec<CompletionSlot>, SharedRingError> {
        let (mut stream, _addr) = listener
            .accept()
            .map_err(|e| map_io_err("accepting vsock UDS connection", e))?;
        let connect_line = read_bounded_handshake_line(&mut stream)?;
        let requested_port = parse_vsock_connect_line(&connect_line)?;
        if requested_port != expected_guest_port {
            return Err(SharedRingError::new(
                SharedRingErrorKind::VsockPortMismatch,
                format!(
                    "vsock CONNECT requested port {requested_port} != expected {expected_guest_port}"
                ),
            ));
        }
        let ok_line = encode_vsock_ok_line(assigned_host_port)?;
        stream
            .write_all(&ok_line)
            .map_err(|e| map_io_err("writing vsock OK line", e))?;
        stream
            .flush()
            .map_err(|e| map_io_err("flushing vsock OK line", e))?;

        let mut completions = Vec::with_capacity(frame_count);
        for _ in 0..frame_count {
            let req = read_verified_vsock_frame(&mut stream, max_payload_bytes)?;
            let (completion, resp_wire) = dispatch_vsock_request_frame(&req, max_payload_bytes)?;
            stream
                .write_all(&resp_wire)
                .map_err(|e| map_io_err("writing vsock response frame", e))?;
            stream
                .flush()
                .map_err(|e| map_io_err("flushing vsock response frame", e))?;
            completions.push(completion);
        }
        Ok(completions)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ring_capacity_and_doorbell_policy_reject_invalid_values() {
        assert_eq!(RingCapacity::new(0).unwrap_err().kind, SharedRingErrorKind::InvalidCapacity);
        assert_eq!(RingCapacity::new(8).unwrap_err().kind, SharedRingErrorKind::InvalidCapacity);
        assert_eq!(RingCapacity::new(15).unwrap_err().kind, SharedRingErrorKind::InvalidCapacity);
        assert_eq!(RingCapacity::new(48).unwrap_err().kind, SharedRingErrorKind::InvalidCapacity);
        assert_eq!(RingCapacity::new(8192).unwrap_err().kind, SharedRingErrorKind::InvalidCapacity);

        let cap = RingCapacity::new(64).expect("64 valid");
        assert_eq!(cap.cap(), 64);
        assert_eq!(cap.mask(), 63);
        assert_eq!(
            BatchDoorbellPolicy::new(cap, 0).unwrap_err().kind,
            SharedRingErrorKind::InvalidDoorbellBatch
        );
        assert_eq!(
            BatchDoorbellPolicy::new(cap, 65).unwrap_err().kind,
            SharedRingErrorKind::InvalidDoorbellBatch
        );
        let policy = BatchDoorbellPolicy::new(cap, 16).expect("16 valid");
        assert_eq!(policy.batch_threshold(), 16);
    }

    #[test]
    fn verus_compatible_wraparound_and_linear_ownership_audit() {
        let cap = RingCapacity::new(16).expect("16 valid");
        let header = RawRingCursorHeader {
            cap: cap.cap(),
            mask: cap.mask(),
            prod_idx: 3,
            cons_idx: u32::MAX - 2,
        };
        let (checked_cap, in_flight) = validate_raw_ring_header(&header).expect("valid wrap");
        assert_eq!(checked_cap, cap);
        assert_eq!(in_flight, 6);

        let mut owners = [SlotOwner::Producer; 16];
        for step in 0..6u32 {
            let slot = cap.slot_index((u32::MAX - 2).wrapping_add(step));
            owners[slot] = SlotOwner::Consumer;
        }
        audit_linear_ring_ownership(&header, &owners).expect("exact positional ownership");

        owners[0] = SlotOwner::Producer;
        assert_eq!(
            audit_linear_ring_ownership(&header, &owners).unwrap_err().kind,
            SharedRingErrorKind::OwnershipCorrupted
        );

        let bad_header = RawRingCursorHeader {
            cap: cap.cap(),
            mask: cap.mask(),
            prod_idx: 17,
            cons_idx: 0,
        };
        assert_eq!(
            validate_raw_ring_header(&bad_header).unwrap_err().kind,
            SharedRingErrorKind::CorruptedRingIndices
        );
    }

    #[test]
    fn blake3_matches_verus_blake3_core_and_adler32_matches_rfc1950() {
        let msg = b"Wikipedia";
        assert_eq!(verified_adler32(msg, ADLER32_INIT).expect("adler32"), 0x11E6_0398);
        assert_eq!(verified_adler32(b"", ADLER32_INIT).expect("empty adler32"), 1);

        let comp = execute_ring_kernel_op(RingKernelOp::Blake3Hash, 0, 7, msg).expect("blake3");
        let verus_digest = noble_pcc_elf_core::blake3_core::blake3_hash_256(msg);
        assert_eq!(comp.digest, verus_digest);
    }

    #[test]
    fn vsock_handshake_and_frame_roundtrip_nostd() {
        let connect = encode_vsock_connect_line(5005).expect("encode connect");
        assert_eq!(connect, b"CONNECT 5005\n");
        assert_eq!(parse_vsock_connect_line(&connect).expect("parse connect"), 5005);

        let ok = encode_vsock_ok_line(1073741824).expect("encode ok");
        assert_eq!(ok, b"OK 1073741824\n");
        assert_eq!(parse_vsock_ok_line(&ok).expect("parse ok"), 1073741824);

        assert_eq!(
            parse_vsock_connect_line(b"CONNECT 0\n").unwrap_err().kind,
            SharedRingErrorKind::VsockHandshakeMalformed
        );
        assert_eq!(
            parse_vsock_connect_line(b"CONNECT 0123\n").unwrap_err().kind,
            SharedRingErrorKind::VsockHandshakeMalformed
        );

        let payload = b"noble zero-copy vsock payload";
        let wire = encode_vsock_frame(
            RingKernelOp::Echo,
            VSOCK_FLAG_REQUEST,
            42,
            0,
            payload,
            4096,
        )
        .expect("encode frame");
        let decoded = decode_and_verify_vsock_frame(&wire, 4096).expect("decode frame");
        assert_eq!(decoded.op(), RingKernelOp::Echo);
        assert_eq!(decoded.seq(), 42);
        assert_eq!(decoded.payload(), payload);
    }
}
