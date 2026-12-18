#![forbid(unsafe_code)]
//! Verified Multi-Target Compute Fabric (`x86-64 <-> wasm32`) with self-hosted admission and
//! linear continuation teleportation (`VerifiedFabricRunner`).
//!
//! One canonical `.nssa` source (bound by `ssa_blake3`) is dual-compiled by the UNTRUSTED
//! `noble-lower` to a native x86-64 System V code blob AND a `wasm32` module
//! (`T2_PORTABLE_BYTECODE`, host WASM JIT outside the Lean TCB). A [`FabricCapsule`] binds both
//! artifacts with honest, target-derived trust labels (never caller-chosen).
//!
//! Pipeline enforced by [`VerifiedFabricRunner`]:
//! 1. **Self-hosted admission pre-gate:** every execution AND every continuation teleport first
//!    runs the compiled `kernels/gatekeeper/agent_eval_admit.nssa` gate ON THE TARGET that is
//!    about to execute (manifest digest, capability attenuation `req <= grant`, stack/mem/fuel
//!    budgets, ISA mask, monotonic nonce watermark).
//! 2. **Suspend** (`kernels/os/os_cont_suspend.nssa`, `OP_CONT_SUSPEND`) on the source target,
//!    `OP_CONT_SERIALIZE_CHECK` checksum, then `OP_CONT_CANCEL` of the source slot so the
//!    sealed token is the ONLY live copy (move semantics across ISAs).
//! 3. **Seal** the 64-byte POD slot in a 176-byte [`LinearContinuationToken`] envelope with a
//!    keyed BLAKE3 integrity tag and a monotonic single-use token id.
//! 4. **Teleport-resume** on the destination target: tag check (`E_FABRIC_CONTINUATION_TAMPER`),
//!    single-use ledger (`E_FABRIC_CONTINUATION_REPLAY` = `-64`), destination admission with
//!    `grant = sealed_rights & dest_grant` (`E_FABRIC_CAP_ESCALATION`), POD import,
//!    cross-ISA `OP_CONT_SERIALIZE_CHECK` equality, ledger burn BEFORE dispatch, then
//!    `OP_CONT_RESUME`.
//!
//! Every port call is shadow-executed against the pure Rust [`reference`] oracle on byte-exact
//! copies, and any divergence of the `i64` result or ANY byte of the touched buffers fails closed
//! with `E_FABRIC_STATE_DIVERGENCE`.
//!
//! FCIS: this module is a pure deterministic core (no I/O, no clock, no RNG, no `std`); live
//! targets are injected behind the [`FabricExecPort`] hexagonal port.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

// ----------------------------------------------------------------------------------------------
// Wire / ABI constants
// ----------------------------------------------------------------------------------------------

/// Domain for the capsule identity digest.
pub const FABRIC_CAPSULE_DOMAIN: &[u8] = b"noble-fabric-capsule/v1";
/// BLAKE3 `derive_key` context for the continuation-token MAC key.
pub const FABRIC_TOKEN_KEY_CONTEXT: &str = "noble-fabric-continuation-token-key/v1";
/// Domain prefix mixed into every token MAC.
pub const FABRIC_TOKEN_MAC_DOMAIN: &[u8] = b"noble-fabric-continuation-token/v1";
/// Token envelope magic (`"NBLFABCT"` little-endian).
pub const FABRIC_TOKEN_MAGIC: u64 = u64::from_le_bytes(*b"NBLFABCT");

/// Expected gate kernel entry symbol.
pub const GATE_FN_NAME: &str = "agent_eval_admit";
/// Expected continuation kernel entry symbol.
pub const CONT_FN_NAME: &str = "os_cont_suspend_exec";
/// `noble-lower` trust role label reported for native x86-64 lowering.
pub const X86_UNTRUSTED_LOWERING_LABEL: &str = "untrusted_compiler_zero_lean_emission";
/// `noble-lower` verification tier label reported for wasm32 lowering.
pub const WASM_T2_LABEL: &str = "T2_PORTABLE_BYTECODE";

pub const GATE_MANIFEST_BYTES: usize = 128;
pub const GATE_POLICY_BYTES: usize = 128;
pub const GATE_MANIFEST_MAGIC: u64 = 0x4D44_4145_4C42_4F4E;
pub const GATE_FLAG_DRY_RUN: u64 = 1;

pub const CONT_TABLE_BYTES: usize = 2048;
pub const CONT_IO_BYTES: usize = 64;
pub const CONT_POD_BYTES: usize = 64;
pub const CONT_SLOT_COUNT: usize = 16;
pub const CONT_SLOT_BASE: usize = 64;

pub const CONT_STATUS_FREE: u64 = 0;
pub const CONT_STATUS_SUSPENDED: u64 = 1;
pub const CONT_STATUS_CONSUMED: u64 = 2;

pub const TOKEN_WIRE_BYTES: usize = 176;
const TOKEN_MAC_OFFSET: usize = 144;
const TOKEN_POD_OFFSET: usize = 80;
const TOKEN_CAPSULE_OFFSET: usize = 48;

/// Maximum simultaneously outstanding (issued, not yet resumed) tokens.
pub const MAX_OUTSTANDING_TOKENS: usize = 16;

// Capability rights bits (shared vocabulary with `agent_eval_admit`).
pub const CAP_EVAL_PURE: u64 = 1 << 0;
pub const CAP_READ_INPUT: u64 = 1 << 1;
pub const CAP_WRITE_OUTPUT: u64 = 1 << 2;
pub const CAP_DETERMINISTIC_MEM: u64 = 1 << 3;
pub const CAP_CONT_TELEPORT: u64 = 1 << 4;
pub const CAP_NET_RAW: u64 = 1 << 63;

// ISA feature bits.
pub const ISA_X86_64_BASE: u64 = 1 << 0;
pub const ISA_AVX2: u64 = 1 << 1;
pub const ISA_BMI1_BMI2: u64 = 1 << 2;
pub const ISA_AVX512F: u64 = 1 << 3;
pub const ISA_WASM32_V1: u64 = 1 << 4;

// Fabric error codes.
pub const E_FABRIC_CONTINUATION_REPLAY: i64 = -64;
pub const E_FABRIC_CONTINUATION_TAMPER: i64 = -66;
pub const E_FABRIC_CAP_ESCALATION: i64 = -67;
pub const E_FABRIC_ADMIT_DENIED: i64 = -68;
pub const E_FABRIC_SSA_MISMATCH: i64 = -69;
pub const E_FABRIC_DISHONEST_TRUST_LABEL: i64 = -70;
pub const E_FABRIC_ARTIFACT_DIGEST_MISMATCH: i64 = -71;
pub const E_FABRIC_LEDGER_FULL: i64 = -72;
pub const E_FABRIC_COUNTER_EXHAUSTED: i64 = -73;
pub const E_FABRIC_CONT_KERNEL: i64 = -74;
pub const E_FABRIC_CAP_TICKET_DENIED: i64 = -30;
pub const E_FABRIC_CONT_TABLE_FULL: i64 = -65;
pub const E_FABRIC_GATE_INCONSISTENT: i64 = -75;
pub const E_FABRIC_STATE_DIVERGENCE: i64 = -76;
pub const E_FABRIC_PORT_FAULT: i64 = -77;
pub const E_FABRIC_WRONG_KERNEL: i64 = -78;

// ----------------------------------------------------------------------------------------------
// Little-endian helpers (bounds are compile-time constant at every call site)
// ----------------------------------------------------------------------------------------------

fn rd64(buf: &[u8], off: usize) -> u64 {
    let mut w = [0u8; 8];
    if let Some(src) = buf.get(off..off.saturating_add(8)) {
        w.copy_from_slice(src);
    }
    u64::from_le_bytes(w)
}

fn rd32(buf: &[u8], off: usize) -> u32 {
    let mut w = [0u8; 4];
    if let Some(src) = buf.get(off..off.saturating_add(4)) {
        w.copy_from_slice(src);
    }
    u32::from_le_bytes(w)
}

fn wr64(buf: &mut [u8], off: usize, v: u64) {
    if let Some(dst) = buf.get_mut(off..off.saturating_add(8)) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
}

const fn i64_bits(v: i64) -> u64 {
    u64::from_le_bytes(v.to_le_bytes())
}

const fn u64_as_i64(v: u64) -> i64 {
    i64::from_le_bytes(v.to_le_bytes())
}

// ----------------------------------------------------------------------------------------------
// Digest newtype
// ----------------------------------------------------------------------------------------------

/// 32-byte BLAKE3 digest (constant-time equality via `blake3::Hash`).
#[derive(Clone, Copy, Debug)]
pub struct Blake3Digest([u8; 32]);

impl Blake3Digest {
    pub fn of(bytes: &[u8]) -> Self {
        Self(*blake3::hash(bytes).as_bytes())
    }

    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Parse exactly 64 lowercase/uppercase hex characters.
    pub fn from_hex(hex: &str) -> Option<Self> {
        let raw = hex.as_bytes();
        if raw.len() != 64 {
            return None;
        }
        let mut out = [0u8; 32];
        for (i, pair) in raw.chunks_exact(2).enumerate() {
            let hi = hex_nibble(pair[0])?;
            let lo = hex_nibble(pair[1])?;
            out[i] = (hi << 4) | lo;
        }
        Some(Self(out))
    }

    pub fn to_hex(&self) -> String {
        let mut s = String::with_capacity(64);
        for b in self.0 {
            s.push(nibble_hex(b >> 4));
            s.push(nibble_hex(b & 0x0F));
        }
        s
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Constant-time equality.
    pub fn ct_eq(&self, other: &Self) -> bool {
        blake3::Hash::from(self.0) == blake3::Hash::from(other.0)
    }
}

impl PartialEq for Blake3Digest {
    fn eq(&self, other: &Self) -> bool {
        self.ct_eq(other)
    }
}
impl Eq for Blake3Digest {}

fn hex_nibble(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

fn nibble_hex(n: u8) -> char {
    match n {
        0..=9 => char::from(b'0' + n),
        _ => char::from(b'a' + (n & 0x0F) - 10),
    }
}

// ----------------------------------------------------------------------------------------------
// Targets, tiers, trust labels
// ----------------------------------------------------------------------------------------------

/// Execution target of the fabric.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FabricTarget {
    X86_64Native,
    Wasm32Portable,
}

impl FabricTarget {
    pub const ALL: [FabricTarget; 2] = [FabricTarget::X86_64Native, FabricTarget::Wasm32Portable];

    pub const fn code(self) -> u64 {
        match self {
            FabricTarget::X86_64Native => 1,
            FabricTarget::Wasm32Portable => 2,
        }
    }

    pub const fn from_code(code: u64) -> Option<Self> {
        match code {
            1 => Some(FabricTarget::X86_64Native),
            2 => Some(FabricTarget::Wasm32Portable),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            FabricTarget::X86_64Native => "x86_64-native",
            FabricTarget::Wasm32Portable => "wasm32-portable",
        }
    }

    /// Honest verification tier (derived from the target, never caller-chosen).
    pub const fn verification_tier(self) -> VerificationTier {
        match self {
            FabricTarget::X86_64Native => VerificationTier::NativeUntrustedLoweringParityChecked,
            FabricTarget::Wasm32Portable => VerificationTier::T2PortableBytecode,
        }
    }

    /// `true` iff execution relies on a host WASM JIT outside the Lean TCB.
    pub const fn host_wasm_jit_outside_lean_tcb(self) -> bool {
        match self {
            FabricTarget::X86_64Native => false,
            FabricTarget::Wasm32Portable => true,
        }
    }

    const fn index(self) -> usize {
        match self {
            FabricTarget::X86_64Native => 0,
            FabricTarget::Wasm32Portable => 1,
        }
    }

    const fn expected_label(self) -> &'static str {
        match self {
            FabricTarget::X86_64Native => X86_UNTRUSTED_LOWERING_LABEL,
            FabricTarget::Wasm32Portable => WASM_T2_LABEL,
        }
    }
}

/// Honest verification tier of a fabric artifact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerificationTier {
    /// Native bytes from the untrusted `noble-lower`; NO PCC receipt is bound by the fabric, the
    /// runner instead shadow-checks every call against the Rust reference oracle.
    NativeUntrustedLoweringParityChecked,
    /// `T2_PORTABLE_BYTECODE`: host browser/Bun WASM JIT is outside the Lean TCB.
    T2PortableBytecode,
}

impl VerificationTier {
    pub const fn canonical_name(self) -> &'static str {
        match self {
            VerificationTier::NativeUntrustedLoweringParityChecked => {
                "NATIVE_UNTRUSTED_LOWERING_PARITY_CHECKED"
            }
            VerificationTier::T2PortableBytecode => WASM_T2_LABEL,
        }
    }
}

// ----------------------------------------------------------------------------------------------
// Errors
// ----------------------------------------------------------------------------------------------

/// Closed set of `agent_eval_admit` denial classes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GateDenial {
    Truncated,
    Oversized,
    BadMagic,
    BadVersion,
    BadFraming,
    DigestMismatch,
    CapEscalation,
    StackExceeded,
    MemExceeded,
    FuelExceeded,
    IsaMismatch,
    ReplayNonce,
    BadPolicy,
}

impl GateDenial {
    pub const fn from_code(code: i64) -> Option<Self> {
        match code {
            -1 => Some(GateDenial::Truncated),
            -2 => Some(GateDenial::Oversized),
            -3 => Some(GateDenial::BadMagic),
            -4 => Some(GateDenial::BadVersion),
            -5 => Some(GateDenial::BadFraming),
            -6 => Some(GateDenial::DigestMismatch),
            -7 => Some(GateDenial::CapEscalation),
            -8 => Some(GateDenial::StackExceeded),
            -9 => Some(GateDenial::MemExceeded),
            -10 => Some(GateDenial::FuelExceeded),
            -11 => Some(GateDenial::IsaMismatch),
            -12 => Some(GateDenial::ReplayNonce),
            -13 => Some(GateDenial::BadPolicy),
            _ => None,
        }
    }

    pub const fn code(self) -> i64 {
        match self {
            GateDenial::Truncated => -1,
            GateDenial::Oversized => -2,
            GateDenial::BadMagic => -3,
            GateDenial::BadVersion => -4,
            GateDenial::BadFraming => -5,
            GateDenial::DigestMismatch => -6,
            GateDenial::CapEscalation => -7,
            GateDenial::StackExceeded => -8,
            GateDenial::MemExceeded => -9,
            GateDenial::FuelExceeded => -10,
            GateDenial::IsaMismatch => -11,
            GateDenial::ReplayNonce => -12,
            GateDenial::BadPolicy => -13,
        }
    }
}

/// Continuation kernel operation (`os_cont_suspend_exec` `%op`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContOp {
    Suspend,
    Resume,
    Cancel,
    SerializeCheck,
}

impl ContOp {
    pub const fn code(self) -> i64 {
        match self {
            ContOp::Suspend => 1,
            ContOp::Resume => 2,
            ContOp::Cancel => 3,
            ContOp::SerializeCheck => 4,
        }
    }
}

/// Defunctionalized continuation step (`next_step_tag`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContStep {
    AfterIpc,
    AfterNvme,
    AfterTimer,
    AfterMigrate,
}

impl ContStep {
    pub const ALL: [ContStep; 4] = [
        ContStep::AfterIpc,
        ContStep::AfterNvme,
        ContStep::AfterTimer,
        ContStep::AfterMigrate,
    ];

    pub const fn tag(self) -> u64 {
        match self {
            ContStep::AfterIpc => 1,
            ContStep::AfterNvme => 2,
            ContStep::AfterTimer => 3,
            ContStep::AfterMigrate => 4,
        }
    }
}

/// Fault reported by a live execution port (process died, protocol violation, ABI clobber...).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortFault {
    pub detail: String,
}

/// Closed fail-closed error set of the fabric.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FabricError {
    ContinuationReplay {
        token_id: u64,
    },
    ContinuationTamper,
    CapEscalation {
        target: FabricTarget,
        requested: u64,
        granted: u64,
    },
    AdmitDenied {
        target: FabricTarget,
        denial: GateDenial,
    },
    SsaMismatch,
    DishonestTrustLabel {
        target: FabricTarget,
    },
    ArtifactDigestMismatch {
        target: FabricTarget,
    },
    WrongKernel,
    LedgerFull,
    CounterExhausted,
    ContTableFull {
        target: FabricTarget,
    },
    CapTicketDenied {
        target: FabricTarget,
    },
    ContKernel {
        target: FabricTarget,
        op: ContOp,
        code: i64,
    },
    GateInconsistent {
        target: FabricTarget,
        code: i64,
    },
    StateDivergence {
        target: FabricTarget,
        what: &'static str,
    },
    Port {
        target: FabricTarget,
        fault: PortFault,
    },
}

impl FabricError {
    pub const fn code(&self) -> i64 {
        match self {
            FabricError::ContinuationReplay { .. } => E_FABRIC_CONTINUATION_REPLAY,
            FabricError::ContinuationTamper => E_FABRIC_CONTINUATION_TAMPER,
            FabricError::CapEscalation { .. } => E_FABRIC_CAP_ESCALATION,
            FabricError::AdmitDenied { .. } => E_FABRIC_ADMIT_DENIED,
            FabricError::SsaMismatch => E_FABRIC_SSA_MISMATCH,
            FabricError::DishonestTrustLabel { .. } => E_FABRIC_DISHONEST_TRUST_LABEL,
            FabricError::ArtifactDigestMismatch { .. } => E_FABRIC_ARTIFACT_DIGEST_MISMATCH,
            FabricError::WrongKernel => E_FABRIC_WRONG_KERNEL,
            FabricError::LedgerFull => E_FABRIC_LEDGER_FULL,
            FabricError::CounterExhausted => E_FABRIC_COUNTER_EXHAUSTED,
            FabricError::ContTableFull { .. } => E_FABRIC_CONT_TABLE_FULL,
            FabricError::CapTicketDenied { .. } => E_FABRIC_CAP_TICKET_DENIED,
            FabricError::ContKernel { .. } => E_FABRIC_CONT_KERNEL,
            FabricError::GateInconsistent { .. } => E_FABRIC_GATE_INCONSISTENT,
            FabricError::StateDivergence { .. } => E_FABRIC_STATE_DIVERGENCE,
            FabricError::Port { .. } => E_FABRIC_PORT_FAULT,
        }
    }

    pub const fn name(&self) -> &'static str {
        match self {
            FabricError::ContinuationReplay { .. } => "E_FABRIC_CONTINUATION_REPLAY",
            FabricError::ContinuationTamper => "E_FABRIC_CONTINUATION_TAMPER",
            FabricError::CapEscalation { .. } => "E_FABRIC_CAP_ESCALATION",
            FabricError::AdmitDenied { .. } => "E_FABRIC_ADMIT_DENIED",
            FabricError::SsaMismatch => "E_FABRIC_SSA_MISMATCH",
            FabricError::DishonestTrustLabel { .. } => "E_FABRIC_DISHONEST_TRUST_LABEL",
            FabricError::ArtifactDigestMismatch { .. } => "E_FABRIC_ARTIFACT_DIGEST_MISMATCH",
            FabricError::WrongKernel => "E_FABRIC_WRONG_KERNEL",
            FabricError::LedgerFull => "E_FABRIC_LEDGER_FULL",
            FabricError::CounterExhausted => "E_FABRIC_COUNTER_EXHAUSTED",
            FabricError::ContTableFull { .. } => "E_FABRIC_CONT_TABLE_FULL",
            FabricError::CapTicketDenied { .. } => "E_FABRIC_CAP_TICKET_DENIED",
            FabricError::ContKernel { .. } => "E_FABRIC_CONT_KERNEL",
            FabricError::GateInconsistent { .. } => "E_FABRIC_GATE_INCONSISTENT",
            FabricError::StateDivergence { .. } => "E_FABRIC_STATE_DIVERGENCE",
            FabricError::Port { .. } => "E_FABRIC_PORT_FAULT",
        }
    }
}

impl fmt::Display for FabricError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ({}): {:?}", self.name(), self.code(), self)
    }
}

// ----------------------------------------------------------------------------------------------
// Artifacts & capsules
// ----------------------------------------------------------------------------------------------

/// Untrusted compiler output describing one target artifact (as reported by `noble-lower`).
#[derive(Clone, Copy, Debug)]
pub struct CompiledArtifactInput<'a> {
    pub target: FabricTarget,
    pub fn_name: &'a str,
    pub ssa_blake3_hex: &'a str,
    pub bytes: &'a [u8],
    /// `raw_text_blake3` (x86-64) / `wasm_raw_blake3` (wasm32) reported by the compiler.
    pub reported_raw_blake3_hex: &'a str,
    /// `trust_role` (x86-64) / `verification_tier` (wasm32) reported by the compiler.
    pub reported_trust_label: &'a str,
    /// `host_wasm_jit_outside_lean_tcb` reported by the compiler (`false` for x86-64).
    pub reported_host_wasm_jit_outside_lean_tcb: bool,
}

/// A validated target artifact (private constructor; digest recomputed from the bytes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FabricArtifact {
    target: FabricTarget,
    artifact_blake3: Blake3Digest,
    byte_len: u64,
}

impl FabricArtifact {
    pub const fn target(&self) -> FabricTarget {
        self.target
    }
    pub const fn artifact_blake3(&self) -> Blake3Digest {
        self.artifact_blake3
    }
    pub const fn byte_len(&self) -> u64 {
        self.byte_len
    }
    pub const fn verification_tier(&self) -> VerificationTier {
        self.target.verification_tier()
    }
    pub const fn host_wasm_jit_outside_lean_tcb(&self) -> bool {
        self.target.host_wasm_jit_outside_lean_tcb()
    }

    fn validate(
        input: &CompiledArtifactInput<'_>,
        want: FabricTarget,
    ) -> Result<Self, FabricError> {
        let CompiledArtifactInput {
            target,
            fn_name: _,
            ssa_blake3_hex: _,
            bytes,
            reported_raw_blake3_hex,
            reported_trust_label,
            reported_host_wasm_jit_outside_lean_tcb,
        } = *input;
        if target != want
            || reported_trust_label != want.expected_label()
            || reported_host_wasm_jit_outside_lean_tcb != want.host_wasm_jit_outside_lean_tcb()
        {
            return Err(FabricError::DishonestTrustLabel { target: want });
        }
        let wasm_magic_ok = match want {
            FabricTarget::X86_64Native => true,
            FabricTarget::Wasm32Portable => bytes.get(0..4) == Some(b"\0asm".as_slice()),
        };
        if bytes.is_empty() || !wasm_magic_ok {
            return Err(FabricError::ArtifactDigestMismatch { target: want });
        }
        let computed = Blake3Digest::of(bytes);
        let reported = Blake3Digest::from_hex(reported_raw_blake3_hex)
            .ok_or(FabricError::ArtifactDigestMismatch { target: want })?;
        if !computed.ct_eq(&reported) {
            return Err(FabricError::ArtifactDigestMismatch { target: want });
        }
        let byte_len = u64::try_from(bytes.len())
            .map_err(|_| FabricError::ArtifactDigestMismatch { target: want })?;
        Ok(Self {
            target: want,
            artifact_blake3: computed,
            byte_len,
        })
    }
}

/// One canonical `.nssa` source bound to its dual-compiled x86-64 and wasm32 artifacts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FabricCapsule {
    fn_name: String,
    ssa_blake3: Blake3Digest,
    x86: FabricArtifact,
    wasm: FabricArtifact,
    capsule_id: Blake3Digest,
}

impl FabricCapsule {
    /// Bind both untrusted compiler outputs; fails closed on any ssa/fn/label/digest mismatch.
    pub fn bind(
        x86: &CompiledArtifactInput<'_>,
        wasm: &CompiledArtifactInput<'_>,
    ) -> Result<Self, FabricError> {
        if x86.fn_name.is_empty() || x86.fn_name != wasm.fn_name {
            return Err(FabricError::SsaMismatch);
        }
        let ssa_x = Blake3Digest::from_hex(x86.ssa_blake3_hex).ok_or(FabricError::SsaMismatch)?;
        let ssa_w = Blake3Digest::from_hex(wasm.ssa_blake3_hex).ok_or(FabricError::SsaMismatch)?;
        if !ssa_x.ct_eq(&ssa_w) {
            return Err(FabricError::SsaMismatch);
        }
        let x86_art = FabricArtifact::validate(x86, FabricTarget::X86_64Native)?;
        let wasm_art = FabricArtifact::validate(wasm, FabricTarget::Wasm32Portable)?;
        let capsule_id = capsule_digest(x86.fn_name, &ssa_x, &x86_art, &wasm_art);
        Ok(Self {
            fn_name: String::from(x86.fn_name),
            ssa_blake3: ssa_x,
            x86: x86_art,
            wasm: wasm_art,
            capsule_id,
        })
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }
    pub const fn ssa_blake3(&self) -> Blake3Digest {
        self.ssa_blake3
    }
    pub const fn capsule_id(&self) -> Blake3Digest {
        self.capsule_id
    }
    pub const fn artifact(&self, target: FabricTarget) -> &FabricArtifact {
        match target {
            FabricTarget::X86_64Native => &self.x86,
            FabricTarget::Wasm32Portable => &self.wasm,
        }
    }
}

fn capsule_digest(
    fn_name: &str,
    ssa: &Blake3Digest,
    x86: &FabricArtifact,
    wasm: &FabricArtifact,
) -> Blake3Digest {
    let mut h = blake3::Hasher::new();
    h.update(FABRIC_CAPSULE_DOMAIN);
    h.update(
        &u64::try_from(fn_name.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    h.update(fn_name.as_bytes());
    h.update(ssa.as_bytes());
    for art in [x86, wasm] {
        let FabricArtifact {
            target,
            artifact_blake3,
            byte_len,
        } = art;
        h.update(&target.code().to_le_bytes());
        h.update(target.verification_tier().canonical_name().as_bytes());
        h.update(&[u8::from(target.host_wasm_jit_outside_lean_tcb())]);
        h.update(artifact_blake3.as_bytes());
        h.update(&byte_len.to_le_bytes());
    }
    Blake3Digest(*h.finalize().as_bytes())
}

// ----------------------------------------------------------------------------------------------
// Hexagonal execution port
// ----------------------------------------------------------------------------------------------

/// Live execution port: runs the compiled gate / continuation kernels on a concrete target.
pub trait FabricExecPort {
    /// Run `agent_eval_admit(manifest, policy, manifest_len, flags)` on `target`.
    fn run_gate(
        &mut self,
        target: FabricTarget,
        manifest: &[u8; GATE_MANIFEST_BYTES],
        policy: &mut [u8; GATE_POLICY_BYTES],
        manifest_len: u64,
        flags: u64,
    ) -> Result<i64, PortFault>;

    /// Run `os_cont_suspend_exec(tbl, io, op, 0)` on `target`.
    fn run_cont(
        &mut self,
        target: FabricTarget,
        tbl: &mut [u8; CONT_TABLE_BYTES],
        io: &mut [u8; CONT_IO_BYTES],
        op: ContOp,
    ) -> Result<i64, PortFault>;
}

/// Pure in-process port backed by the [`reference`] oracle (for unit tests and no-target hosts).
#[derive(Clone, Copy, Debug, Default)]
pub struct ReferenceFabricPort;

impl FabricExecPort for ReferenceFabricPort {
    fn run_gate(
        &mut self,
        _target: FabricTarget,
        manifest: &[u8; GATE_MANIFEST_BYTES],
        policy: &mut [u8; GATE_POLICY_BYTES],
        manifest_len: u64,
        flags: u64,
    ) -> Result<i64, PortFault> {
        Ok(reference::agent_eval_admit(
            manifest,
            policy,
            manifest_len,
            flags,
        ))
    }

    fn run_cont(
        &mut self,
        _target: FabricTarget,
        tbl: &mut [u8; CONT_TABLE_BYTES],
        io: &mut [u8; CONT_IO_BYTES],
        op: ContOp,
    ) -> Result<i64, PortFault> {
        Ok(reference::os_cont_suspend_exec(tbl, io, op.code()))
    }
}

// ----------------------------------------------------------------------------------------------
// Admission
// ----------------------------------------------------------------------------------------------

/// Per-target admission policy ceiling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetPolicy {
    pub grant_rights: u64,
    pub max_stack_bytes: u64,
    pub max_mem_bytes: u64,
    pub max_fuel: u64,
    pub host_isa_mask: u64,
}

/// Admission request for one execution (nonce is assigned by the runner, monotonic).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmissionRequest {
    pub artifact_blake3: Blake3Digest,
    pub req_rights: u64,
    pub req_stack_bytes: u64,
    pub req_mem_bytes: u64,
    pub req_fuel: u64,
    pub required_isa: u64,
}

impl AdmissionRequest {
    /// Request bound to the workload artifact of `target` in `capsule`.
    pub const fn for_target(
        capsule: &FabricCapsule,
        target: FabricTarget,
        req_rights: u64,
        required_isa: u64,
    ) -> Self {
        Self {
            artifact_blake3: capsule.artifact(target).artifact_blake3(),
            req_rights,
            req_stack_bytes: 512,
            req_mem_bytes: CONT_TABLE_BYTES as u64,
            req_fuel: 4_096,
            required_isa,
        }
    }

    fn encode(&self, nonce: u64) -> [u8; GATE_MANIFEST_BYTES] {
        let AdmissionRequest {
            artifact_blake3,
            req_rights,
            req_stack_bytes,
            req_mem_bytes,
            req_fuel,
            required_isa,
        } = *self;
        let mut m = [0u8; GATE_MANIFEST_BYTES];
        wr64(&mut m, 0, GATE_MANIFEST_MAGIC);
        m[8..12].copy_from_slice(&1u32.to_le_bytes());
        m[12..16].copy_from_slice(&128u32.to_le_bytes());
        wr64(&mut m, 16, 128);
        wr64(&mut m, 24, 0);
        m[32..64].copy_from_slice(artifact_blake3.as_bytes());
        wr64(&mut m, 64, req_rights);
        wr64(&mut m, 72, req_stack_bytes);
        wr64(&mut m, 80, req_mem_bytes);
        wr64(&mut m, 88, req_fuel);
        wr64(&mut m, 96, required_isa);
        wr64(&mut m, 104, nonce);
        wr64(&mut m, 112, 0);
        wr64(&mut m, 120, 0);
        m
    }
}

fn encode_policy(
    expected: &Blake3Digest,
    policy: &TargetPolicy,
    grant_rights: u64,
    last_seen_nonce: u64,
) -> [u8; GATE_POLICY_BYTES] {
    let TargetPolicy {
        grant_rights: _,
        max_stack_bytes,
        max_mem_bytes,
        max_fuel,
        host_isa_mask,
    } = *policy;
    let mut p = [0u8; GATE_POLICY_BYTES];
    p[0..32].copy_from_slice(expected.as_bytes());
    wr64(&mut p, 32, grant_rights);
    wr64(&mut p, 40, max_stack_bytes);
    wr64(&mut p, 48, max_mem_bytes);
    wr64(&mut p, 56, max_fuel);
    wr64(&mut p, 64, host_isa_mask);
    wr64(&mut p, 72, GATE_MANIFEST_BYTES as u64);
    wr64(&mut p, 80, 0);
    wr64(&mut p, 88, last_seen_nonce);
    p
}

/// Receipt of an ALLOW decision by the self-hosted gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmissionReceipt {
    pub target: FabricTarget,
    pub nonce: u64,
    pub effective_rights: u64,
}

// ----------------------------------------------------------------------------------------------
// Linear continuation token
// ----------------------------------------------------------------------------------------------

/// Affine (move-only, no `Clone`/`Copy`) sealed continuation token.
///
/// Wire layout (176 B, little-endian):
/// `[0..8)` magic, `[8..16)` token_id, `[16..24)` origin target, `[24..32)` sealed_rights,
/// `[32..40)` source `SERIALIZE_CHECK` checksum, `[40..48)` admission nonce,
/// `[48..80)` workload capsule_id, `[80..144)` 64-byte POD slot, `[144..176)` keyed BLAKE3 MAC.
#[derive(Debug, PartialEq, Eq)]
pub struct LinearContinuationToken {
    wire: [u8; TOKEN_WIRE_BYTES],
}

impl LinearContinuationToken {
    /// Transport encoding (the token itself stays affine; copies of the wire are untrusted).
    pub const fn to_wire(&self) -> [u8; TOKEN_WIRE_BYTES] {
        self.wire
    }

    /// Re-materialize an UNTRUSTED token from wire bytes (verified only on resume).
    pub const fn from_wire(wire: [u8; TOKEN_WIRE_BYTES]) -> Self {
        Self { wire }
    }

    /// Untrusted 64-byte POD view (for diagnostics / parity reporting).
    pub fn pod_bytes(&self) -> [u8; CONT_POD_BYTES] {
        let mut pod = [0u8; CONT_POD_BYTES];
        pod.copy_from_slice(&self.wire[TOKEN_POD_OFFSET..TOKEN_MAC_OFFSET]);
        pod
    }

    /// Untrusted origin target code (diagnostics only).
    pub fn origin_unverified(&self) -> Option<FabricTarget> {
        FabricTarget::from_code(rd64(&self.wire, 16))
    }
}

fn token_mac(key: &[u8; 32], body: &[u8]) -> blake3::Hash {
    let mut h = blake3::Hasher::new_keyed(key);
    h.update(FABRIC_TOKEN_MAC_DOMAIN);
    h.update(body);
    h.finalize()
}

/// Verified, parsed token fields (only constructible after MAC verification).
struct VerifiedTokenFields {
    token_id: u64,
    origin: FabricTarget,
    sealed_rights: u64,
    src_checksum: u64,
    capsule_id: Blake3Digest,
    pod: [u8; CONT_POD_BYTES],
}

fn verify_token(
    key: &[u8; 32],
    token: &LinearContinuationToken,
) -> Result<VerifiedTokenFields, FabricError> {
    let w = &token.wire;
    let mut tag = [0u8; 32];
    tag.copy_from_slice(&w[TOKEN_MAC_OFFSET..TOKEN_WIRE_BYTES]);
    let mac_ok = token_mac(key, &w[..TOKEN_MAC_OFFSET]) == blake3::Hash::from(tag);
    if !mac_ok || rd64(w, 0) != FABRIC_TOKEN_MAGIC {
        return Err(FabricError::ContinuationTamper);
    }
    let origin = FabricTarget::from_code(rd64(w, 16)).ok_or(FabricError::ContinuationTamper)?;
    let mut cid = [0u8; 32];
    cid.copy_from_slice(&w[TOKEN_CAPSULE_OFFSET..TOKEN_POD_OFFSET]);
    let mut pod = [0u8; CONT_POD_BYTES];
    pod.copy_from_slice(&w[TOKEN_POD_OFFSET..TOKEN_MAC_OFFSET]);
    Ok(VerifiedTokenFields {
        token_id: rd64(w, 8),
        origin,
        sealed_rights: rd64(w, 24),
        src_checksum: rd64(w, 32),
        capsule_id: Blake3Digest(cid),
        pod,
    })
}

/// Bounded single-use ledger of outstanding token ids (zero unbounded growth).
#[derive(Debug)]
struct OutstandingLedger {
    ids: Vec<u64>,
}

impl OutstandingLedger {
    fn new() -> Self {
        Self {
            ids: Vec::with_capacity(MAX_OUTSTANDING_TOKENS),
        }
    }

    fn insert(&mut self, id: u64) -> Result<(), FabricError> {
        if self.ids.len() >= MAX_OUTSTANDING_TOKENS {
            return Err(FabricError::LedgerFull);
        }
        self.ids.push(id);
        Ok(())
    }

    fn contains(&self, id: u64) -> bool {
        self.ids.contains(&id)
    }

    fn burn(&mut self, id: u64) -> bool {
        match self.ids.iter().position(|&x| x == id) {
            Some(pos) => {
                self.ids.swap_remove(pos);
                true
            }
            None => false,
        }
    }

    fn len(&self) -> usize {
        self.ids.len()
    }
}

// ----------------------------------------------------------------------------------------------
// Runner
// ----------------------------------------------------------------------------------------------

/// Suspend request on the source target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SuspendRequest {
    pub owner_sip: u64,
    pub step: ContStep,
    pub cap_ticket: u64,
    pub state0: u64,
    pub state1: u64,
}

/// Resume request on the destination target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResumeRequest {
    pub cap_ticket: u64,
    pub reply_val: u64,
}

/// Successful teleport-resume receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResumeReceipt {
    pub origin: FabricTarget,
    pub dest: FabricTarget,
    pub token_id: u64,
    pub dest_slot: u64,
    pub src_checksum: u64,
    pub dest_checksum: u64,
    pub result: i64,
    pub admission: AdmissionReceipt,
}

/// Runner construction parameters.
#[derive(Debug)]
pub struct FabricRunnerConfig<P> {
    pub gate: FabricCapsule,
    pub workload: FabricCapsule,
    pub port: P,
    /// Session secret from which the token MAC key is derived (`derive_key`).
    pub session_secret: [u8; 32],
    pub x86_policy: TargetPolicy,
    pub wasm_policy: TargetPolicy,
}

/// Fabric statistics (monotone counters, saturating).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FabricStats {
    pub admissions_allowed: u64,
    pub admissions_denied: u64,
    pub suspends: u64,
    pub resumes: u64,
    pub shadow_parity_checks: u64,
    pub fail_closed_rejections: u64,
}

/// End-to-end verified multi-target fabric runner.
#[derive(Debug)]
pub struct VerifiedFabricRunner<P: FabricExecPort> {
    gate: FabricCapsule,
    workload: FabricCapsule,
    port: P,
    token_key: [u8; 32],
    policies: [TargetPolicy; 2],
    last_seen_nonce: [u64; 2],
    tables: [[u8; CONT_TABLE_BYTES]; 2],
    next_nonce: u64,
    next_token_id: u64,
    ledger: OutstandingLedger,
    stats: FabricStats,
}

impl<P: FabricExecPort> VerifiedFabricRunner<P> {
    pub fn new(config: FabricRunnerConfig<P>) -> Result<Self, FabricError> {
        let FabricRunnerConfig {
            gate,
            workload,
            port,
            session_secret,
            x86_policy,
            wasm_policy,
        } = config;
        if gate.fn_name() != GATE_FN_NAME || workload.fn_name() != CONT_FN_NAME {
            return Err(FabricError::WrongKernel);
        }
        Ok(Self {
            gate,
            workload,
            port,
            token_key: blake3::derive_key(FABRIC_TOKEN_KEY_CONTEXT, &session_secret),
            policies: [x86_policy, wasm_policy],
            last_seen_nonce: [0, 0],
            tables: [[0u8; CONT_TABLE_BYTES]; 2],
            next_nonce: 1,
            next_token_id: 1,
            ledger: OutstandingLedger::new(),
            stats: FabricStats::default(),
        })
    }

    pub const fn gate_capsule(&self) -> &FabricCapsule {
        &self.gate
    }
    pub const fn workload_capsule(&self) -> &FabricCapsule {
        &self.workload
    }
    pub const fn stats(&self) -> FabricStats {
        self.stats
    }
    pub fn port_mut(&mut self) -> &mut P {
        &mut self.port
    }
    /// Tear down the runner and return the execution port (e.g. to shut live targets down).
    pub fn into_port(self) -> P {
        self.port
    }
    pub fn outstanding_tokens(&self) -> usize {
        self.ledger.len()
    }
    /// Snapshot of the runner-held continuation table of `target`.
    pub const fn table(&self, target: FabricTarget) -> &[u8; CONT_TABLE_BYTES] {
        &self.tables[target.index()]
    }

    fn reject(&mut self, e: FabricError) -> FabricError {
        self.stats.fail_closed_rejections = self.stats.fail_closed_rejections.saturating_add(1);
        e
    }

    fn take_nonce(&mut self) -> Result<u64, FabricError> {
        let n = self.next_nonce;
        self.next_nonce = n.checked_add(1).ok_or(FabricError::CounterExhausted)?;
        Ok(n)
    }

    /// Shadow-checked gate call.
    fn gate_checked(
        &mut self,
        target: FabricTarget,
        manifest: &[u8; GATE_MANIFEST_BYTES],
        policy: &mut [u8; GATE_POLICY_BYTES],
    ) -> Result<i64, FabricError> {
        let mut shadow = *policy;
        let want = reference::agent_eval_admit(manifest, &mut shadow, 128, 0);
        let got = self
            .port
            .run_gate(target, manifest, policy, 128, 0)
            .map_err(|fault| FabricError::Port { target, fault })?;
        if got != want || shadow != *policy {
            return Err(FabricError::StateDivergence {
                target,
                what: "agent_eval_admit",
            });
        }
        self.stats.shadow_parity_checks = self.stats.shadow_parity_checks.saturating_add(1);
        Ok(got)
    }

    /// Shadow-checked continuation kernel call on the runner-held table of `target`.
    fn cont_checked(
        &mut self,
        target: FabricTarget,
        io: &mut [u8; CONT_IO_BYTES],
        op: ContOp,
    ) -> Result<i64, FabricError> {
        let idx = target.index();
        let mut shadow_tbl = self.tables[idx];
        let mut shadow_io = *io;
        let want = reference::os_cont_suspend_exec(&mut shadow_tbl, &mut shadow_io, op.code());
        let mut tbl = self.tables[idx];
        let got = self
            .port
            .run_cont(target, &mut tbl, io, op)
            .map_err(|fault| FabricError::Port { target, fault })?;
        if got != want || shadow_tbl != tbl || shadow_io != *io {
            return Err(FabricError::StateDivergence {
                target,
                what: "os_cont_suspend_exec",
            });
        }
        self.tables[idx] = tbl;
        self.stats.shadow_parity_checks = self.stats.shadow_parity_checks.saturating_add(1);
        Ok(got)
    }

    /// Run the self-hosted admission gate on `target` with `grant = ceiling & policy.grant`.
    fn admit_inner(
        &mut self,
        target: FabricTarget,
        req: &AdmissionRequest,
        grant_ceiling: u64,
    ) -> Result<AdmissionReceipt, FabricError> {
        let idx = target.index();
        let policy_cfg = self.policies[idx];
        let grant = grant_ceiling & policy_cfg.grant_rights;
        let expected = self.workload.artifact(target).artifact_blake3();
        let last = self.last_seen_nonce[idx];
        let mut policy = encode_policy(&expected, &policy_cfg, grant, last);
        let nonce = self.take_nonce()?;
        let manifest = req.encode(nonce);
        let rc = self.gate_checked(target, &manifest, &mut policy)?;
        let audit_decision = u64_as_i64(rd64(&policy, 96));
        let audit_rights = rd64(&policy, 112);
        let new_last = rd64(&policy, 88);
        if audit_decision != rc {
            return Err(FabricError::GateInconsistent { target, code: rc });
        }
        if rc == 0 {
            // Defense in depth: the gate's ALLOW must be consistent with the Rust-side view.
            let attenuated = req.req_rights != 0 && (req.req_rights & !grant) == 0;
            if !attenuated || new_last != nonce || audit_rights != (req.req_rights & grant) {
                return Err(FabricError::GateInconsistent { target, code: rc });
            }
            self.last_seen_nonce[idx] = new_last;
            self.stats.admissions_allowed = self.stats.admissions_allowed.saturating_add(1);
            return Ok(AdmissionReceipt {
                target,
                nonce,
                effective_rights: audit_rights,
            });
        }
        if new_last != last {
            return Err(FabricError::GateInconsistent { target, code: rc });
        }
        self.stats.admissions_denied = self.stats.admissions_denied.saturating_add(1);
        match GateDenial::from_code(rc) {
            Some(GateDenial::CapEscalation) => Err(FabricError::CapEscalation {
                target,
                requested: req.req_rights,
                granted: grant,
            }),
            Some(denial) => Err(FabricError::AdmitDenied { target, denial }),
            None => Err(FabricError::GateInconsistent { target, code: rc }),
        }
    }

    /// Admit one execution of the workload on `target` (self-hosted pre-gate only).
    pub fn admit_execution(
        &mut self,
        target: FabricTarget,
        req: &AdmissionRequest,
    ) -> Result<AdmissionReceipt, FabricError> {
        self.admit_inner(target, req, u64::MAX)
            .map_err(|e| self.reject(e))
    }

    /// Reclaim CONSUMED (dead) POD slots so the kernel's lowest-FREE scan can reuse them.
    fn reclaim_consumed_slots(&mut self, target: FabricTarget) {
        let tbl = &mut self.tables[target.index()];
        for slot in 0..CONT_SLOT_COUNT {
            let base = CONT_SLOT_BASE + slot * CONT_POD_BYTES;
            if rd64(tbl, base) == CONT_STATUS_CONSUMED {
                tbl[base..base + CONT_POD_BYTES].fill(0);
            }
        }
    }

    /// Admit, suspend on `origin`, checksum, cancel the source slot and seal a linear token.
    pub fn suspend(
        &mut self,
        origin: FabricTarget,
        req: &AdmissionRequest,
        sreq: &SuspendRequest,
    ) -> Result<LinearContinuationToken, FabricError> {
        self.suspend_inner(origin, req, sreq)
            .map_err(|e| self.reject(e))
    }

    fn suspend_inner(
        &mut self,
        origin: FabricTarget,
        req: &AdmissionRequest,
        sreq: &SuspendRequest,
    ) -> Result<LinearContinuationToken, FabricError> {
        let SuspendRequest {
            owner_sip,
            step,
            cap_ticket,
            state0,
            state1,
        } = *sreq;
        if self.ledger.len() >= MAX_OUTSTANDING_TOKENS {
            return Err(FabricError::LedgerFull);
        }
        let admission = self.admit_inner(origin, req, u64::MAX)?;
        self.reclaim_consumed_slots(origin);

        let mut io = [0u8; CONT_IO_BYTES];
        wr64(&mut io, 0, owner_sip);
        wr64(&mut io, 8, step.tag());
        wr64(&mut io, 16, cap_ticket);
        wr64(&mut io, 24, state0);
        wr64(&mut io, 32, state1);
        let rc = self.cont_checked(origin, &mut io, ContOp::Suspend)?;
        let slot = match usize::try_from(rc) {
            Ok(s) if s < CONT_SLOT_COUNT => s,
            Ok(_) | Err(_) => {
                return Err(if rc == E_FABRIC_CONT_TABLE_FULL {
                    FabricError::ContTableFull { target: origin }
                } else {
                    FabricError::ContKernel {
                        target: origin,
                        op: ContOp::Suspend,
                        code: rc,
                    }
                })
            }
        };
        let slot_u64 = u64::try_from(slot).map_err(|_| FabricError::CounterExhausted)?;

        let mut io_chk = [0u8; CONT_IO_BYTES];
        wr64(&mut io_chk, 0, slot_u64);
        let checksum = i64_bits(self.cont_checked(origin, &mut io_chk, ContOp::SerializeCheck)?);

        let base = CONT_SLOT_BASE + slot * CONT_POD_BYTES;
        let mut pod = [0u8; CONT_POD_BYTES];
        pod.copy_from_slice(&self.tables[origin.index()][base..base + CONT_POD_BYTES]);

        // Move semantics: cancel the source copy so the sealed token is the only live copy.
        let mut io_cancel = [0u8; CONT_IO_BYTES];
        wr64(&mut io_cancel, 0, slot_u64);
        wr64(&mut io_cancel, 8, owner_sip);
        let crc = self.cont_checked(origin, &mut io_cancel, ContOp::Cancel)?;
        if crc != 0 {
            return Err(FabricError::ContKernel {
                target: origin,
                op: ContOp::Cancel,
                code: crc,
            });
        }

        let token_id = self.next_token_id;
        self.next_token_id = token_id
            .checked_add(1)
            .ok_or(FabricError::CounterExhausted)?;
        self.ledger.insert(token_id)?;

        let mut wire = [0u8; TOKEN_WIRE_BYTES];
        wr64(&mut wire, 0, FABRIC_TOKEN_MAGIC);
        wr64(&mut wire, 8, token_id);
        wr64(&mut wire, 16, origin.code());
        wr64(&mut wire, 24, admission.effective_rights);
        wr64(&mut wire, 32, checksum);
        wr64(&mut wire, 40, admission.nonce);
        wire[TOKEN_CAPSULE_OFFSET..TOKEN_POD_OFFSET]
            .copy_from_slice(self.workload.capsule_id().as_bytes());
        wire[TOKEN_POD_OFFSET..TOKEN_MAC_OFFSET].copy_from_slice(&pod);
        let mac = token_mac(&self.token_key, &wire[..TOKEN_MAC_OFFSET]);
        wire[TOKEN_MAC_OFFSET..].copy_from_slice(mac.as_bytes());
        self.stats.suspends = self.stats.suspends.saturating_add(1);
        Ok(LinearContinuationToken { wire })
    }

    /// Verify, admit on `dest`, import, and single-use resume a sealed continuation token.
    pub fn teleport_resume(
        &mut self,
        token: LinearContinuationToken,
        dest: FabricTarget,
        req: &AdmissionRequest,
        rreq: &ResumeRequest,
    ) -> Result<ResumeReceipt, FabricError> {
        self.resume_inner(&token, dest, req, rreq)
            .map_err(|e| self.reject(e))
    }

    fn resume_inner(
        &mut self,
        token: &LinearContinuationToken,
        dest: FabricTarget,
        req: &AdmissionRequest,
        rreq: &ResumeRequest,
    ) -> Result<ResumeReceipt, FabricError> {
        let ResumeRequest {
            cap_ticket,
            reply_val,
        } = *rreq;
        let VerifiedTokenFields {
            token_id,
            origin,
            sealed_rights,
            src_checksum,
            capsule_id,
            pod,
        } = verify_token(&self.token_key, token)?;
        if !capsule_id.ct_eq(&self.workload.capsule_id()) {
            return Err(FabricError::ContinuationTamper);
        }
        if !self.ledger.contains(token_id) {
            return Err(if token_id < self.next_token_id {
                FabricError::ContinuationReplay { token_id }
            } else {
                FabricError::ContinuationTamper
            });
        }
        // Capability attenuation across teleport is enforced BY THE SELF-HOSTED GATE on `dest`.
        let admission = self.admit_inner(dest, req, sealed_rights)?;

        let status = rd64(&pod, 0);
        let tag = rd64(&pod, 16);
        if status != CONT_STATUS_SUSPENDED || !(1..=4).contains(&tag) {
            return Err(FabricError::ContinuationTamper);
        }

        let didx = dest.index();
        let snapshot = self.tables[didx];
        let slot = (0..CONT_SLOT_COUNT)
            .find(|&s| {
                rd64(&snapshot, CONT_SLOT_BASE + s * CONT_POD_BYTES) != CONT_STATUS_SUSPENDED
            })
            .ok_or(FabricError::ContTableFull { target: dest })?;
        let slot_u64 = u64::try_from(slot).map_err(|_| FabricError::CounterExhausted)?;
        let base = CONT_SLOT_BASE + slot * CONT_POD_BYTES;
        {
            let tbl = &mut self.tables[didx];
            tbl[base..base + CONT_POD_BYTES].copy_from_slice(&pod);
            let sc = rd64(tbl, 8).wrapping_add(1);
            wr64(tbl, 8, sc);
        }

        let mut io_chk = [0u8; CONT_IO_BYTES];
        wr64(&mut io_chk, 0, slot_u64);
        let dest_checksum = match self.cont_checked(dest, &mut io_chk, ContOp::SerializeCheck) {
            Ok(v) => i64_bits(v),
            Err(e) => {
                self.tables[didx] = snapshot;
                return Err(e);
            }
        };
        if dest_checksum != src_checksum {
            self.tables[didx] = snapshot;
            return Err(FabricError::StateDivergence {
                target: dest,
                what: "cross-ISA SERIALIZE_CHECK",
            });
        }

        // Linear single-use: burn BEFORE dispatch.
        if !self.ledger.burn(token_id) {
            self.tables[didx] = snapshot;
            return Err(FabricError::ContinuationReplay { token_id });
        }
        let mut io = [0u8; CONT_IO_BYTES];
        wr64(&mut io, 0, slot_u64);
        wr64(&mut io, 8, cap_ticket);
        wr64(&mut io, 16, reply_val);
        let rc = self.cont_checked(dest, &mut io, ContOp::Resume)?;
        let after_status = rd64(&self.tables[didx], base);
        if rc == E_FABRIC_CAP_TICKET_DENIED && after_status == CONT_STATUS_SUSPENDED {
            // Forged ticket: zero mutation in the kernel; roll back the import and un-burn.
            self.tables[didx] = snapshot;
            self.ledger.insert(token_id)?;
            return Err(FabricError::CapTicketDenied { target: dest });
        }
        let stored = rd64(&self.tables[didx], base + 48);
        if after_status != CONT_STATUS_CONSUMED || stored != i64_bits(rc) {
            return Err(FabricError::ContKernel {
                target: dest,
                op: ContOp::Resume,
                code: rc,
            });
        }
        self.stats.resumes = self.stats.resumes.saturating_add(1);
        Ok(ResumeReceipt {
            origin,
            dest,
            token_id,
            dest_slot: slot_u64,
            src_checksum,
            dest_checksum,
            result: rc,
            admission,
        })
    }
}

// ----------------------------------------------------------------------------------------------
// Pure Rust reference oracle (bit-for-bit with the `.nssa` kernels)
// ----------------------------------------------------------------------------------------------

/// Pure Rust reference semantics of the two fabric kernels.
pub mod reference {
    use super::{i64_bits, rd32, rd64, u64_as_i64, wr64, GATE_MANIFEST_MAGIC};
    use super::{CONT_IO_BYTES, CONT_TABLE_BYTES, GATE_MANIFEST_BYTES, GATE_POLICY_BYTES};

    /// `kernels/gatekeeper/agent_eval_admit.nssa` on a 128-byte header (the gate never reads
    /// trailer bytes).
    pub fn agent_eval_admit(
        manifest: &[u8; GATE_MANIFEST_BYTES],
        policy: &mut [u8; GATE_POLICY_BYTES],
        mlen: u64,
        flags: u64,
    ) -> i64 {
        let policy_max_len = rd64(policy, 72);
        let policy_resv = rd64(policy, 80);
        let last_nonce = rd64(policy, 88);
        let mut decision: i64 = -13;
        let mut fail_mask: u64 = 4096;
        let mut eff_rights: u64 = 0;
        let mut out_nonce = last_nonce;

        let policy_bad =
            (flags & !1u64) != 0 || !(128..=4096).contains(&policy_max_len) || policy_resv != 0;
        if !policy_bad {
            if mlen < 128 {
                decision = -1;
                fail_mask = 1;
            } else if mlen > 4096 || mlen > policy_max_len {
                decision = -2;
                fail_mask = 2;
            } else if rd64(manifest, 0) != GATE_MANIFEST_MAGIC {
                decision = -3;
                fail_mask = 4;
            } else if rd32(manifest, 8) != 1 {
                decision = -4;
                fail_mask = 8;
            } else {
                let hdr_bytes = rd32(manifest, 12);
                let decl_total = rd64(manifest, 16);
                let resv0 = rd64(manifest, 24);
                let trailer_len = rd64(manifest, 112);
                let resv1 = rd64(manifest, 120);
                let framing_bad = hdr_bytes != 128
                    || decl_total != mlen
                    || resv0 != 0
                    || resv1 != 0
                    || trailer_len > 3968
                    || 128u64.wrapping_add(trailer_len) != decl_total;
                if framing_bad {
                    decision = -5;
                    fail_mask = 16;
                } else {
                    let mut diff = 0u64;
                    for w in 0..4usize {
                        diff |= rd64(manifest, 32 + w * 8) ^ rd64(policy, w * 8);
                    }
                    let err_digest = u64::from(diff != 0);
                    let req_rights = rd64(manifest, 64);
                    let grant_rights = rd64(policy, 32);
                    let err_cap = u64::from(req_rights == 0 || (req_rights & !grant_rights) != 0);
                    let req_stack = rd64(manifest, 72);
                    let err_stack = u64::from(req_stack == 0 || req_stack > rd64(policy, 40));
                    let req_mem = rd64(manifest, 80);
                    let err_mem = u64::from(req_mem == 0 || req_mem > rd64(policy, 48));
                    let req_fuel = rd64(manifest, 88);
                    let err_fuel = u64::from(req_fuel == 0 || req_fuel > rd64(policy, 56));
                    let req_isa = rd64(manifest, 96);
                    let host_isa = rd64(policy, 64);
                    let err_isa = u64::from(req_isa == 0 || (req_isa & !host_isa) != 0);
                    let nonce = rd64(manifest, 104);
                    let err_nonce = u64::from(nonce <= last_nonce);
                    fail_mask = (err_digest << 5)
                        | (err_cap << 6)
                        | (err_stack << 7)
                        | (err_mem << 8)
                        | (err_fuel << 9)
                        | (err_isa << 10)
                        | (err_nonce << 11);
                    decision = if err_digest != 0 {
                        -6
                    } else if err_cap != 0 {
                        -7
                    } else if err_stack != 0 {
                        -8
                    } else if err_mem != 0 {
                        -9
                    } else if err_fuel != 0 {
                        -10
                    } else if err_isa != 0 {
                        -11
                    } else if err_nonce != 0 {
                        -12
                    } else {
                        eff_rights = req_rights & grant_rights;
                        out_nonce = nonce;
                        if (flags & 1) == 0 {
                            wr64(policy, 88, nonce);
                        }
                        0
                    };
                }
            }
        }
        wr64(policy, 96, i64_bits(decision));
        wr64(policy, 104, fail_mask);
        wr64(policy, 112, eff_rights);
        wr64(policy, 120, out_nonce);
        decision
    }

    /// `kernels/os/os_cont_suspend.nssa` (`%arg` is reserved and ignored).
    pub fn os_cont_suspend_exec(
        tbl: &mut [u8; CONT_TABLE_BYTES],
        io: &mut [u8; CONT_IO_BYTES],
        op: i64,
    ) -> i64 {
        const P_STATUS: usize = 64;
        const P_OWNER: usize = 72;
        const P_TAG: usize = 80;
        const P_TICKET: usize = 88;
        const P_S0: usize = 96;
        const P_S1: usize = 104;
        const P_RES: usize = 112;
        const P_GEN: usize = 120;
        const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
        let opu = i64_bits(op);

        let a0 = rd64(io, 0);
        let a1 = rd64(io, 8);
        let a2 = rd64(io, 16);
        let a3 = rd64(io, 24);
        let a4 = rd64(io, 32);

        let id_ok = a0 < 16;
        let s_off = usize::try_from((a0 << 6) & 0x3C0).unwrap_or(0);
        let sl_status = rd64(tbl, P_STATUS + s_off);
        let sl_owner = rd64(tbl, P_OWNER + s_off);
        let sl_tag = rd64(tbl, P_TAG + s_off);
        let sl_ticket = rd64(tbl, P_TICKET + s_off);
        let sl_s0 = rd64(tbl, P_S0 + s_off);
        let sl_s1 = rd64(tbl, P_S1 + s_off);
        let sl_gen = rd64(tbl, P_GEN + s_off);

        let is_cons = sl_status == 2;
        let is_susp = sl_status == 1;
        let sl_ready = is_susp && sl_tag.wrapping_sub(1) < 4;

        let mut ret: i64 = -2;

        if opu == 1 && a1.wrapping_sub(1) < 4 {
            let mut free_i: u64 = 16;
            for i in 0..16u64 {
                let j = 15 - i;
                let j_off = usize::try_from((j << 6) & 0x3C0).unwrap_or(0);
                if rd64(tbl, P_STATUS + j_off) == 0 {
                    free_i = j;
                }
            }
            if free_i < 16 {
                let f_off = usize::try_from((free_i << 6) & 0x3C0).unwrap_or(0);
                let g1 = rd64(tbl, 0).wrapping_add(1);
                wr64(tbl, 0, g1);
                let sc1 = rd64(tbl, 8).wrapping_add(1);
                wr64(tbl, 8, sc1);
                wr64(tbl, P_STATUS + f_off, 1);
                wr64(tbl, P_OWNER + f_off, a0);
                wr64(tbl, P_TAG + f_off, a1);
                wr64(tbl, P_TICKET + f_off, a2);
                wr64(tbl, P_S0 + f_off, a3);
                wr64(tbl, P_S1 + f_off, a4);
                wr64(tbl, P_RES + f_off, 0);
                wr64(tbl, P_GEN + f_off, g1);
                wr64(io, 40, g1);
                ret = u64_as_i64(free_i);
            } else {
                ret = -65;
            }
        }

        let is_slot_op = opu.wrapping_sub(2) < 3;
        if is_slot_op && id_ok {
            if is_cons {
                ret = -64;
            } else {
                if opu == 2 && sl_ready {
                    if sl_ticket == a1 {
                        wr64(tbl, P_STATUS + s_off, 2);
                        wr64(tbl, P_TICKET + s_off, 0);
                        let rsc = rd64(tbl, 8).wrapping_sub(1);
                        wr64(tbl, 8, rsc);
                        let res = match sl_tag {
                            1 => sl_s0.wrapping_add(a2) ^ sl_s1,
                            2 => sl_s0.wrapping_mul(31).wrapping_add(sl_s1).wrapping_add(a2),
                            3 => (sl_s0 ^ (sl_s1 << 3)).wrapping_add(a2),
                            _ => (sl_s0.wrapping_add(sl_s1) ^ a2.wrapping_mul(17))
                                .wrapping_add(sl_gen),
                        };
                        wr64(tbl, P_RES + s_off, res);
                        ret = u64_as_i64(res);
                    } else {
                        ret = -30;
                    }
                }
                if opu == 3 && is_susp {
                    if sl_owner == a1 {
                        wr64(tbl, P_STATUS + s_off, 2);
                        wr64(tbl, P_TICKET + s_off, 0);
                        let csc = rd64(tbl, 8).wrapping_sub(1);
                        wr64(tbl, 8, csc);
                        ret = 0;
                    } else {
                        ret = -30;
                    }
                }
                if opu == 4 && sl_ready {
                    let mut h: u64 = 0x517c_c1b7_2722_0a95;
                    for k in 0..8u64 {
                        let w_raw = u64::try_from(s_off).unwrap_or(0).wrapping_add(k << 3);
                        let w_off = usize::try_from(w_raw & 0x3F8).unwrap_or(0);
                        let w = rd64(tbl, P_STATUS + w_off);
                        h = h.wrapping_mul(FNV_PRIME) ^ w;
                    }
                    ret = u64_as_i64(h);
                }
            }
        }
        ret
    }
}

// ----------------------------------------------------------------------------------------------
// Unit tests (pure, reference port)
// ----------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn input<'a>(
        target: FabricTarget,
        fn_name: &'a str,
        ssa: &'a str,
        bytes: &'a [u8],
        digest_hex: &'a str,
    ) -> CompiledArtifactInput<'a> {
        CompiledArtifactInput {
            target,
            fn_name,
            ssa_blake3_hex: ssa,
            bytes,
            reported_raw_blake3_hex: digest_hex,
            reported_trust_label: target.expected_label(),
            reported_host_wasm_jit_outside_lean_tcb: target.host_wasm_jit_outside_lean_tcb(),
        }
    }

    fn capsule(fn_name: &str, seed: u8) -> FabricCapsule {
        let x86 = [0x90u8, seed, 0xC3];
        let wasm = [0u8, b'a', b's', b'm', 1, 0, 0, 0, seed];
        let ssa = Blake3Digest::of(&[seed]).to_hex();
        let dx = Blake3Digest::of(&x86).to_hex();
        let dw = Blake3Digest::of(&wasm).to_hex();
        FabricCapsule::bind(
            &input(FabricTarget::X86_64Native, fn_name, &ssa, &x86, &dx),
            &input(FabricTarget::Wasm32Portable, fn_name, &ssa, &wasm, &dw),
        )
        .expect("bind capsule")
    }

    fn policy(isa: u64) -> TargetPolicy {
        TargetPolicy {
            grant_rights: CAP_EVAL_PURE | CAP_READ_INPUT | CAP_CONT_TELEPORT,
            max_stack_bytes: 4096,
            max_mem_bytes: 1 << 20,
            max_fuel: 1 << 20,
            host_isa_mask: isa,
        }
    }

    fn runner() -> VerifiedFabricRunner<ReferenceFabricPort> {
        VerifiedFabricRunner::new(FabricRunnerConfig {
            gate: capsule(GATE_FN_NAME, 1),
            workload: capsule(CONT_FN_NAME, 2),
            port: ReferenceFabricPort,
            session_secret: [7u8; 32],
            x86_policy: policy(ISA_X86_64_BASE | ISA_AVX2),
            wasm_policy: policy(ISA_WASM32_V1),
        })
        .expect("runner")
    }

    fn req(
        r: &VerifiedFabricRunner<ReferenceFabricPort>,
        t: FabricTarget,
        rights: u64,
    ) -> AdmissionRequest {
        let isa = match t {
            FabricTarget::X86_64Native => ISA_X86_64_BASE,
            FabricTarget::Wasm32Portable => ISA_WASM32_V1,
        };
        AdmissionRequest::for_target(r.workload_capsule(), t, rights, isa)
    }

    #[test]
    fn teleport_roundtrip_replay_tamper_escalation() {
        let mut r = runner();
        let x = FabricTarget::X86_64Native;
        let w = FabricTarget::Wasm32Portable;
        let sreq = SuspendRequest {
            owner_sip: 7,
            step: ContStep::AfterIpc,
            cap_ticket: 0xAB,
            state0: 100,
            state1: 55,
        };
        let tok = r
            .suspend(x, &req(&r, x, CAP_EVAL_PURE | CAP_CONT_TELEPORT), &sreq)
            .expect("suspend");
        let wire = tok.to_wire();

        let mut bad = wire;
        bad[90] ^= 1;
        let e = r
            .teleport_resume(
                LinearContinuationToken::from_wire(bad),
                w,
                &req(&r, w, CAP_EVAL_PURE),
                &ResumeRequest {
                    cap_ticket: 0xAB,
                    reply_val: 23,
                },
            )
            .expect_err("tamper");
        assert_eq!(e.code(), E_FABRIC_CONTINUATION_TAMPER);

        let e = r
            .teleport_resume(
                LinearContinuationToken::from_wire(wire),
                w,
                &req(&r, w, CAP_EVAL_PURE | CAP_READ_INPUT),
                &ResumeRequest {
                    cap_ticket: 0xAB,
                    reply_val: 23,
                },
            )
            .expect_err("escalation");
        assert_eq!(e.code(), E_FABRIC_CAP_ESCALATION);

        let e = r
            .teleport_resume(
                LinearContinuationToken::from_wire(wire),
                w,
                &req(&r, w, CAP_EVAL_PURE),
                &ResumeRequest {
                    cap_ticket: 0xAC,
                    reply_val: 23,
                },
            )
            .expect_err("ticket");
        assert_eq!(e.code(), E_FABRIC_CAP_TICKET_DENIED);

        let ok = r
            .teleport_resume(
                tok,
                w,
                &req(&r, w, CAP_EVAL_PURE),
                &ResumeRequest {
                    cap_ticket: 0xAB,
                    reply_val: 23,
                },
            )
            .expect("resume");
        assert_eq!(ok.result, i64::try_from((100u64 + 23) ^ 55).expect("fits"));
        assert_eq!(ok.src_checksum, ok.dest_checksum);

        let e = r
            .teleport_resume(
                LinearContinuationToken::from_wire(wire),
                x,
                &req(&r, x, CAP_EVAL_PURE),
                &ResumeRequest {
                    cap_ticket: 0xAB,
                    reply_val: 23,
                },
            )
            .expect_err("replay");
        assert_eq!(e.code(), E_FABRIC_CONTINUATION_REPLAY);
        assert_eq!(r.outstanding_tokens(), 0);
    }

    #[test]
    fn capsule_rejects_dishonest_labels_and_ssa_mismatch() {
        let x86 = [0x90u8, 0xC3];
        let wasm = [0u8, b'a', b's', b'm', 1, 0, 0, 0];
        let ssa = Blake3Digest::of(b"a").to_hex();
        let ssa2 = Blake3Digest::of(b"b").to_hex();
        let dx = Blake3Digest::of(&x86).to_hex();
        let dw = Blake3Digest::of(&wasm).to_hex();
        let xi = input(FabricTarget::X86_64Native, "f", &ssa, &x86, &dx);
        let wi = input(FabricTarget::Wasm32Portable, "f", &ssa, &wasm, &dw);
        assert!(FabricCapsule::bind(&xi, &wi).is_ok());
        let w2 = input(FabricTarget::Wasm32Portable, "f", &ssa2, &wasm, &dw);
        assert_eq!(FabricCapsule::bind(&xi, &w2), Err(FabricError::SsaMismatch));
        let mut w3 = wi;
        w3.reported_host_wasm_jit_outside_lean_tcb = false;
        assert_eq!(
            FabricCapsule::bind(&xi, &w3),
            Err(FabricError::DishonestTrustLabel {
                target: FabricTarget::Wasm32Portable
            })
        );
        let w4 = input(FabricTarget::Wasm32Portable, "f", &ssa, &wasm, &dx);
        assert_eq!(
            FabricCapsule::bind(&xi, &w4),
            Err(FabricError::ArtifactDigestMismatch {
                target: FabricTarget::Wasm32Portable
            })
        );
    }
}
