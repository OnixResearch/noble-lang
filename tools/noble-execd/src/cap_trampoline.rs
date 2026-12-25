#![forbid(unsafe_code)]
//! Ultra-thin `#![no_std] + alloc` Typed Capability/Effect Trampoline for Pure `.nssa`
//! CLI/Daemon Shell State Machines.
//!
//! Invokes a [`ShellStepKernel`], decodes `%ctx[0..128)`, verifies the requested
//! [`CapEffectOp`] against a non-forgeable [`GrantedCapHandle`] in [`CapGrantTable`],
//! and dispatches strictly that single typed operation on [`CapabilityHost`].

use alloc::format;
use alloc::vec::Vec;

use noble_pcc_core::tcb_parsers::cap_trampoline_core as cap_core;

use crate::error::Failure;

pub const SHELL_CTX_BYTES: usize = 512;
pub const SHELL_IO_BYTES: usize = 512;
pub const EFFECT_HEADER_BYTES: usize = 128;
pub const MAX_EFFECT_ARG_LEN: usize = cap_core::CAP_MAX_KEY_BYTES as usize;
pub const MAX_CAP_GRANTS: usize = cap_core::CAP_MAX_GRANTS as usize;
pub const KERNEL_OP_STEP: i64 = 1;

pub const CAP_OP_READ_BIT: u8 = 1 << 0;
pub const CAP_OP_WRITE_OUT_BIT: u8 = 1 << 1;
pub const CAP_OP_STAT_BIT: u8 = 1 << 2;
pub const CAP_OP_SEAL_STAGE1_BIT: u8 = 1 << 3;
pub const CAP_OP_ALL_BITS: u8 = cap_core::CAP_ALL_OPS_MASK;

pub const E_CAP_UNKNOWN_EFFECT_OP: &str = "E_CAP_UNKNOWN_EFFECT_OP";
pub const E_CAP_PERMISSION_DENIED: &str = "E_CAP_PERMISSION_DENIED";
pub const E_CAP_MALFORMED_EFFECT: &str = "E_CAP_MALFORMED_EFFECT";
pub const E_CAP_INVALID_GRANT: &str = "E_CAP_INVALID_GRANT";

/// Closed typed capability/effect operation emitted by a pure `.nssa` shell kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapEffectOp {
    CapRead,
    CapWriteOut,
    CapStat,
    CapSealStage1,
    ExitOk,
    DenyForbidden,
}

impl CapEffectOp {
    /// Strict fail-closed decoder from `%ctx[0..8)` little-endian `u64`.
    pub fn from_u64(raw: u64) -> Result<Self, Failure> {
        match raw {
            cap_core::CAP_OP_READ => Ok(Self::CapRead),
            cap_core::CAP_OP_WRITE_OUT => Ok(Self::CapWriteOut),
            cap_core::CAP_OP_STAT => Ok(Self::CapStat),
            cap_core::CAP_OP_SEAL_STAGE1 => Ok(Self::CapSealStage1),
            cap_core::CAP_OP_EXIT_OK => Ok(Self::ExitOk),
            cap_core::CAP_OP_DENY_FORBIDDEN => Ok(Self::DenyForbidden),
            other => Err(Failure::new(
                E_CAP_UNKNOWN_EFFECT_OP,
                format!("unknown capability effect opcode {other}"),
            )),
        }
    }

    pub const fn as_u64(self) -> u64 {
        match self {
            Self::CapRead => cap_core::CAP_OP_READ,
            Self::CapWriteOut => cap_core::CAP_OP_WRITE_OUT,
            Self::CapStat => cap_core::CAP_OP_STAT,
            Self::CapSealStage1 => cap_core::CAP_OP_SEAL_STAGE1,
            Self::ExitOk => cap_core::CAP_OP_EXIT_OK,
            Self::DenyForbidden => cap_core::CAP_OP_DENY_FORBIDDEN,
        }
    }

    /// Required permission bit in [`GrantedCapHandle`] for host-dispatched ops.
    pub const fn required_mask_bit(self) -> Option<u8> {
        match self {
            Self::CapRead => Some(CAP_OP_READ_BIT),
            Self::CapWriteOut => Some(CAP_OP_WRITE_OUT_BIT),
            Self::CapStat => Some(CAP_OP_STAT_BIT),
            Self::CapSealStage1 => Some(CAP_OP_SEAL_STAGE1_BIT),
            Self::ExitOk | Self::DenyForbidden => None,
        }
    }
}

/// Non-forgeable capability handle minted exclusively inside [`CapGrantTable::grant`].
///
/// External code cannot forge a handle via struct literal construction:
///
/// ```compile_fail,E0451
/// use noble_execd::cap_trampoline::GrantedCapHandle;
/// let _forged = GrantedCapHandle { slot: 0, ops_mask: 0x0F };
/// ```
///
/// External code cannot destructure private fields of a handle:
///
/// ```compile_fail,E0451
/// use noble_execd::cap_trampoline::GrantedCapHandle;
/// fn steal_fields(handle: GrantedCapHandle) -> (u16, u8) {
///     let GrantedCapHandle { slot, ops_mask } = handle;
///     (slot, ops_mask)
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct GrantedCapHandle {
    slot: u16,
    ops_mask: u8,
}

impl GrantedCapHandle {
    pub const fn slot(&self) -> u16 {
        self.slot
    }

    pub const fn permits(&self, op: CapEffectOp) -> bool {
        match op.required_mask_bit() {
            Some(bit) => (self.ops_mask & bit) == bit,
            None => false,
        }
    }
}

/// Reference-monitor table holding bounded, validated [`GrantedCapHandle`] authorities.
#[derive(Debug, PartialEq, Eq)]
pub struct CapGrantTable {
    handles: Vec<GrantedCapHandle>,
}

impl CapGrantTable {
    pub const fn empty() -> Self {
        Self {
            handles: Vec::new(),
        }
    }

    pub fn grant(&mut self, slot: u16, ops_mask: u8) -> Result<(), Failure> {
        let dup = self.handles.iter().any(|h| h.slot == slot);
        let w =
            cap_core::verify_cap_grant_admission(slot, ops_mask, self.handles.len() as u64, dup)
                .map_err(|e| {
                    Failure::new(E_CAP_INVALID_GRANT, format!("cap grant rejected: {e:?}"))
                })?;
        self.handles.push(GrantedCapHandle {
            slot: w.slot(),
            ops_mask: w.ops_mask(),
        });
        Ok(())
    }

    pub fn len(&self) -> usize {
        self.handles.len()
    }

    pub fn is_empty(&self) -> bool {
        self.handles.is_empty()
    }

    pub fn authorize(&self, slot: u16, op: CapEffectOp) -> Result<&GrantedCapHandle, Failure> {
        let found = self.handles.iter().find(|h| h.slot == slot);
        let mask = found.map_or(0, |h| h.ops_mask);
        let w =
            cap_core::verify_cap_effect_authorization(op.as_u64(), slot, found.is_some(), mask, 0)
                .map_err(|e| match e {
                    cap_core::CoreCapTrampolineError::SlotNotGranted
                    | cap_core::CoreCapTrampolineError::EffectOpNotPermitted => {
                        Failure::new(E_CAP_PERMISSION_DENIED, format!("cap denied: {e:?}"))
                    }
                    other => malformed(&format!("cap effect invalid: {other:?}")),
                })?;
        if !w.requires_host_grant() {
            return Err(Failure::new(E_CAP_PERMISSION_DENIED, "non-host cap effect"));
        }
        found.ok_or_else(|| Failure::new(E_CAP_PERMISSION_DENIED, "ungranted cap slot"))
    }
}

/// Minimal 4-capability host port. Every operation requires a validated [`GrantedCapHandle`].
pub trait CapabilityHost {
    fn cap_read(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<Vec<u8>, Failure>;
    fn cap_write_out(&mut self, cap: &GrantedCapHandle, payload: &[u8]) -> Result<usize, Failure>;
    fn cap_stat(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<u64, Failure>;
    fn cap_seal_stage1(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<[u8; 32], Failure>;
}

/// Pure StoreWorld 4-arg `.nssa` shell step kernel port.
pub trait ShellStepKernel {
    fn step(
        &mut self,
        ctx: &mut [u8; SHELL_CTX_BYTES],
        io: &[u8; SHELL_IO_BYTES],
        op: i64,
        in_len: i64,
    ) -> i64;
}

/// Typed result of a single capability-confined shell step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapStepOutcome {
    Read {
        slot: u16,
        data: Vec<u8>,
    },
    WroteOut {
        slot: u16,
        bytes_written: usize,
    },
    Stat {
        slot: u16,
        byte_len: u64,
    },
    SealedStage1 {
        slot: u16,
        digest: [u8; 32],
    },
    ExitOk,
    Denied {
        kernel_rc: i64,
        effect_op: CapEffectOp,
    },
}

fn malformed(msg: &str) -> Failure {
    Failure::new(E_CAP_MALFORMED_EFFECT, msg)
}

fn read_u64_le(buf: &[u8; SHELL_CTX_BYTES], off: usize) -> Result<u64, Failure> {
    let end = off.checked_add(8).ok_or_else(|| malformed("offset wrap"))?;
    let bytes: [u8; 8] = buf
        .get(off..end)
        .and_then(|s| s.try_into().ok())
        .ok_or_else(|| malformed("header u64 OOB"))?;
    Ok(u64::from_le_bytes(bytes))
}

fn decode_slot_and_arg(ctx: &[u8; SHELL_CTX_BYTES]) -> Result<(u16, &[u8]), Failure> {
    let slot = u16::try_from(read_u64_le(ctx, 8)?).map_err(|_| malformed("cap_slot > u16"))?;
    let arg_len = usize::try_from(read_u64_le(ctx, 16)?).map_err(|_| malformed("arg_len OOB"))?;
    if arg_len > MAX_EFFECT_ARG_LEN {
        return Err(malformed("arg_len exceeds 64"));
    }
    let end = 24usize
        .checked_add(arg_len)
        .ok_or_else(|| malformed("arg end overflow"))?;
    let arg = ctx.get(24..end).ok_or_else(|| malformed("arg slice OOB"))?;
    Ok((slot, arg))
}

/// Invoke `kernel.step`, fail-closed decode `%ctx[0..128)`, authorize the capability handle,
/// and dispatch strictly the single matching typed operation on `host`.
pub fn run_cap_trampoline_step<K: ShellStepKernel, H: CapabilityHost>(
    kernel: &mut K,
    host: &mut H,
    grants: &CapGrantTable,
    ctx: &mut [u8; SHELL_CTX_BYTES],
    io: &[u8; SHELL_IO_BYTES],
    op: i64,
    in_len: i64,
) -> Result<CapStepOutcome, Failure> {
    let kernel_rc = kernel.step(ctx, io, op, in_len);
    let effect_op = CapEffectOp::from_u64(read_u64_le(ctx, 0)?)?;
    if matches!(effect_op, CapEffectOp::DenyForbidden) {
        return Ok(CapStepOutcome::Denied {
            kernel_rc,
            effect_op,
        });
    }
    if kernel_rc != 0 {
        return Err(malformed("non-zero rc with non-deny effect"));
    }
    if matches!(effect_op, CapEffectOp::ExitOk) {
        return Ok(CapStepOutcome::ExitOk);
    }
    let (slot, arg) = decode_slot_and_arg(ctx)?;
    let handle = grants.authorize(slot, effect_op)?;
    dispatch_authorized(host, handle, effect_op, slot, arg)
}

fn verify_confined_key(key: &[u8]) -> Result<(), Failure> {
    let w = cap_core::verify_cap_key_confinement(
        key.len() as u64,
        key.first() == Some(&b'/'),
        key.windows(2).any(|w| w == b".."),
        key.contains(&0),
        key.contains(&b'\\'),
        key.iter().any(|b| *b >= 0x80),
    )
    .map_err(|e| malformed(&format!("unconfined cap key: {e:?}")))?;
    if !w.confined_relative_ascii() {
        return Err(malformed("key not confined"));
    }
    Ok(())
}

fn dispatch_authorized<H: CapabilityHost>(
    host: &mut H,
    handle: &GrantedCapHandle,
    effect_op: CapEffectOp,
    slot: u16,
    arg: &[u8],
) -> Result<CapStepOutcome, Failure> {
    if matches!(
        effect_op,
        CapEffectOp::CapRead | CapEffectOp::CapStat | CapEffectOp::CapSealStage1
    ) {
        verify_confined_key(arg)?;
    }
    match effect_op {
        CapEffectOp::CapRead => Ok(CapStepOutcome::Read {
            slot,
            data: host.cap_read(handle, arg)?,
        }),
        CapEffectOp::CapWriteOut => Ok(CapStepOutcome::WroteOut {
            slot,
            bytes_written: host.cap_write_out(handle, arg)?,
        }),
        CapEffectOp::CapStat => Ok(CapStepOutcome::Stat {
            slot,
            byte_len: host.cap_stat(handle, arg)?,
        }),
        CapEffectOp::CapSealStage1 => Ok(CapStepOutcome::SealedStage1 {
            slot,
            digest: host.cap_seal_stage1(handle, arg)?,
        }),
        CapEffectOp::ExitOk | CapEffectOp::DenyForbidden => Err(malformed("non-host effect")),
    }
}
