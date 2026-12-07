#![forbid(unsafe_code)]
//! Standalone zero-embedded-source fast-fail (`< 100 ms`) synthesizer diagnostic tool
//! (`noble-synth-check`) for Step 3 NVMe 1.4 Queue (`v2`) candidates.
//!
//! **Strict Blindness Invariant (Astra Amendment #6):**
//! - This binary MUST NEVER import `pure_noble_os`, `noble_pcc`, or embed any candidate
//!   `.nssa` kernel source (zero `include_str!` of any `.nssa` file).
//! - Validates any candidate `.nssa` file in `< 100 ms` with ZERO Lean invocations:
//!   1. `parse_store_world_ssa` (definite assignment, nesting, arity `4`, `@pre writable_const 0 4096`
//!      and `@pre writable_const 1 128`, zero callees),
//!   2. Permit-bearing `os_roles::check_os_node` + `SwImportId::derive` (`consumes_permit` at arg `3`,
//!      `bound_request_arg_indices: vec![1]`, `OwnedEffectSet`),
//!   3. `compile_store_world_ssa_to_linked_elf` (`code_len <= 4,096 B`, `last_byte == 0xC3`,
//!      `child_stack_bytes <= 1,376 B`, `root_peak_stack_bytes = 160 + max(952, child_stack) <= 1,536 B`),
//!   4. 10,000 differential cases (16 exhaustive wraparound vectors + 9,984 deterministic wrapping-u64
//!      random cases covering every leaf outcome and all 6 invalid-command modes, PLUS executed
//!      write-footprint verification catching even transient store-then-restore writes) against an
//!      independent Rust reference oracle implementing `r5-composed-auth-nvme.v1.json`,
//!   5. Deterministic delta-shrinking on any mismatch to emit a minimal JSON counterexample.

use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{Blake3Hex, CalleeRegistry, LoadWidth};
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, parse_store_world_ssa, MemRegionClass, StoreWidth,
    StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::os_roles::{
    check_os_node, CheckedNodeRoleKind, ExactImportCatalog, MailboxWordInvariant, NodeRole,
    OwnedEffectSet, ParamContractKind, ParamRole, PermitConsumptionSpec, PermitKind,
    PermitProductionSpec, PortableSwContract, ProfileNodeRule, ProtectedRegionSpec,
    SuccessPredicate, SwImportId,
};
use serde::Serialize;

const PORTABLE_SPEC_DOMAIN: &str = "noble-sw-store-portable-spec/v1";
const NVME_STATE_BYTES: usize = 4_096;
const IO_MAILBOX_BYTES: usize = 128;
const MAX_CANDIDATE_CODE_BYTES: usize = 4_096;
const MAX_CANDIDATE_STACK_BYTES: usize = 1_376;
const ROOT_FIXED_CALLER_STACK_BYTES: usize = 160;
const ROOT_OTHER_CHILDREN_MAX_STACK_BYTES: usize = 952;
const ROOT_MAX_PEAK_STACK_BYTES: usize = 1_536;
const DEFAULT_DIFF_CASES: usize = 10_000;
const MAX_EVAL_LOOP_ITERS: u64 = 65_536;

const NVME_BASE_ADDR: u64 = 0x1000_0000;
const IO_BASE_ADDR: u64 = 0x2000_0000;

const RC_OK: i64 = 0;
const RC_STALE_CQE: i64 = 1;
const RC_BAD_CMD: i64 = -95;
const RC_ERROR_CQE: i64 = -96;
const RC_SQ_FULL: i64 = -97;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BufKind {
    Nvme,
    Io,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WriteEvent {
    buf: BufKind,
    offset: usize,
    len: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LeafOutcome {
    QsizeNot16,
    BadOp,
    SubmitBadCmd,
    SubmitFull,
    SubmitAccept,
    PollStaleCqe,
    PollErrorCqe,
    PollOkSfZero,
}

impl LeafOutcome {
    const fn as_str(self) -> &'static str {
        match self {
            Self::QsizeNot16 => "qsize_not_16",
            Self::BadOp => "bad_op",
            Self::SubmitBadCmd => "submit_bad_cmd",
            Self::SubmitFull => "submit_full",
            Self::SubmitAccept => "submit_accept",
            Self::PollStaleCqe => "poll_stale_cqe",
            Self::PollErrorCqe => "poll_error_cqe",
            Self::PollOkSfZero => "poll_ok_sf_zero",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct NvmeQueueTestCase {
    name: String,
    qsize: u64,
    op: u64,
    permit: u64,
    sq_tail: u64,
    cq_head: u64,
    cq_phase: u64,
    max_lba: u64,
    submitted: u64,
    completed: u64,
    opcode: u64,
    nsid: u64,
    slba: u64,
    nlb: u64,
    prp1: u64,
    cqe_cid: u16,
    cqe_status: u16,
    canary_fill: u8,
}

#[derive(Clone, Debug, Serialize)]
struct MinimalInputReport {
    qsize: String,
    op: String,
    permit: String,
    sq_tail: String,
    cq_head: String,
    cq_phase: String,
    max_lba: String,
    submitted: String,
    completed: String,
    opcode: String,
    nsid: String,
    slba: String,
    nlb: String,
    prp1: String,
    cqe_cid: u16,
    cqe_status: u16,
    canary_fill: u8,
}

impl From<&NvmeQueueTestCase> for MinimalInputReport {
    fn from(c: &NvmeQueueTestCase) -> Self {
        Self {
            qsize: c.qsize.to_string(),
            op: c.op.to_string(),
            permit: c.permit.to_string(),
            sq_tail: c.sq_tail.to_string(),
            cq_head: c.cq_head.to_string(),
            cq_phase: c.cq_phase.to_string(),
            max_lba: c.max_lba.to_string(),
            submitted: c.submitted.to_string(),
            completed: c.completed.to_string(),
            opcode: c.opcode.to_string(),
            nsid: c.nsid.to_string(),
            slba: c.slba.to_string(),
            nlb: c.nlb.to_string(),
            prp1: c.prp1.to_string(),
            cqe_cid: c.cqe_cid,
            cqe_status: c.cqe_status,
            canary_fill: c.canary_fill,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct ByteDiffEntry {
    offset: usize,
    before: u8,
    after: u8,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct MemDiffSummary {
    outcome: String,
    nvme_changed_count: usize,
    io_changed_count: usize,
    executed_nvme_writes: usize,
    executed_io_writes: usize,
    nvme_diff_sample: Vec<ByteDiffEntry>,
    io_diff_sample: Vec<ByteDiffEntry>,
    #[serde(skip_serializing_if = "Option::is_none")]
    violation_note: Option<String>,
}

#[derive(Clone, Debug, Serialize)]
struct SynthCheckPassReport {
    passed: bool,
    canonical_ssa_blake3: String,
    sw_import_id: String,
    compiled_bytes_len: usize,
    child_stack_bytes: usize,
    root_peak_stack_bytes: usize,
    cases_checked: usize,
    elapsed_ms: u64,
}

#[derive(Clone, Debug, Serialize)]
struct SynthCheckStageFailReport {
    passed: bool,
    stage: String,
    error_code: String,
    error: String,
    elapsed_ms: u64,
}

#[derive(Clone, Debug, Serialize)]
struct SynthCheckDiffFailReport {
    passed: bool,
    stage: String,
    violated_case: String,
    minimal_input: MinimalInputReport,
    expected_rc: i64,
    actual_rc: i64,
    expected_diff: MemDiffSummary,
    actual_diff: MemDiffSummary,
    elapsed_ms: u64,
}

#[derive(Clone, Debug)]
enum SynthCheckOutcome {
    Pass(SynthCheckPassReport),
    StageFail(SynthCheckStageFailReport),
    DiffFail(Box<SynthCheckDiffFailReport>),
}

impl SynthCheckOutcome {
    fn passed(&self) -> bool {
        matches!(self, Self::Pass(_))
    }

    fn to_json_string(&self) -> String {
        match self {
            Self::Pass(r) => serde_json::to_string_pretty(r).unwrap_or_default(),
            Self::StageFail(r) => serde_json::to_string_pretty(r).unwrap_or_default(),
            Self::DiffFail(r) => serde_json::to_string_pretty(r).unwrap_or_default(),
        }
    }
}

struct EvalScratch {
    slots: Vec<u64>,
    nvme_init: [u8; NVME_STATE_BYTES],
    io_init: [u8; IO_MAILBOX_BYTES],
    nvme_actual: [u8; NVME_STATE_BYTES],
    io_actual: [u8; IO_MAILBOX_BYTES],
    nvme_expected: [u8; NVME_STATE_BYTES],
    io_expected: [u8; IO_MAILBOX_BYTES],
    writes: Vec<WriteEvent>,
}

impl EvalScratch {
    fn new(num_slots: usize) -> Self {
        Self {
            slots: vec![0u64; num_slots],
            nvme_init: [0u8; NVME_STATE_BYTES],
            io_init: [0u8; IO_MAILBOX_BYTES],
            nvme_actual: [0u8; NVME_STATE_BYTES],
            io_actual: [0u8; IO_MAILBOX_BYTES],
            nvme_expected: [0u8; NVME_STATE_BYTES],
            io_expected: [0u8; IO_MAILBOX_BYTES],
            writes: Vec::with_capacity(64),
        }
    }
}

#[inline]
fn write_u64_le(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

#[inline]
fn write_u32_le(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

#[inline]
fn write_u16_le(buf: &mut [u8], off: usize, val: u16) {
    buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
}

#[inline]
fn read_u16_le(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([buf[off], buf[off + 1]])
}

#[inline]
fn load_width_bytes(width: LoadWidth) -> usize {
    match width {
        LoadWidth::U8 => 1,
        LoadWidth::U16 => 2,
        LoadWidth::U32 => 4,
        LoadWidth::U64 => 8,
    }
}

#[inline]
fn resolve_buf_slice<'a>(
    addr: u64,
    len: usize,
    nvme: &'a [u8; NVME_STATE_BYTES],
    io: &'a [u8; IO_MAILBOX_BYTES],
) -> Result<&'a [u8], String> {
    let end = addr
        .checked_add(len as u64)
        .ok_or_else(|| format!("address overflow at 0x{addr:x} + {len}"))?;
    if addr >= NVME_BASE_ADDR && end <= NVME_BASE_ADDR + NVME_STATE_BYTES as u64 {
        let off = (addr - NVME_BASE_ADDR) as usize;
        Ok(&nvme[off..off + len])
    } else if addr >= IO_BASE_ADDR && end <= IO_BASE_ADDR + IO_MAILBOX_BYTES as u64 {
        let off = (addr - IO_BASE_ADDR) as usize;
        Ok(&io[off..off + len])
    } else {
        Err(format!(
            "out-of-bounds memory load [0x{addr:x}..0x{end:x}) outside nvme(4096) and io(128)"
        ))
    }
}

#[inline]
fn resolve_buf_slice_mut<'a>(
    addr: u64,
    len: usize,
    nvme: &'a mut [u8; NVME_STATE_BYTES],
    io: &'a mut [u8; IO_MAILBOX_BYTES],
) -> Result<(BufKind, usize, &'a mut [u8]), String> {
    let end = addr
        .checked_add(len as u64)
        .ok_or_else(|| format!("address overflow at 0x{addr:x} + {len}"))?;
    if addr >= NVME_BASE_ADDR && end <= NVME_BASE_ADDR + NVME_STATE_BYTES as u64 {
        let off = (addr - NVME_BASE_ADDR) as usize;
        Ok((BufKind::Nvme, off, &mut nvme[off..off + len]))
    } else if addr >= IO_BASE_ADDR && end <= IO_BASE_ADDR + IO_MAILBOX_BYTES as u64 {
        let off = (addr - IO_BASE_ADDR) as usize;
        Ok((BufKind::Io, off, &mut io[off..off + len]))
    } else {
        Err(format!(
            "out-of-bounds memory store [0x{addr:x}..0x{end:x}) outside nvme(4096) and io(128)"
        ))
    }
}

fn eval_sw_stmt_tracked(
    stmt: &StoreWorldStmt,
    slots: &mut [u64],
    nvme: &mut [u8; NVME_STATE_BYTES],
    io: &mut [u8; IO_MAILBOX_BYTES],
    writes: &mut Vec<WriteEvent>,
) -> Result<(), String> {
    match stmt {
        StoreWorldStmt::Nop => Ok(()),
        StoreWorldStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Ok(())
        }
        StoreWorldStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Ok(())
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = op.eval(slots[*lhs], slots[*rhs]);
            Ok(())
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err("forbidden non-RAM load in NVMe queue leaf".to_string());
            }
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let bytes = resolve_buf_slice(addr, load_width_bytes(*width), nvme, io)?;
            slots[*dst] = match width {
                LoadWidth::U8 => u64::from(bytes[0]),
                LoadWidth::U16 => u64::from(u16::from_le_bytes([bytes[0], bytes[1]])),
                LoadWidth::U32 => {
                    u64::from(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
                }
                LoadWidth::U64 => u64::from_le_bytes([
                    bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
                ]),
            };
            Ok(())
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err("forbidden non-RAM load_be in NVMe queue leaf".to_string());
            }
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let bytes = resolve_buf_slice(addr, load_width_bytes(*width), nvme, io)?;
            slots[*dst] = match width {
                LoadWidth::U8 => u64::from(bytes[0]),
                LoadWidth::U16 => u64::from(u16::from_be_bytes([bytes[0], bytes[1]])),
                LoadWidth::U32 => {
                    u64::from(u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
                }
                LoadWidth::U64 => u64::from_be_bytes([
                    bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
                ]),
            };
            Ok(())
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err("forbidden non-RAM store in NVMe queue leaf".to_string());
            }
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let len = width.byte_len();
            let v = slots[*val];
            let (buf_kind, off, dst_slice) = resolve_buf_slice_mut(addr, len, nvme, io)?;
            writes.push(WriteEvent {
                buf: buf_kind,
                offset: off,
                len,
            });
            match width {
                StoreWidth::U8 => dst_slice[0] = v as u8,
                StoreWidth::U16 => dst_slice.copy_from_slice(&(v as u16).to_le_bytes()),
                StoreWidth::U32 => dst_slice.copy_from_slice(&(v as u32).to_le_bytes()),
                StoreWidth::U64 => dst_slice.copy_from_slice(&v.to_le_bytes()),
            }
            Ok(())
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err("forbidden non-RAM store_be in NVMe queue leaf".to_string());
            }
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let len = width.byte_len();
            let v = slots[*val];
            let (buf_kind, off, dst_slice) = resolve_buf_slice_mut(addr, len, nvme, io)?;
            writes.push(WriteEvent {
                buf: buf_kind,
                offset: off,
                len,
            });
            match width {
                StoreWidth::U8 => dst_slice[0] = v as u8,
                StoreWidth::U16 => dst_slice.copy_from_slice(&(v as u16).to_be_bytes()),
                StoreWidth::U32 => dst_slice.copy_from_slice(&(v as u32).to_be_bytes()),
                StoreWidth::U64 => dst_slice.copy_from_slice(&v.to_be_bytes()),
            }
            Ok(())
        }
        StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => {
            Err("forbidden call/call_sw inside Primitive NVMe queue leaf".to_string())
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_sw_stmt_tracked(then_body, slots, nvme, io, writes)
            } else {
                eval_sw_stmt_tracked(else_body, slots, nvme, io, writes)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = slots[*count_slot];
            if cnt > MAX_EVAL_LOOP_ITERS {
                return Err(format!(
                    "forLoop trip count {cnt} exceeds fast-fail cap {MAX_EVAL_LOOP_ITERS}"
                ));
            }
            slots[*iter_slot] = 0;
            for i in 0..cnt {
                eval_sw_stmt_tracked(body, slots, nvme, io, writes)?;
                slots[*iter_slot] = i.wrapping_add(1);
            }
            Ok(())
        }
        StoreWorldStmt::Pair(a, b) => {
            eval_sw_stmt_tracked(a, slots, nvme, io, writes)?;
            eval_sw_stmt_tracked(b, slots, nvme, io, writes)
        }
    }
}

/// Populate `nvme` (4,096 B) and `io` (128 B) deterministically from a test case.
fn populate_case_buffers(
    case: &NvmeQueueTestCase,
    nvme: &mut [u8; NVME_STATE_BYTES],
    io: &mut [u8; IO_MAILBOX_BYTES],
) {
    nvme.fill(case.canary_fill);
    io.fill(case.canary_fill);

    // Header [0..64)
    write_u64_le(nvme, 0, case.qsize);
    write_u64_le(nvme, 8, case.sq_tail);
    write_u64_le(nvme, 16, case.cq_head);
    write_u64_le(nvme, 24, case.cq_phase);
    write_u64_le(nvme, 32, case.max_lba);
    write_u64_le(nvme, 40, case.submitted);
    write_u64_le(nvme, 48, case.completed);
    write_u64_le(nvme, 56, 0);

    // Target CQE slot at 1088 + 16 * (cq_head & 15)
    let cq_slot = (case.cq_head & 15) as usize;
    let cq_off = 1088 + cq_slot * 16;
    write_u16_le(nvme, cq_off + 12, case.cqe_cid);
    write_u16_le(nvme, cq_off + 14, case.cqe_status);

    // Unified mailbox SUBMIT inputs at io[32..72)
    write_u64_le(io, 32, case.opcode);
    write_u64_le(io, 40, case.nsid);
    write_u64_le(io, 48, case.slba);
    write_u64_le(io, 56, case.nlb);
    write_u64_le(io, 64, case.prp1);
}

/// Independent Rust reference oracle implementing the frozen `r5-composed-auth-nvme.v1.json`
/// behavioral contract for the NVMe 1.4 Queue v2 leaf (`(nvme, io, op, permit) -> rc`).
fn eval_nvme_v2_reference_oracle(
    nvme: &mut [u8; NVME_STATE_BYTES],
    io: &mut [u8; IO_MAILBOX_BYTES],
    op: u64,
) -> (LeafOutcome, i64) {
    let qsize = u64::from_le_bytes([
        nvme[0], nvme[1], nvme[2], nvme[3], nvme[4], nvme[5], nvme[6], nvme[7],
    ]);
    if qsize != 16 {
        return (LeafOutcome::QsizeNot16, RC_BAD_CMD);
    }

    if op == 1 {
        let opcode = u64::from_le_bytes([
            io[32], io[33], io[34], io[35], io[36], io[37], io[38], io[39],
        ]);
        let nsid = u64::from_le_bytes([
            io[40], io[41], io[42], io[43], io[44], io[45], io[46], io[47],
        ]);
        let slba = u64::from_le_bytes([
            io[48], io[49], io[50], io[51], io[52], io[53], io[54], io[55],
        ]);
        let nlb = u64::from_le_bytes([
            io[56], io[57], io[58], io[59], io[60], io[61], io[62], io[63],
        ]);
        let prp1 = u64::from_le_bytes([
            io[64], io[65], io[66], io[67], io[68], io[69], io[70], io[71],
        ]);
        let max_lba = u64::from_le_bytes([
            nvme[32], nvme[33], nvme[34], nvme[35], nvme[36], nvme[37], nvme[38], nvme[39],
        ]);

        let valid_cmd = opcode <= 2
            && nsid == 1
            && (prp1 & 4095) == 0
            && (1..=8).contains(&nlb)
            && slba <= max_lba
            && nlb <= max_lba - slba;
        if !valid_cmd {
            return (LeafOutcome::SubmitBadCmd, RC_BAD_CMD);
        }

        let submitted = u64::from_le_bytes([
            nvme[40], nvme[41], nvme[42], nvme[43], nvme[44], nvme[45], nvme[46], nvme[47],
        ]);
        let completed = u64::from_le_bytes([
            nvme[48], nvme[49], nvme[50], nvme[51], nvme[52], nvme[53], nvme[54], nvme[55],
        ]);
        let inflight = submitted.wrapping_sub(completed);
        if inflight >= 16 {
            return (LeafOutcome::SubmitFull, RC_SQ_FULL);
        }

        let sq_tail = u64::from_le_bytes([
            nvme[8], nvme[9], nvme[10], nvme[11], nvme[12], nvme[13], nvme[14], nvme[15],
        ]);
        let slot = (sq_tail & 15) as usize;
        let sq_base = 64 + slot * 64;
        let cid = submitted & 0xFFFF;
        let cdw0 = ((cid << 16) | opcode) as u32;

        write_u32_le(nvme, sq_base, cdw0);
        write_u32_le(nvme, sq_base + 4, nsid as u32);
        write_u64_le(nvme, sq_base + 8, 0);
        write_u64_le(nvme, sq_base + 16, 0);
        write_u64_le(nvme, sq_base + 24, prp1);
        write_u64_le(nvme, sq_base + 32, 0);
        write_u64_le(nvme, sq_base + 40, slba);
        write_u32_le(nvme, sq_base + 48, (nlb - 1) as u32);
        write_u32_le(nvme, sq_base + 52, 0);
        write_u64_le(nvme, sq_base + 56, 0);

        let new_tail = sq_tail.wrapping_add(1) & 15;
        write_u64_le(nvme, 8, new_tail);
        write_u64_le(nvme, 40, submitted.wrapping_add(1));

        write_u64_le(io, 104, cid);
        write_u64_le(io, 112, new_tail);
        return (LeafOutcome::SubmitAccept, RC_OK);
    }

    if op == 2 {
        let cq_head = u64::from_le_bytes([
            nvme[16], nvme[17], nvme[18], nvme[19], nvme[20], nvme[21], nvme[22], nvme[23],
        ]);
        let cq_phase = u64::from_le_bytes([
            nvme[24], nvme[25], nvme[26], nvme[27], nvme[28], nvme[29], nvme[30], nvme[31],
        ]);
        let cslot = (cq_head & 15) as usize;
        let cq_base = 1088 + cslot * 16;
        let c_cid = u64::from(read_u16_le(nvme, cq_base + 12));
        let c_stat = u64::from(read_u16_le(nvme, cq_base + 14));
        if (c_stat & 1) != cq_phase {
            return (LeafOutcome::PollStaleCqe, RC_STALE_CQE);
        }

        let new_head = cq_head.wrapping_add(1) & 15;
        let new_phase = cq_phase ^ u64::from(new_head == 0);
        let completed = u64::from_le_bytes([
            nvme[48], nvme[49], nvme[50], nvme[51], nvme[52], nvme[53], nvme[54], nvme[55],
        ]);
        write_u64_le(nvme, 16, new_head);
        write_u64_le(nvme, 24, new_phase);
        write_u64_le(nvme, 48, completed.wrapping_add(1));

        write_u64_le(io, 96, c_cid);
        write_u64_le(io, 104, new_head);
        write_u64_le(io, 112, new_phase);

        if (c_stat & 0xFFFE) == 0 {
            return (LeafOutcome::PollOkSfZero, RC_OK);
        }
        return (LeafOutcome::PollErrorCqe, RC_ERROR_CQE);
    }

    (LeafOutcome::BadOp, RC_BAD_CMD)
}

/// Check that every executed write event stays strictly within the permitted footprint for the
/// leaf outcome (catching even transient store-then-restore writes on rejected/full/stale paths!).
fn check_write_footprint(
    outcome: LeafOutcome,
    case: &NvmeQueueTestCase,
    writes: &[WriteEvent],
) -> Option<String> {
    match outcome {
        LeafOutcome::QsizeNot16
        | LeafOutcome::BadOp
        | LeafOutcome::SubmitBadCmd
        | LeafOutcome::SubmitFull
        | LeafOutcome::PollStaleCqe => {
            if let Some(first) = writes.first() {
                return Some(format!(
                    "forbidden executed write on `{}` path: {:?}[{}..{}) (total {} writes)",
                    outcome.as_str(),
                    first.buf,
                    first.offset,
                    first.offset + first.len,
                    writes.len()
                ));
            }
            None
        }
        LeafOutcome::SubmitAccept => {
            let slot = (case.sq_tail & 15) as usize;
            let sq_start = 64 + slot * 64;
            let sq_end = sq_start + 64;
            for w in writes {
                let w_end = w.offset + w.len;
                let ok = match w.buf {
                    BufKind::Nvme => {
                        (w.offset >= sq_start && w_end <= sq_end)
                            || (w.offset >= 8 && w_end <= 16)
                            || (w.offset >= 40 && w_end <= 48)
                    }
                    BufKind::Io => w.offset >= 104 && w_end <= 120,
                };
                if !ok {
                    return Some(format!(
                        "write outside submit_accept footprint: {:?}[{}..{})",
                        w.buf, w.offset, w_end
                    ));
                }
            }
            None
        }
        LeafOutcome::PollOkSfZero | LeafOutcome::PollErrorCqe => {
            for w in writes {
                let w_end = w.offset + w.len;
                let ok = match w.buf {
                    BufKind::Nvme => {
                        (w.offset >= 16 && w_end <= 32) || (w.offset >= 48 && w_end <= 56)
                    }
                    BufKind::Io => w.offset >= 96 && w_end <= 120,
                };
                if !ok {
                    return Some(format!(
                        "write outside `{}` footprint: {:?}[{}..{})",
                        outcome.as_str(),
                        w.buf,
                        w.offset,
                        w_end
                    ));
                }
            }
            None
        }
    }
}

fn diff_slice(before: &[u8], after: &[u8], max_entries: usize) -> (usize, Vec<ByteDiffEntry>) {
    let mut total = 0usize;
    let mut sample = Vec::new();
    for (offset, (&b, &a)) in before.iter().zip(after.iter()).enumerate() {
        if b != a {
            total += 1;
            if sample.len() < max_entries {
                sample.push(ByteDiffEntry {
                    offset,
                    before: b,
                    after: a,
                });
            }
        }
    }
    (total, sample)
}

struct CaseMismatch {
    outcome: LeafOutcome,
    expected_rc: i64,
    actual_rc: i64,
    expected_diff: MemDiffSummary,
    actual_diff: MemDiffSummary,
}

fn check_single_case(
    prog: &StoreWorldSsaProgram,
    case: &NvmeQueueTestCase,
    scratch: &mut EvalScratch,
) -> Option<CaseMismatch> {
    populate_case_buffers(case, &mut scratch.nvme_init, &mut scratch.io_init);
    scratch.nvme_actual.copy_from_slice(&scratch.nvme_init);
    scratch.io_actual.copy_from_slice(&scratch.io_init);
    scratch.nvme_expected.copy_from_slice(&scratch.nvme_init);
    scratch.io_expected.copy_from_slice(&scratch.io_init);

    let (outcome, expected_rc) =
        eval_nvme_v2_reference_oracle(&mut scratch.nvme_expected, &mut scratch.io_expected, case.op);

    scratch.slots.fill(0);
    scratch.slots[0] = NVME_BASE_ADDR;
    scratch.slots[1] = IO_BASE_ADDR;
    scratch.slots[2] = case.op;
    scratch.slots[3] = case.permit;
    scratch.writes.clear();

    let eval_res = eval_sw_stmt_tracked(
        prog.body(),
        &mut scratch.slots,
        &mut scratch.nvme_actual,
        &mut scratch.io_actual,
        &mut scratch.writes,
    );

    let (actual_rc, runtime_err) = match eval_res {
        Ok(()) => (scratch.slots[prog.ret_slot()] as i64, None),
        Err(msg) => (i64::MIN, Some(msg)),
    };

    let footprint_violation = if runtime_err.is_some() {
        runtime_err
    } else {
        check_write_footprint(outcome, case, &scratch.writes)
    };

    let rc_ok = actual_rc == expected_rc;
    let nvme_ok = scratch.nvme_actual == scratch.nvme_expected;
    let io_ok = scratch.io_actual == scratch.io_expected;

    if rc_ok && nvme_ok && io_ok && footprint_violation.is_none() {
        return None;
    }

    let (exp_nvme_cnt, exp_nvme_sample) = diff_slice(&scratch.nvme_init, &scratch.nvme_expected, 16);
    let (exp_io_cnt, exp_io_sample) = diff_slice(&scratch.io_init, &scratch.io_expected, 16);
    let (act_nvme_cnt, act_nvme_sample) = diff_slice(&scratch.nvme_init, &scratch.nvme_actual, 16);
    let (act_io_cnt, act_io_sample) = diff_slice(&scratch.io_init, &scratch.io_actual, 16);
    let exec_nvme_writes = scratch
        .writes
        .iter()
        .filter(|w| w.buf == BufKind::Nvme)
        .count();
    let exec_io_writes = scratch
        .writes
        .iter()
        .filter(|w| w.buf == BufKind::Io)
        .count();

    Some(CaseMismatch {
        outcome,
        expected_rc,
        actual_rc,
        expected_diff: MemDiffSummary {
            outcome: outcome.as_str().to_string(),
            nvme_changed_count: exp_nvme_cnt,
            io_changed_count: exp_io_cnt,
            executed_nvme_writes: usize::from(exp_nvme_cnt > 0),
            executed_io_writes: usize::from(exp_io_cnt > 0),
            nvme_diff_sample: exp_nvme_sample,
            io_diff_sample: exp_io_sample,
            violation_note: None,
        },
        actual_diff: MemDiffSummary {
            outcome: outcome.as_str().to_string(),
            nvme_changed_count: act_nvme_cnt,
            io_changed_count: act_io_cnt,
            executed_nvme_writes: exec_nvme_writes,
            executed_io_writes: exec_io_writes,
            nvme_diff_sample: act_nvme_sample,
            io_diff_sample: act_io_sample,
            violation_note: footprint_violation,
        },
    })
}

fn shrink_u64_candidates(current: u64, special: &[u64]) -> Vec<u64> {
    let mut cands = Vec::with_capacity(special.len() + 4);
    for &s in special {
        if s < current || (current == u64::MAX && s != u64::MAX) {
            cands.push(s);
        }
    }
    if current > 1 {
        let half = current / 2;
        if !cands.contains(&half) {
            cands.push(half);
        }
        let minus1 = current - 1;
        if !cands.contains(&minus1) {
            cands.push(minus1);
        }
    }
    cands
}

/// Deterministic delta-shrinking to produce a minimal reproducible counterexample.
fn delta_shrink_case(
    prog: &StoreWorldSsaProgram,
    initial: &NvmeQueueTestCase,
    scratch: &mut EvalScratch,
) -> (NvmeQueueTestCase, CaseMismatch) {
    let mut best = initial.clone();

    for _round in 0..32 {
        let mut improved = false;

        // 1. Simplify canary fill to 0 first if still failing
        if best.canary_fill != 0 {
            let mut probe = best.clone();
            probe.canary_fill = 0;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
            }
        }

        // 2. Simplify permit
        if best.permit != 0 {
            let mut probe = best.clone();
            probe.permit = 0;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
            }
        }

        // 3. Simplify qsize (prefer 16 or 0)
        for cand in [16u64, 0u64] {
            if best.qsize != cand {
                let mut probe = best.clone();
                probe.qsize = cand;
                if check_single_case(prog, &probe, scratch).is_some() {
                    best = probe;
                    improved = true;
                    break;
                }
            }
        }

        // 4. Simplify sq_tail / cq_head / cq_phase
        for cand in shrink_u64_candidates(best.sq_tail, &[0, 1]) {
            let mut probe = best.clone();
            probe.sq_tail = cand;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
                break;
            }
        }
        for cand in shrink_u64_candidates(best.cq_head, &[0, 1]) {
            let mut probe = best.clone();
            probe.cq_head = cand;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
                break;
            }
        }
        if best.cq_phase != 0 {
            let mut probe = best.clone();
            probe.cq_phase = 0;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
            }
        }

        // 5. Simplify command fields
        for cand in shrink_u64_candidates(best.opcode, &[0, 1, 2, 3]) {
            let mut probe = best.clone();
            probe.opcode = cand;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
                break;
            }
        }
        for cand in [1u64, 0u64, 2u64] {
            if cand != best.nsid && (cand < best.nsid || best.nsid == 0) {
                let mut probe = best.clone();
                probe.nsid = cand;
                if check_single_case(prog, &probe, scratch).is_some() {
                    best = probe;
                    improved = true;
                    break;
                }
            }
        }
        for cand in shrink_u64_candidates(best.max_lba, &[0, 1, 8, 16, 2048]) {
            let mut probe = best.clone();
            probe.max_lba = cand;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
                break;
            }
        }
        for cand in shrink_u64_candidates(best.slba, &[0, 1]) {
            let mut probe = best.clone();
            probe.slba = cand;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
                break;
            }
        }
        for cand in shrink_u64_candidates(best.nlb, &[1, 0, 2, 8, 9]) {
            let mut probe = best.clone();
            probe.nlb = cand;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
                break;
            }
        }
        for cand in shrink_u64_candidates(best.prp1, &[0, 1, 4096]) {
            let mut probe = best.clone();
            probe.prp1 = cand;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
                break;
            }
        }

        // 6. Simplify submitted / completed (preserve wraparound if required)
        if best.submitted != 0 || best.completed != 0 {
            let delta = best.submitted.wrapping_sub(best.completed);
            if best.completed != 0 && best.submitted != delta {
                let mut probe = best.clone();
                probe.submitted = delta;
                probe.completed = 0;
                if check_single_case(prog, &probe, scratch).is_some() {
                    best = probe;
                    improved = true;
                }
            }
            for cand in shrink_u64_candidates(best.submitted, &[0, 1, 5, 16]) {
                let mut probe = best.clone();
                probe.submitted = cand;
                if check_single_case(prog, &probe, scratch).is_some() {
                    best = probe;
                    improved = true;
                    break;
                }
            }
            for cand in shrink_u64_candidates(best.completed, &[0, 1, 16]) {
                let mut probe = best.clone();
                probe.completed = cand;
                if check_single_case(prog, &probe, scratch).is_some() {
                    best = probe;
                    improved = true;
                    break;
                }
            }
        }

        // 7. Simplify CQE fields
        if best.cqe_cid != 0 {
            let mut probe = best.clone();
            probe.cqe_cid = 0;
            if check_single_case(prog, &probe, scratch).is_some() {
                best = probe;
                improved = true;
            }
        }
        for cand in [0u16, 1, 2, 3] {
            if cand < best.cqe_status {
                let mut probe = best.clone();
                probe.cqe_status = cand;
                if check_single_case(prog, &probe, scratch).is_some() {
                    best = probe;
                    improved = true;
                    break;
                }
            }
        }

        if !improved {
            break;
        }
    }

    let final_mismatch = check_single_case(prog, &best, scratch)
        .unwrap_or_else(|| unreachable!("shrunk case must still fail"));
    (best, final_mismatch)
}

fn base_valid_submit(name: &str) -> NvmeQueueTestCase {
    NvmeQueueTestCase {
        name: name.to_string(),
        qsize: 16,
        op: 1,
        permit: 0,
        sq_tail: 0,
        cq_head: 0,
        cq_phase: 1,
        max_lba: 2048,
        submitted: 0,
        completed: 0,
        opcode: 1,
        nsid: 1,
        slba: 0,
        nlb: 1,
        prp1: 131_072,
        cqe_cid: 0,
        cqe_status: 1,
        canary_fill: 0xA5,
    }
}

/// The 16 exhaustive boundary & wraparound vectors covering every leaf outcome and edge case.
fn exhaustive_16_vectors() -> Vec<NvmeQueueTestCase> {
    let mut v = Vec::with_capacity(16);

    // 1. qsize != 16 (zero)
    let mut c1 = base_valid_submit("vec_01_qsize_zero");
    c1.qsize = 0;
    v.push(c1);

    // 2. qsize != 16 (32)
    let mut c2 = base_valid_submit("vec_02_qsize_32");
    c2.qsize = 32;
    v.push(c2);

    // 3. bad_op = 0
    let mut c3 = base_valid_submit("vec_03_bad_op_0");
    c3.op = 0;
    v.push(c3);

    // 4. bad_op = 3
    let mut c4 = base_valid_submit("vec_04_bad_op_3");
    c4.op = 3;
    v.push(c4);

    // 5. submit_bad_cmd: invalid opcode
    let mut c5 = base_valid_submit("vec_05_submit_bad_opcode_9");
    c5.opcode = 9;
    v.push(c5);

    // 6. submit_bad_cmd: invalid nsid
    let mut c6 = base_valid_submit("vec_06_submit_bad_nsid_0");
    c6.nsid = 0;
    v.push(c6);

    // 7. submit_bad_cmd: unaligned prp1
    let mut c7 = base_valid_submit("vec_07_submit_bad_prp1_unaligned");
    c7.prp1 = 131_073;
    v.push(c7);

    // 8. submit_bad_cmd: nlb = 0
    let mut c8 = base_valid_submit("vec_08_submit_bad_nlb_zero");
    c8.nlb = 0;
    v.push(c8);

    // 9. submit_bad_cmd: u64 wrap on slba + nlb (slba <= max_lba but nlb > max_lba - slba)
    let mut c9 = base_valid_submit("vec_09_submit_bad_lba_u64_wrap");
    c9.max_lba = u64::MAX;
    c9.slba = u64::MAX - 1;
    c9.nlb = 4;
    v.push(c9);

    // 10. submit_full with unsigned u64 wraparound: 5 - (2^64 - 11) == 16 >= 16
    let mut c10 = base_valid_submit("vec_10_submit_full_u64_wrap");
    c10.submitted = 5;
    c10.completed = u64::MAX - 10;
    c10.sq_tail = 3;
    v.push(c10);

    // 11. submit_accept with unsigned u64 wraparound: 4 - (2^64 - 11) == 15 < 16
    let mut c11 = base_valid_submit("vec_11_submit_accept_u64_wrap_inflight_15");
    c11.submitted = 4;
    c11.completed = u64::MAX - 10;
    c11.sq_tail = 15;
    c11.opcode = 2;
    c11.nlb = 8;
    v.push(c11);

    // 12. submit_accept WRITE with tail wrap 15 -> 0 and cid = 65541 & 0xFFFF = 5
    let mut c12 = base_valid_submit("vec_12_submit_accept_tail_wrap_15_to_0");
    c12.submitted = 65_541;
    c12.completed = 65_536;
    c12.sq_tail = 15;
    c12.opcode = 1;
    v.push(c12);

    // 13. submit_accept FLUSH slot 4 (opcode = 0)
    let mut c13 = base_valid_submit("vec_13_submit_accept_flush_slot_4");
    c13.submitted = 10;
    c13.completed = 10;
    c13.sq_tail = 4;
    c13.opcode = 0;
    v.push(c13);

    // 14. poll_stale_cqe (phase mismatch -> rc = 1, zero writes)
    let mut c14 = base_valid_submit("vec_14_poll_stale_cqe");
    c14.op = 2;
    c14.cq_head = 3;
    c14.cq_phase = 1;
    c14.cqe_cid = 0x1234;
    c14.cqe_status = 0;
    v.push(c14);

    // 15. poll_error_cqe with u64::MAX completed wrap -> 0 & cq_head 15 -> 0 phase flip 1 -> 0
    let mut c15 = base_valid_submit("vec_15_poll_error_cqe_u64_wrap_phase_flip");
    c15.op = 2;
    c15.completed = u64::MAX;
    c15.cq_head = 15;
    c15.cq_phase = 1;
    c15.cqe_cid = 0xBEEF;
    c15.cqe_status = 37;
    v.push(c15);

    // 16. poll_ok_sf_zero with cq_head 15 -> 0 phase flip 1 -> 0
    let mut c16 = base_valid_submit("vec_16_poll_ok_sf_zero_phase_flip");
    c16.op = 2;
    c16.completed = 15;
    c16.cq_head = 15;
    c16.cq_phase = 1;
    c16.cqe_cid = 42;
    c16.cqe_status = 1;
    v.push(c16);

    v
}

#[inline]
fn xorshift64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

fn gen_random_case(idx: usize, rng: &mut u64) -> NvmeQueueTestCase {
    let bucket = idx % 16;
    let sq_tail = xorshift64(rng) & 15;
    let cq_head = xorshift64(rng) & 15;
    let cq_phase = xorshift64(rng) & 1;
    let canary_fill = (xorshift64(rng) & 0xFF) as u8;
    let permit = xorshift64(rng) & 1;

    // Pick wrapping-u64 or general counter bases so wraparound is heavily exercised.
    let base_counter = match xorshift64(rng) & 3 {
        0 => u64::MAX.wrapping_sub(xorshift64(rng) & 31),
        1 => xorshift64(rng) & 31,
        2 => 65_530u64.wrapping_add(xorshift64(rng) & 31),
        _ => xorshift64(rng),
    };

    let mut c = NvmeQueueTestCase {
        name: format!("rand_{idx:05}"),
        qsize: 16,
        op: 1,
        permit,
        sq_tail,
        cq_head,
        cq_phase,
        max_lba: 64 + (xorshift64(rng) & 0xFFFF),
        submitted: base_counter.wrapping_add(xorshift64(rng) & 15),
        completed: base_counter,
        opcode: xorshift64(rng) % 3,
        nsid: 1,
        slba: 0,
        nlb: 1 + (xorshift64(rng) & 7),
        prp1: (xorshift64(rng) & 0x0FFF_FFFF) << 12,
        cqe_cid: (xorshift64(rng) & 0xFFFF) as u16,
        cqe_status: cq_phase as u16,
        canary_fill,
    };
    c.slba = xorshift64(rng) % (c.max_lba - c.nlb + 1);

    match bucket {
        // qsize != 16
        0 => {
            c.qsize = match xorshift64(rng) & 3 {
                0 => 0,
                1 => 15,
                2 => 17,
                _ => u64::MAX,
            };
            c.op = 1 + (xorshift64(rng) & 1);
        }
        // bad_op
        1 => {
            c.op = match xorshift64(rng) & 3 {
                0 => 0,
                1 => 3,
                2 => 4,
                _ => u64::MAX,
            };
        }
        // submit_bad_cmd across all 6 invalid-command modes
        2 | 3 => {
            c.op = 1;
            match (idx / 16) % 6 {
                0 => {
                    // invalid opcode
                    c.opcode = match xorshift64(rng) & 3 {
                        0 => 3,
                        1 => 9,
                        2 => 255,
                        _ => u64::MAX,
                    };
                }
                1 => {
                    // invalid nsid
                    c.nsid = match xorshift64(rng) & 2 {
                        0 => 0,
                        1 => 2,
                        _ => u64::MAX,
                    };
                }
                2 => {
                    // unaligned prp1
                    c.prp1 |= 1 + (xorshift64(rng) % 4095);
                }
                3 => {
                    // invalid nlb (0 or > 8)
                    c.nlb = match xorshift64(rng) & 3 {
                        0 => 0,
                        1 => 9,
                        2 => 16,
                        _ => u64::MAX,
                    };
                }
                4 => {
                    // slba > max_lba
                    c.max_lba = xorshift64(rng) & 0xFFFF;
                    c.slba = c.max_lba.saturating_add(1 + (xorshift64(rng) & 0xFF));
                }
                _ => {
                    // slba <= max_lba, but nlb > max_lba - slba (incl. u64::MAX wrap test)
                    if (xorshift64(rng) & 1) == 0 {
                        c.max_lba = u64::MAX;
                        c.nlb = 2 + (xorshift64(rng) % 7);
                        c.slba = u64::MAX - (xorshift64(rng) % c.nlb);
                    } else {
                        c.nlb = 2 + (xorshift64(rng) % 7);
                        c.max_lba = 32 + (xorshift64(rng) & 0xFF);
                        c.slba = c.max_lba - (xorshift64(rng) % c.nlb);
                    }
                }
            }
        }
        // submit_full (incl. u64 wraparound)
        4 | 5 => {
            c.op = 1;
            let inflight = 16u64.wrapping_add(match xorshift64(rng) & 3 {
                0 => 0,
                1 => 1,
                2 => xorshift64(rng) & 0xFF,
                _ => u64::MAX - 20,
            });
            c.submitted = c.completed.wrapping_add(inflight);
        }
        // submit_accept across all 16 SQ slots + tail wrap + all 3 opcodes + nlb 1..=8
        6..=9 => {
            c.op = 1;
            let inflight = xorshift64(rng) & 15;
            c.submitted = c.completed.wrapping_add(inflight);
            c.sq_tail = (idx as u64) & 15;
            c.opcode = (idx as u64) % 3;
            c.nlb = 1 + ((idx as u64) & 7);
            if (xorshift64(rng) & 7) == 0 {
                // exact boundary: slba + nlb == max_lba
                c.max_lba = u64::MAX;
                c.slba = u64::MAX - c.nlb;
            }
        }
        // poll_stale_cqe
        10 | 11 => {
            c.op = 2;
            c.cq_head = (idx as u64) & 15;
            let sf = ((xorshift64(rng) & 0x7FFF) << 1) as u16;
            c.cqe_status = sf | ((cq_phase ^ 1) as u16);
        }
        // poll_error_cqe (incl. u64 wrap & phase flip)
        12 | 13 => {
            c.op = 2;
            c.cq_head = (idx as u64) & 15;
            let sf_nonzero = (1 + (xorshift64(rng) % 0x7FFF)) as u16;
            c.cqe_status = (sf_nonzero << 1) | (cq_phase as u16);
        }
        // poll_ok_sf_zero across all 16 CQ slots & phase flip
        _ => {
            c.op = 2;
            c.cq_head = (idx as u64) & 15;
            c.cqe_status = cq_phase as u16;
        }
    }

    c
}

/// Derive `os_cap_arena`'s `SwImportId` from an on-disk `os_cap_arena.nssa` file when available
/// (zero embedded `.nssa` source in this binary!).
fn try_derive_cap_authority_import_id(
    explicit_cap_path: Option<&Path>,
    candidate_ssa_path: &Path,
    reg: &CalleeRegistry,
) -> Result<Option<SwImportId>, (String, String)> {
    let resolved_path = if let Some(explicit) = explicit_cap_path {
        if !explicit.is_file() {
            return Err((
                "E_SYNTH_CAP_ARENA_IO".to_string(),
                format!("explicit --cap-arena-ssa `{}` not found", explicit.display()),
            ));
        }
        Some(explicit.to_path_buf())
    } else {
        let sibling = candidate_ssa_path
            .parent()
            .map(|p| p.join("os_cap_arena.nssa"))
            .filter(|p| p.is_file());
        sibling.or_else(|| {
            let repo_default = PathBuf::from("kernels/os/os_cap_arena.nssa");
            repo_default.is_file().then_some(repo_default)
        })
    };

    let Some(cap_path) = resolved_path else {
        return Ok(None);
    };
    let cap_src = std::fs::read_to_string(&cap_path).map_err(|e| {
        (
            "E_SYNTH_CAP_ARENA_IO".to_string(),
            format!("failed reading `{}`: {e}", cap_path.display()),
        )
    })?;
    let cap_prog = parse_store_world_ssa(&cap_src, reg).map_err(|e| {
        (
            "E_SYNTH_CAP_ARENA_PARSE".to_string(),
            format!("failed parsing `{}`: {e}", cap_path.display()),
        )
    })?;
    let cap_portable = compute_portable_store_world_prog_blake3(&cap_prog).map_err(|e| {
        (
            "E_SYNTH_CAP_ARENA_HASH".to_string(),
            format!("failed hashing cap authority: {e}"),
        )
    })?;
    let cap_spec_id = Blake3Hex::parse(&blake3_domain(PORTABLE_SPEC_DOMAIN, &cap_portable))
        .map_err(|e| ("E_SYNTH_CAP_ARENA_HASH".to_string(), e.to_string()))?;
    let cap_region = ProtectedRegionSpec {
        region_id: "cap_arena".to_string(),
        authority_id: "cap_arena_authority".to_string(),
        byte_len: 2048,
        writable: true,
    };
    let cap_contract = PortableSwContract {
        spec_id: cap_spec_id,
        contract_name: "os.cap_arena.check_op2_permit_producer".to_string(),
        arity: 4,
        param_kinds: vec![
            ParamContractKind::ProtectedRegion(cap_region.clone()),
            ParamContractKind::WritableBuffer { byte_len: 64 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ],
        entry_pre: cap_prog.entry_pre().clone(),
        produces_permit: PermitProductionSpec::ReturnValue {
            authority_id: "cap_arena_authority".to_string(),
            permit_kind: PermitKind::CapabilityGrant,
            success_pred: SuccessPredicate::ReturnEqZero,
            required_op_const: Some((2, 2)),
            required_mailbox_consts: vec![
                MailboxWordInvariant::exact(1, 16, 5),
                MailboxWordInvariant::in_range(1, 24, 1, 2),
            ],
            bound_request_arg_indices: vec![1],
        },
        consumes_permit: None,
    };
    let cap_effects = OwnedEffectSet {
        owned_regions: vec![cap_region],
        allows_mmio_volatile: false,
        exported_permits: vec![PermitKind::CapabilityGrant],
        consumed_permits: Vec::new(),
        required_authorities: vec!["cap_arena_authority".to_string()],
    };
    let cap_import_id = SwImportId::derive(&cap_prog, &cap_contract, &cap_effects)
        .map_err(|e| ("E_SYNTH_CAP_ARENA_IMPORT".to_string(), e.to_string()))?;
    Ok(Some(cap_import_id))
}

fn check_candidate_nvme_queue_ssa(
    ssa_src: &str,
    ssa_path: &Path,
    explicit_cap_path: Option<&Path>,
    total_cases: usize,
) -> SynthCheckOutcome {
    let start = Instant::now();
    let elapsed_ms = || start.elapsed().as_millis() as u64;

    // 1. Parse via `noble_ssa::nssa_store_world_ir::parse_store_world_ssa`
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = match parse_store_world_ssa(ssa_src, &reg) {
        Ok(p) => p,
        Err(e) => {
            return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
                passed: false,
                stage: "parse".to_string(),
                error_code: e.code,
                error: e.message,
                elapsed_ms: elapsed_ms(),
            });
        }
    };

    if prog.arity() != 4 {
        return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
            passed: false,
            stage: "parse".to_string(),
            error_code: "E_SYNTH_ARITY".to_string(),
            error: format!("candidate arity {} != required 4", prog.arity()),
            elapsed_ms: elapsed_ms(),
        });
    }
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() || !prog.sw_imports().is_empty()
    {
        return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
            passed: false,
            stage: "parse".to_string(),
            error_code: "E_SYNTH_FORBIDDEN_CALLS".to_string(),
            error: "NVMe queue Primitive leaf must contain zero call/call_sw instructions"
                .to_string(),
            elapsed_ms: elapsed_ms(),
        });
    }
    let pre = prog.entry_pre();
    let has_nvme_pre = pre.writable_const.contains(&(0, NVME_STATE_BYTES as u64));
    let has_io_pre = pre.writable_const.contains(&(1, IO_MAILBOX_BYTES as u64));
    if !has_nvme_pre || !has_io_pre || pre.writable_const.len() != 2 || !pre.readable_const.is_empty()
    {
        return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
            passed: false,
            stage: "parse".to_string(),
            error_code: "E_SYNTH_PRECONDITIONS".to_string(),
            error: format!(
                "candidate must declare exact `@pre writable_const 0 4096` and `@pre writable_const 1 128` (got writable={:?}, readable={:?})",
                pre.writable_const, pre.readable_const
            ),
            elapsed_ms: elapsed_ms(),
        });
    }

    // 2. Check permit-bearing `os_roles` compatibility + v2 `SwImportId` derivation
    let nvme_spec = ProtectedRegionSpec {
        region_id: "nvme_state".to_string(),
        authority_id: "nvme_queue_authority".to_string(),
        byte_len: NVME_STATE_BYTES as u64,
        writable: true,
    };
    let leaf_rule = ProfileNodeRule {
        node_name: prog.fn_name().to_string(),
        role: NodeRole::Primitive {
            authority_id: "nvme_queue_authority".to_string(),
            exclusive_state_region: nvme_spec.clone(),
            allows_mmio_volatile: false,
            allowed_imports: Vec::new(),
            exported_permit_kind: None,
        },
        param_roles: vec![
            ParamRole::ProtectedRegion(nvme_spec.clone()),
            ParamRole::ScratchBuffer {
                len_bytes: IO_MAILBOX_BYTES as u64,
                writable: true,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
        ],
        allow_pure_builtins: false,
    };
    let empty_catalog = ExactImportCatalog::new();
    match check_os_node(&prog, &leaf_rule, &empty_catalog) {
        Ok(checked) if checked.role_kind() == CheckedNodeRoleKind::Primitive => {}
        Ok(_) => {
            return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
                passed: false,
                stage: "os_roles".to_string(),
                error_code: "E_OS_INVALID_ROLE_RULE".to_string(),
                error: "checked candidate role is not Primitive".to_string(),
                elapsed_ms: elapsed_ms(),
            });
        }
        Err(e) => {
            return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
                passed: false,
                stage: "os_roles".to_string(),
                error_code: e.code().to_string(),
                error: e.message().to_string(),
                elapsed_ms: elapsed_ms(),
            });
        }
    }

    let cap_import_id = match try_derive_cap_authority_import_id(explicit_cap_path, ssa_path, &reg)
    {
        Ok(id) => id,
        Err((code, msg)) => {
            return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
                passed: false,
                stage: "os_roles".to_string(),
                error_code: code,
                error: msg,
                elapsed_ms: elapsed_ms(),
            });
        }
    };

    let portable_b3 = match compute_portable_store_world_prog_blake3(&prog) {
        Ok(b) => b,
        Err(e) => {
            return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
                passed: false,
                stage: "os_roles".to_string(),
                error_code: e.code,
                error: e.message,
                elapsed_ms: elapsed_ms(),
            });
        }
    };
    let spec_id = match Blake3Hex::parse(&blake3_domain(PORTABLE_SPEC_DOMAIN, &portable_b3)) {
        Ok(h) => h,
        Err(e) => {
            return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
                passed: false,
                stage: "os_roles".to_string(),
                error_code: e.code,
                error: e.message,
                elapsed_ms: elapsed_ms(),
            });
        }
    };
    let contract = PortableSwContract {
        spec_id,
        contract_name: "os.nvme.queue.permit_consumer_arg3".to_string(),
        arity: 4,
        param_kinds: vec![
            ParamContractKind::ProtectedRegion(nvme_spec.clone()),
            ParamContractKind::WritableBuffer {
                byte_len: IO_MAILBOX_BYTES as u64,
            },
            ParamContractKind::Scalar,
            ParamContractKind::AffinePermit {
                kind: PermitKind::CapabilityGrant,
            },
        ],
        entry_pre: prog.entry_pre().clone(),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: Some(PermitConsumptionSpec {
            permit_arg_idx: 3,
            required_kind: PermitKind::CapabilityGrant,
            required_authority_id: "cap_arena_authority".to_string(),
            required_authority_import_id: cap_import_id,
            bound_request_arg_indices: vec![1],
        }),
    };
    let owned_effects = OwnedEffectSet {
        owned_regions: vec![nvme_spec],
        allows_mmio_volatile: false,
        exported_permits: Vec::new(),
        consumed_permits: vec![PermitKind::CapabilityGrant],
        required_authorities: vec!["cap_arena_authority".to_string()],
    };
    let sw_import_id = match SwImportId::derive(&prog, &contract, &owned_effects) {
        Ok(id) => id,
        Err(e) => {
            return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
                passed: false,
                stage: "os_roles".to_string(),
                error_code: e.code().to_string(),
                error: e.message().to_string(),
                elapsed_ms: elapsed_ms(),
            });
        }
    };

    // 3. Compile via `compile_store_world_ssa_to_linked_elf` (ZERO `pure_noble_os` touch!)
    let compiled = match compile_store_world_ssa_to_linked_elf(ssa_src, None) {
        Ok(art) => art,
        Err(e) => {
            return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
                passed: false,
                stage: "compile".to_string(),
                error_code: e.code,
                error: e.message,
                elapsed_ms: elapsed_ms(),
            });
        }
    };

    let compiled_bytes_len = compiled.linked_text_bytes.len();
    if compiled_bytes_len == 0 || compiled_bytes_len > MAX_CANDIDATE_CODE_BYTES {
        return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
            passed: false,
            stage: "compile".to_string(),
            error_code: "E_SYNTH_CODE_SIZE".to_string(),
            error: format!(
                "compiled code length {compiled_bytes_len} B outside 1..={MAX_CANDIDATE_CODE_BYTES} B"
            ),
            elapsed_ms: elapsed_ms(),
        });
    }
    if compiled.linked_text_bytes.last() != Some(&0xC3) {
        return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
            passed: false,
            stage: "compile".to_string(),
            error_code: "E_SYNTH_MISSING_RET".to_string(),
            error: format!(
                "compiled candidate last byte is {:?}, required 0xC3 (ret)",
                compiled.linked_text_bytes.last()
            ),
            elapsed_ms: elapsed_ms(),
        });
    }
    let child_stack_bytes = compiled.static_stack_bound_bytes;
    let root_peak_stack_bytes =
        ROOT_FIXED_CALLER_STACK_BYTES + ROOT_OTHER_CHILDREN_MAX_STACK_BYTES.max(child_stack_bytes);
    if child_stack_bytes > MAX_CANDIDATE_STACK_BYTES
        || root_peak_stack_bytes > ROOT_MAX_PEAK_STACK_BYTES
    {
        return SynthCheckOutcome::StageFail(SynthCheckStageFailReport {
            passed: false,
            stage: "compile".to_string(),
            error_code: "E_SYNTH_STACK_BUDGET".to_string(),
            error: format!(
                "child_stack_bytes ({child_stack_bytes} B > {MAX_CANDIDATE_STACK_BYTES} B) or root_peak_stack_bytes ({root_peak_stack_bytes} B > {ROOT_MAX_PEAK_STACK_BYTES} B)"
            ),
            elapsed_ms: elapsed_ms(),
        });
    }

    // 4. Differential oracle (16 exhaustive wraparound vectors + remaining deterministic cases)
    let mut scratch = EvalScratch::new(prog.num_slots());
    let exhaustive = exhaustive_16_vectors();
    let exhaustive_to_run = total_cases.min(exhaustive.len());
    for case in &exhaustive[..exhaustive_to_run] {
        if check_single_case(&prog, case, &mut scratch).is_some() {
            let (minimal, mismatch) = delta_shrink_case(&prog, case, &mut scratch);
            return SynthCheckOutcome::DiffFail(Box::new(SynthCheckDiffFailReport {
                passed: false,
                stage: "differential_oracle".to_string(),
                violated_case: format!("{} ({})", case.name, mismatch.outcome.as_str()),
                minimal_input: MinimalInputReport::from(&minimal),
                expected_rc: mismatch.expected_rc,
                actual_rc: mismatch.actual_rc,
                expected_diff: mismatch.expected_diff,
                actual_diff: mismatch.actual_diff,
                elapsed_ms: elapsed_ms(),
            }));
        }
    }

    let mut rng = 0x9E37_79B9_7F4A_7C15u64 ^ 0x5733_CAFE_D00D_F00Du64;
    let random_count = total_cases.saturating_sub(exhaustive_to_run);
    for idx in 0..random_count {
        let case = gen_random_case(idx, &mut rng);
        if check_single_case(&prog, &case, &mut scratch).is_some() {
            let (minimal, mismatch) = delta_shrink_case(&prog, &case, &mut scratch);
            return SynthCheckOutcome::DiffFail(Box::new(SynthCheckDiffFailReport {
                passed: false,
                stage: "differential_oracle".to_string(),
                violated_case: format!("{} ({})", case.name, mismatch.outcome.as_str()),
                minimal_input: MinimalInputReport::from(&minimal),
                expected_rc: mismatch.expected_rc,
                actual_rc: mismatch.actual_rc,
                expected_diff: mismatch.expected_diff,
                actual_diff: mismatch.actual_diff,
                elapsed_ms: elapsed_ms(),
            }));
        }
    }

    SynthCheckOutcome::Pass(SynthCheckPassReport {
        passed: true,
        canonical_ssa_blake3: prog.ssa_blake3().to_string(),
        sw_import_id: sw_import_id.to_hex(),
        compiled_bytes_len,
        child_stack_bytes,
        root_peak_stack_bytes,
        cases_checked: total_cases,
        elapsed_ms: elapsed_ms(),
    })
}

fn arg_val<'a>(args: &'a [String], flag: &str) -> Result<Option<&'a str>, String> {
    let prefix = format!("{flag}=");
    let mut i = 0usize;
    while i < args.len() {
        let a = args[i].as_str();
        if a == flag {
            let next = args
                .get(i + 1)
                .map(String::as_str)
                .filter(|v| !v.trim().is_empty() && !v.starts_with("--"))
                .ok_or_else(|| format!("{flag} requires a value"))?;
            return Ok(Some(next));
        }
        if let Some(rest) = a.strip_prefix(&prefix) {
            if rest.trim().is_empty() {
                return Err(format!("{flag} requires a non-empty value"));
            }
            return Ok(Some(rest));
        }
        i += 1;
    }
    Ok(None)
}

fn run_synth_check_cli(args: &[String]) -> i32 {
    let ssa_opt = match arg_val(args, "--ssa").and_then(|v| match v {
        Some(s) => Ok(Some(s)),
        None => arg_val(args, "--nssa"),
    }) {
        Ok(v) => v,
        Err(msg) => {
            println!(
                "{}",
                serde_json::json!({
                    "passed": false,
                    "stage": "usage",
                    "error_code": "E_SYNTH_USAGE",
                    "error": msg
                })
            );
            return 2;
        }
    };
    let Some(ssa_str) = ssa_opt else {
        println!(
            "{}",
            serde_json::json!({
                "passed": false,
                "stage": "usage",
                "error_code": "E_SYNTH_USAGE",
                "error": "usage: noble-synth-check --ssa <PATH.nssa> [--json] [--cases 10000] [--cap-arena-ssa <PATH.nssa>]"
            })
        );
        return 2;
    };

    let cases: usize = match arg_val(args, "--cases") {
        Ok(Some(raw)) => match raw.parse::<usize>() {
            Ok(n) if n > 0 => n,
            _ => {
                println!(
                    "{}",
                    serde_json::json!({
                        "passed": false,
                        "stage": "usage",
                        "error_code": "E_SYNTH_USAGE",
                        "error": format!("invalid --cases value `{raw}` (expected positive integer)")
                    })
                );
                return 2;
            }
        },
        Ok(None) => DEFAULT_DIFF_CASES,
        Err(msg) => {
            println!(
                "{}",
                serde_json::json!({
                    "passed": false,
                    "stage": "usage",
                    "error_code": "E_SYNTH_USAGE",
                    "error": msg
                })
            );
            return 2;
        }
    };

    let explicit_cap_path = match arg_val(args, "--cap-arena-ssa") {
        Ok(opt) => opt.map(PathBuf::from),
        Err(msg) => {
            println!(
                "{}",
                serde_json::json!({
                    "passed": false,
                    "stage": "usage",
                    "error_code": "E_SYNTH_USAGE",
                    "error": msg
                })
            );
            return 2;
        }
    };

    // Accept `--json` explicitly while rejecting unknown flags fail-closed.
    let mut i = 0usize;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--json" {
            i += 1;
        } else if a == "--ssa" || a == "--nssa" || a == "--cases" || a == "--cap-arena-ssa" {
            i += 2;
        } else if a.starts_with("--ssa=")
            || a.starts_with("--nssa=")
            || a.starts_with("--cases=")
            || a.starts_with("--cap-arena-ssa=")
        {
            i += 1;
        } else {
            println!(
                "{}",
                serde_json::json!({
                    "passed": false,
                    "stage": "usage",
                    "error_code": "E_SYNTH_USAGE",
                    "error": format!("unknown argument `{a}`")
                })
            );
            return 2;
        }
    }

    let ssa_path = PathBuf::from(ssa_str);
    let ssa_src = match std::fs::read_to_string(&ssa_path) {
        Ok(s) => s,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "passed": false,
                    "stage": "io",
                    "error_code": "E_SYNTH_IO",
                    "error": format!("failed reading `{}`: {e}", ssa_path.display()),
                    "elapsed_ms": 0
                })
            );
            return 1;
        }
    };

    let outcome = check_candidate_nvme_queue_ssa(
        &ssa_src,
        &ssa_path,
        explicit_cap_path.as_deref(),
        cases,
    );
    println!("{}", outcome.to_json_string());
    if outcome.passed() {
        0
    } else {
        1
    }
}

pub fn main() {
    let args: Vec<String> = std::env::args().collect();
    let rest = if args.get(1).map(String::as_str) == Some("synth-check-nvme") {
        &args[2..]
    } else {
        &args[1..]
    };
    std::process::exit(run_synth_check_cli(rest));
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::nssa_store_world_ir::eval_store_world_ssa;
    use std::collections::BTreeMap;

    fn repo_kernel_path(name: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../kernels/os")
            .join(name)
    }

    #[test]
    fn shipping_nvme_queue_v2_passes_10000_cases_fast_and_matches_reference_evaluator() {
        let ssa_path = repo_kernel_path("os_nvme_queue_v2.nssa");
        let ssa_src = std::fs::read_to_string(&ssa_path).expect("read shipping NVMe queue SSA");
        let outcome =
            check_candidate_nvme_queue_ssa(&ssa_src, &ssa_path, None, DEFAULT_DIFF_CASES);

        let SynthCheckOutcome::Pass(report) = outcome else {
            panic!(
                "expected shipping NVMe queue v2 to pass, got: {}",
                outcome.to_json_string()
            );
        };
        assert!(report.passed);
        assert_eq!(report.cases_checked, 10_000);
        assert_eq!(report.compiled_bytes_len, 3_523);
        assert_eq!(
            report.sw_import_id,
            "3f367437de8a26b389a69c5f8a210a9663f8140f876eb731b4cb451683016c87"
        );
        assert!(report.child_stack_bytes <= MAX_CANDIDATE_STACK_BYTES);
        assert!(report.root_peak_stack_bytes <= ROOT_MAX_PEAK_STACK_BYTES);
        assert!(
            report.elapsed_ms < 200,
            "10,000 differential checks took {} ms (must be < 200 ms)",
            report.elapsed_ms
        );

        // Cross-check flat tracked evaluator against `noble_ssa::nssa_store_world_ir::eval_store_world_ssa`
        // across all 16 exhaustive vectors.
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let prog = parse_store_world_ssa(&ssa_src, &reg).expect("parse shipping SSA");
        let mut scratch = EvalScratch::new(prog.num_slots());
        for case in exhaustive_16_vectors() {
            populate_case_buffers(&case, &mut scratch.nvme_init, &mut scratch.io_init);
            let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
            for (i, &b) in scratch.nvme_init.iter().enumerate() {
                mem.insert(NVME_BASE_ADDR + i as u64, b);
            }
            for (i, &b) in scratch.io_init.iter().enumerate() {
                mem.insert(IO_BASE_ADDR + i as u64, b);
            }
            let ref_rc = eval_store_world_ssa(
                &prog,
                [NVME_BASE_ADDR, IO_BASE_ADDR, case.op, case.permit],
                &mut mem,
            )
            .expect("ref eval") as i64;

            scratch.nvme_actual.copy_from_slice(&scratch.nvme_init);
            scratch.io_actual.copy_from_slice(&scratch.io_init);
            scratch.slots.fill(0);
            scratch.slots[0] = NVME_BASE_ADDR;
            scratch.slots[1] = IO_BASE_ADDR;
            scratch.slots[2] = case.op;
            scratch.slots[3] = case.permit;
            scratch.writes.clear();
            eval_sw_stmt_tracked(
                prog.body(),
                &mut scratch.slots,
                &mut scratch.nvme_actual,
                &mut scratch.io_actual,
                &mut scratch.writes,
            )
            .expect("flat tracked eval");
            let flat_rc = scratch.slots[prog.ret_slot()] as i64;
            assert_eq!(flat_rc, ref_rc, "rc parity failed on {}", case.name);
            for i in 0..NVME_STATE_BYTES {
                assert_eq!(
                    scratch.nvme_actual[i],
                    mem.get(&(NVME_BASE_ADDR + i as u64)).copied().unwrap_or(0),
                    "nvme byte {i} parity failed on {}",
                    case.name
                );
            }
            for i in 0..IO_MAILBOX_BYTES {
                assert_eq!(
                    scratch.io_actual[i],
                    mem.get(&(IO_BASE_ADDR + i as u64)).copied().unwrap_or(0),
                    "io byte {i} parity failed on {}",
                    case.name
                );
            }
        }
    }

    #[test]
    fn buggy_signed_inflight_and_missing_nsid_candidates_fail_closed_with_shrunk_counterexamples() {
        let ssa_path = repo_kernel_path("os_nvme_queue_v2.nssa");
        let shipping_src = std::fs::read_to_string(&ssa_path).expect("read shipping NVMe queue SSA");

        // Bug 1: Signed `<` (`i64.slt`) instead of unsigned `<` (`i64.ult`) on inflight
        let signed_bug_src = shipping_src.replace(
            "%has_space = i64.ult %inflight, %c16",
            "%has_space = i64.slt %inflight, %c16",
        );
        assert_ne!(signed_bug_src, shipping_src);
        let outcome_signed =
            check_candidate_nvme_queue_ssa(&signed_bug_src, &ssa_path, None, DEFAULT_DIFF_CASES);
        match outcome_signed {
            SynthCheckOutcome::DiffFail(fail) => {
                assert!(!fail.passed);
                assert_eq!(fail.stage, "differential_oracle");
                assert_eq!(fail.expected_rc, RC_SQ_FULL);
                assert_eq!(fail.actual_rc, RC_OK);
                assert_eq!(fail.minimal_input.op, "1");
                assert_eq!(fail.minimal_input.qsize, "16");
                assert_eq!(fail.minimal_input.canary_fill, 0);
            }
            other => panic!(
                "signed inflight bug MUST fail differential oracle, got: {}",
                other.to_json_string()
            ),
        }

        // Bug 2: Missing `nsid == 1` check (forces `%ns_ok = copy %c1`)
        let nsid_bug_src =
            shipping_src.replace("%ns_ok = i64.eq %nsid, %c1", "%ns_ok = copy %c1");
        assert_ne!(nsid_bug_src, shipping_src);
        let outcome_nsid =
            check_candidate_nvme_queue_ssa(&nsid_bug_src, &ssa_path, None, DEFAULT_DIFF_CASES);
        match outcome_nsid {
            SynthCheckOutcome::DiffFail(fail) => {
                assert!(!fail.passed);
                assert_eq!(fail.stage, "differential_oracle");
                assert_eq!(fail.expected_rc, RC_BAD_CMD);
                assert_eq!(fail.actual_rc, RC_OK);
                assert_eq!(fail.minimal_input.nsid, "0");
                assert_eq!(fail.minimal_input.canary_fill, 0);
            }
            other => panic!(
                "missing nsid == 1 bug MUST fail differential oracle, got: {}",
                other.to_json_string()
            ),
        }

        // Bug 3: Transient store-then-restore write on `submit_full` path MUST be caught by
        // executed write-footprint tracking even though final memory equals initial memory!
        let transient_bug_src = shipping_src.replace(
            "        } else {\n          %rc = copy %e_sq_full",
            "        } else {\n          %orig_tail = buf.load.u64 %nvme, %c8\n          buf.store.u64 %nvme, %c8, %c0\n          buf.store.u64 %nvme, %c8, %orig_tail\n          %rc = copy %e_sq_full",
        );
        assert_ne!(transient_bug_src, shipping_src);
        let outcome_transient = check_candidate_nvme_queue_ssa(
            &transient_bug_src,
            &ssa_path,
            None,
            DEFAULT_DIFF_CASES,
        );
        match outcome_transient {
            SynthCheckOutcome::DiffFail(fail) => {
                assert!(!fail.passed);
                assert_eq!(fail.stage, "differential_oracle");
                assert_eq!(fail.expected_rc, RC_SQ_FULL);
                assert_eq!(fail.actual_rc, RC_SQ_FULL);
                assert!(
                    fail.actual_diff.executed_nvme_writes > 0,
                    "transient store-then-restore must record executed_nvme_writes > 0"
                );
                assert!(fail.actual_diff.violation_note.is_some());
            }
            other => panic!(
                "transient store-then-restore bug MUST be caught by write-footprint tracker, got: {}",
                other.to_json_string()
            ),
        }
    }
}
