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

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_ssa::identity::{
    canonical_json_bytes, compute_abi_id, compute_contract_id, compute_spec_id, AbiInput,
    ContractInput, DOMAIN_ABI, DOMAIN_CONTRACT, DOMAIN_SPEC,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{Blake3Hex, CalleeRegistry, LoadWidth, ScalarBinOp};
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
use serde_json::{json, Map, Value};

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
        StoreWorldStmt::BreakIf { cond_slot } => Err(format!(
            "E_SYNTH_UNSUPPORTED_BREAK_IF: break_if (cond_slot={cond_slot}) not supported in synth tracked eval"
        )),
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

// ============================================================================
// Generic 4-Layer Frozen Dual-Spec Dossier Mode (`--dossier <path.json>`)
// ============================================================================
//
// Strictly an untrusted pre-screening rejection filter (`< 5 ms` per candidate):
// NEVER fabricates independent kernel verification claims, NEVER mints `ReleaseEvidence`,
// and NEVER bypasses triple-kernel Lean 4.35 verification in `noble-pcc`.

const SYNTH_CHECK_GENERIC_SCHEMA: &str = "noble-synth-check/v2";
const SYNTH_TRUST_ROLE: &str = "untrusted-pre-screening-filter";
const DOMAIN_DOSSIER: &str = "noble-spec-dossier/v1";
const DOMAIN_ORACLE_VECTOR: &str = "noble-oracle-vector/v1";
const DEFAULT_GENERIC_MAX_CODE_BYTES: usize = 262_144;
const GENERIC_MAX_EVAL_LOOP_ITERS: u64 = 262_144;
const GENERIC_BUF_BASES: [u64; 4] = [0x1000_0000, 0x2000_0000, 0x3000_0000, 0x4000_0000];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum DiagnosticCategory {
    DossierIntegrity,
    Parse,
    DefInit,
    IntervalOob,
    StackBudget,
    CodeSize,
    BehavioralMismatch,
    WriteFootprintLeak,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParamAccessMode {
    ReadOnly,
    Writable,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct DossierParamSpec {
    index: usize,
    name: String,
    is_buffer: bool,
    min_bytes: usize,
    access: ParamAccessMode,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ByteRangeSpec {
    buf_idx: usize,
    start: usize,
    end: usize,
}

#[derive(Clone, Debug)]
struct VerifiedDossier {
    dossier_path: String,
    title: String,
    frozen: bool,
    dossier_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    spec_sem_id: String,
    entry_symbol: String,
    params: Vec<DossierParamSpec>,
    read_only_regions: Vec<ByteRangeSpec>,
    writable_regions: Vec<ByteRangeSpec>,
    max_stack_bytes: usize,
    max_code_bytes: usize,
    nvme_subarena_bytes: Option<usize>,
    oracle_vectors: Vec<Value>,
}

#[derive(Clone, Debug, Serialize)]
struct GenericSynthPassReport {
    schema: String,
    passed: bool,
    trust_role: String,
    dossier_path: String,
    dossier_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    spec_sem_id: String,
    entry_symbol: String,
    canonical_ssa_blake3: String,
    portable_prog_blake3: String,
    compiled_bytes_len: usize,
    max_code_bytes: usize,
    static_stack_bytes: usize,
    max_stack_bytes: usize,
    vectors_checked: usize,
    elapsed_ms: u64,
}

#[derive(Clone, Debug, Serialize)]
struct GenericSynthFailReport {
    schema: String,
    passed: bool,
    trust_role: String,
    stage: String,
    category: DiagnosticCategory,
    error_code: String,
    error: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    dossier_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    spec_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    contract_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    abi_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    canonical_ssa_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    portable_prog_blake3: Option<String>,
    repair_hint: Value,
    elapsed_ms: u64,
}

#[derive(Clone, Debug)]
enum GenericSynthOutcome {
    Pass(Box<GenericSynthPassReport>),
    Fail(Box<GenericSynthFailReport>),
}

impl GenericSynthOutcome {
    fn passed(&self) -> bool {
        matches!(self, Self::Pass(_))
    }

    fn to_json_string(&self) -> String {
        match self {
            Self::Pass(r) => serde_json::to_string_pretty(r).unwrap_or_default(),
            Self::Fail(r) => serde_json::to_string_pretty(r).unwrap_or_default(),
        }
    }
}

fn is_hex_64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn parse_region_spec(raw: &str, params: &[DossierParamSpec]) -> Option<ByteRangeSpec> {
    let lb = raw.find('[')?;
    let dots = raw.find("..")?;
    let rb = raw.rfind(')')?;
    if !(lb < dots && dots + 2 < rb) {
        return None;
    }
    let name = raw[..lb].trim();
    let start = raw[lb + 1..dots].trim().parse::<usize>().ok()?;
    let end = raw[dots + 2..rb].trim().parse::<usize>().ok()?;
    let buf_idx = params.iter().find(|p| p.is_buffer && p.name == name)?.index;
    Some(ByteRangeSpec {
        buf_idx,
        start,
        end,
    })
}

fn parse_u64_json(v: &Value) -> Option<u64> {
    match v {
        Value::Number(n) => n.as_u64().or_else(|| n.as_i64().map(|i| i as u64)),
        Value::String(s) => {
            let trimmed = s.trim();
            if let Some(hex) = trimmed
                .strip_prefix("0x")
                .or_else(|| trimmed.strip_prefix("0X"))
            {
                u64::from_str_radix(hex, 16).ok()
            } else if trimmed.starts_with('-') {
                trimmed.parse::<i64>().ok().map(|i| i as u64)
            } else {
                trimmed.parse::<u64>().ok()
            }
        }
        Value::Bool(b) => Some(u64::from(*b)),
        Value::Null | Value::Array(_) | Value::Object(_) => None,
    }
}

fn parse_i64_json(v: &Value) -> Option<i64> {
    match v {
        Value::Number(n) => n.as_i64().or_else(|| n.as_u64().map(|u| u as i64)),
        Value::String(s) => {
            let trimmed = s.trim();
            if let Some(hex) = trimmed
                .strip_prefix("0x")
                .or_else(|| trimmed.strip_prefix("0X"))
            {
                u64::from_str_radix(hex, 16).ok().map(|u| u as i64)
            } else {
                trimmed
                    .parse::<i64>()
                    .ok()
                    .or_else(|| trimmed.parse::<u64>().ok().map(|u| u as i64))
            }
        }
        Value::Bool(b) => Some(i64::from(*b)),
        Value::Null | Value::Array(_) | Value::Object(_) => None,
    }
}

fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, String> {
    let trimmed = hex.trim();
    if !trimmed.len().is_multiple_of(2) {
        return Err(format!("odd-length hex string ({} chars)", trimmed.len()));
    }
    let mut out = Vec::with_capacity(trimmed.len() / 2);
    let bytes = trimmed.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let pair = std::str::from_utf8(&bytes[i..i + 2]).map_err(|e| e.to_string())?;
        let val = u8::from_str_radix(pair, 16)
            .map_err(|e| format!("invalid hex byte `{pair}` at offset {i}: {e}"))?;
        out.push(val);
        i += 2;
    }
    Ok(out)
}

fn load_and_verify_dossier(dossier_path: &Path) -> Result<VerifiedDossier, (String, String, Value)> {
    let raw_text = std::fs::read_to_string(dossier_path).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_IO".to_string(),
            format!("failed reading dossier `{}`: {e}", dossier_path.display()),
            json!({ "action": "verify --dossier path exists and is readable" }),
        )
    })?;
    let outer: Value = serde_json::from_str(&raw_text).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_PARSE".to_string(),
            format!("invalid JSON in dossier `{}`: {e}", dossier_path.display()),
            json!({ "action": "provide a valid frozen Noble spec dossier JSON file" }),
        )
    })?;

    let dossier_val = outer.get("dossier").unwrap_or(&outer);
    let dossier_obj = dossier_val.as_object().ok_or_else(|| {
        (
            "E_SYNTH_DOSSIER_PARSE".to_string(),
            "dossier root must be a JSON object".to_string(),
            json!({ "action": "ensure dossier JSON has top-level object or `dossier` field" }),
        )
    })?;

    // 1. Independently recompute `dossier_blake3`
    let declared_dossier_b3 = dossier_obj
        .get("dossier_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                "missing `dossier_blake3` in dossier".to_string(),
                json!({ "missing_field": "dossier_blake3" }),
            )
        })?
        .to_ascii_lowercase();
    if !is_hex_64(&declared_dossier_b3) {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!("malformed `dossier_blake3`: `{declared_dossier_b3}`"),
            json!({ "field": "dossier_blake3" }),
        ));
    }

    let mut dossier_core = Map::with_capacity(dossier_obj.len());
    for (k, v) in dossier_obj {
        if k != "dossier_blake3" {
            dossier_core.insert(k.clone(), v.clone());
        }
    }
    let core_bytes = canonical_json_bytes(&Value::Object(dossier_core)).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!("failed canonicalizing dossier core: {e}"),
            json!({ "field": "dossier" }),
        )
    })?;
    let recomputed_dossier_b3 = blake3_domain(DOMAIN_DOSSIER, &core_bytes);
    if recomputed_dossier_b3 != declared_dossier_b3 {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!(
                "dossier_blake3 mismatch: declared {declared_dossier_b3}, recomputed {recomputed_dossier_b3}"
            ),
            json!({
                "field": "dossier_blake3",
                "declared": declared_dossier_b3,
                "recomputed": recomputed_dossier_b3,
                "action": "do not edit frozen dossiers; re-freeze via tools/noble-spec-dossier/freeze-*.mjs"
            }),
        ));
    }

    // 2. Extract and independently verify Layer 1/2/3 identities (`spec_id`, `contract_id`, `abi_id`)
    let identity = dossier_obj.get("identity").ok_or_else(|| {
        (
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            "missing `identity` object in dossier".to_string(),
            json!({ "missing_field": "identity" }),
        )
    })?;
    let declared_spec_id = identity
        .get("spec_id")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                "missing `identity.spec_id`".to_string(),
                json!({ "missing_field": "identity.spec_id" }),
            )
        })?
        .to_ascii_lowercase();
    let declared_contract_id = identity
        .get("contract_id")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                "missing `identity.contract_id`".to_string(),
                json!({ "missing_field": "identity.contract_id" }),
            )
        })?
        .to_ascii_lowercase();
    let abi_entries = identity
        .get("abi_ids")
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                "missing non-empty `identity.abi_ids`".to_string(),
                json!({ "missing_field": "identity.abi_ids" }),
            )
        })?;
    let declared_abi_id = abi_entries[0]
        .get("abi_id")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                "missing `identity.abi_ids[0].abi_id`".to_string(),
                json!({ "missing_field": "identity.abi_ids[0].abi_id" }),
            )
        })?
        .to_ascii_lowercase();

    if !is_hex_64(&declared_spec_id)
        || !is_hex_64(&declared_contract_id)
        || !is_hex_64(&declared_abi_id)
    {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            "identity hashes must be 64-char hex BLAKE3 digests".to_string(),
            json!({ "spec_id": declared_spec_id, "contract_id": declared_contract_id, "abi_id": declared_abi_id }),
        ));
    }

    let spec_canon = outer
        .get("spec_canonical_json")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                "missing required Layer 1 `spec_canonical_json` in dossier artifact".to_string(),
                json!({ "layer": 1, "missing_field": "spec_canonical_json" }),
            )
        })?;
    let spec_raw_hash = blake3_domain(DOMAIN_SPEC, spec_canon.as_bytes());
    if spec_raw_hash != declared_spec_id {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!("spec_id mismatch: declared {declared_spec_id}, recomputed {spec_raw_hash}"),
            json!({ "layer": 1, "declared": declared_spec_id, "recomputed": spec_raw_hash }),
        ));
    }
    let parsed_spec: Value = serde_json::from_str(spec_canon).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_PARSE".to_string(),
            format!("invalid spec_canonical_json: {e}"),
            json!({ "layer": 1 }),
        )
    })?;
    let spec_ast = parsed_spec.get("pure_spec_ast").ok_or_else(|| {
        (
            "E_SYNTH_DOSSIER_PARSE".to_string(),
            "spec_canonical_json missing required `pure_spec_ast` field".to_string(),
            json!({ "layer": 1, "missing_field": "pure_spec_ast" }),
        )
    })?;
    let spec_sem_id = parsed_spec
        .get("spec_sem_id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_PARSE".to_string(),
                "spec_canonical_json missing required `spec_sem_id` string".to_string(),
                json!({ "layer": 1, "missing_field": "spec_sem_id" }),
            )
        })?;
    let computed_spec = compute_spec_id(spec_ast, spec_sem_id).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!("compute_spec_id failed: {e}"),
            json!({ "layer": 1 }),
        )
    })?;
    if computed_spec.spec_id != declared_spec_id {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!(
                "canonical spec_id mismatch: declared {declared_spec_id}, computed {}",
                computed_spec.spec_id
            ),
            json!({ "layer": 1, "declared": declared_spec_id, "recomputed": computed_spec.spec_id }),
        ));
    }
    let spec_json_val: Option<Value> = Some(parsed_spec);

    let contract_canon = outer
        .get("contract_canonical_json")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                "missing required Layer 2 `contract_canonical_json` in dossier artifact".to_string(),
                json!({ "layer": 2, "missing_field": "contract_canonical_json" }),
            )
        })?;
    let contract_raw_hash = blake3_domain(DOMAIN_CONTRACT, contract_canon.as_bytes());
    if contract_raw_hash != declared_contract_id {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!(
                "contract_id mismatch: declared {declared_contract_id}, recomputed {contract_raw_hash}"
            ),
            json!({ "layer": 2, "declared": declared_contract_id, "recomputed": contract_raw_hash }),
        ));
    }
    let parsed_contract: Value = serde_json::from_str(contract_canon).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_PARSE".to_string(),
            format!("invalid contract_canonical_json: {e}"),
            json!({ "layer": 2 }),
        )
    })?;
    if parsed_contract.get("spec_id").and_then(Value::as_str) != Some(declared_spec_id.as_str()) {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            "contract_canonical_json.spec_id does not bind identity.spec_id".to_string(),
            json!({ "layer": 2 }),
        ));
    }
    let ci: ContractInput = serde_json::from_value(parsed_contract.clone()).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_PARSE".to_string(),
            format!("contract_canonical_json failed ContractInput schema decode: {e}"),
            json!({ "layer": 2 }),
        )
    })?;
    let computed_contract = compute_contract_id(&ci).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!("compute_contract_id failed: {e}"),
            json!({ "layer": 2 }),
        )
    })?;
    if computed_contract.contract_id != declared_contract_id {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!(
                "canonical contract_id mismatch: declared {declared_contract_id}, computed {}",
                computed_contract.contract_id
            ),
            json!({ "layer": 2, "declared": declared_contract_id, "recomputed": computed_contract.contract_id }),
        ));
    }
    let contract_json_val: Option<Value> = Some(parsed_contract);

    let abi_canon = outer
        .get("abi_canonical_json")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            (
                "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                "missing required Layer 3 `abi_canonical_json` in dossier artifact".to_string(),
                json!({ "layer": 3, "missing_field": "abi_canonical_json" }),
            )
        })?;
    let abi_raw_hash = blake3_domain(DOMAIN_ABI, abi_canon.as_bytes());
    let abi_listed = abi_entries
        .iter()
        .any(|e| e.get("abi_id").and_then(Value::as_str) == Some(abi_raw_hash.as_str()));
    if !abi_listed {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!("abi_id mismatch: declared {declared_abi_id}, recomputed {abi_raw_hash}"),
            json!({ "layer": 3, "declared": declared_abi_id, "recomputed": abi_raw_hash }),
        ));
    }
    let parsed_abi: Value = serde_json::from_str(abi_canon).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_PARSE".to_string(),
            format!("invalid abi_canonical_json: {e}"),
            json!({ "layer": 3 }),
        )
    })?;
    if parsed_abi.get("contract_id").and_then(Value::as_str) != Some(declared_contract_id.as_str())
    {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            "abi_canonical_json.contract_id does not bind identity.contract_id".to_string(),
            json!({ "layer": 3 }),
        ));
    }
    let ai: AbiInput = serde_json::from_value(parsed_abi.clone()).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_PARSE".to_string(),
            format!("abi_canonical_json failed AbiInput schema decode: {e}"),
            json!({ "layer": 3 }),
        )
    })?;
    let computed_abi = compute_abi_id(&ai).map_err(|e| {
        (
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!("compute_abi_id failed: {e}"),
            json!({ "layer": 3 }),
        )
    })?;
    if computed_abi.abi_id != abi_raw_hash {
        return Err((
            "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
            format!(
                "canonical abi_id mismatch: raw {abi_raw_hash}, computed {}",
                computed_abi.abi_id
            ),
            json!({ "layer": 3, "declared": abi_raw_hash, "recomputed": computed_abi.abi_id }),
        ));
    }
    let abi_json_val: Option<Value> = Some(parsed_abi);

    // 3. Verify every oracle vector's `vector_blake3` when present
    let oracle_vectors: Vec<Value> = dossier_obj
        .get("oracle_vectors")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    for (idx, vec_val) in oracle_vectors.iter().enumerate() {
        if let Some(obj) = vec_val.as_object() {
            if let Some(declared_vb3) = obj.get("vector_blake3").and_then(Value::as_str) {
                let mut v_core = Map::with_capacity(obj.len());
                for (k, v) in obj {
                    if k != "vector_blake3" {
                        v_core.insert(k.clone(), v.clone());
                    }
                }
                let vb_bytes = canonical_json_bytes(&Value::Object(v_core)).map_err(|e| {
                    (
                        "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                        format!("failed canonicalizing oracle_vectors[{idx}]: {e}"),
                        json!({ "vector_index": idx }),
                    )
                })?;
                let recomputed = blake3_domain(DOMAIN_ORACLE_VECTOR, &vb_bytes);
                if recomputed != declared_vb3.to_ascii_lowercase() {
                    return Err((
                        "E_SYNTH_DOSSIER_INTEGRITY".to_string(),
                        format!(
                            "oracle_vectors[{idx}] vector_blake3 mismatch: declared {declared_vb3}, recomputed {recomputed}"
                        ),
                        json!({ "vector_index": idx, "declared": declared_vb3, "recomputed": recomputed }),
                    ));
                }
            }
        }
    }

    // 4. Extract contract parameter schema, ownership regions, stack & code budgets
    let spec_sem_id = identity
        .get("spec_sem_id")
        .and_then(Value::as_str)
        .unwrap_or("unknown")
        .to_string();
    let title = dossier_obj
        .get("title")
        .and_then(Value::as_str)
        .unwrap_or("unnamed-dossier")
        .to_string();
    let frozen = dossier_obj
        .get("frozen")
        .and_then(Value::as_bool)
        .unwrap_or(false);

    let entry_symbol = contract_json_val
        .as_ref()
        .and_then(|c| c.pointer("/types/entry_symbol"))
        .and_then(Value::as_str)
        .or_else(|| {
            spec_json_val
                .as_ref()
                .and_then(|s| s.pointer("/pure_spec_ast/entry_symbol"))
                .and_then(Value::as_str)
        })
        .or_else(|| {
            spec_json_val
                .as_ref()
                .and_then(|s| s.pointer("/pure_spec_ast/root_entry_symbol"))
                .and_then(Value::as_str)
        })
        .unwrap_or("unknown")
        .to_string();

    let mut params = Vec::new();
    if let Some(raw_params) = contract_json_val
        .as_ref()
        .and_then(|c| c.pointer("/types/params"))
        .and_then(Value::as_array)
    {
        for (fallback_idx, p) in raw_params.iter().enumerate() {
            let index = p
                .get("index")
                .and_then(Value::as_u64)
                .and_then(|u| usize::try_from(u).ok())
                .unwrap_or(fallback_idx);
            let name = p
                .get("name")
                .and_then(Value::as_str)
                .map(ToString::to_string)
                .unwrap_or_else(|| format!("arg{index}"));
            let kind = p.get("kind").and_then(Value::as_str).unwrap_or("i64");
            let is_buffer = kind.starts_with("buf");
            let min_bytes = p
                .get("min_bytes")
                .and_then(Value::as_u64)
                .and_then(|u| usize::try_from(u).ok())
                .unwrap_or(0);
            let access_str = p.get("access").and_then(Value::as_str).unwrap_or("");
            let access = if access_str.starts_with("read_only") {
                ParamAccessMode::ReadOnly
            } else {
                ParamAccessMode::Writable
            };
            params.push(DossierParamSpec {
                index,
                name,
                is_buffer,
                min_bytes,
                access,
            });
        }
    }

    let mut read_only_regions = Vec::new();
    let mut writable_regions = Vec::new();
    if let Some(ownership) = contract_json_val.as_ref().and_then(|c| c.get("ownership")) {
        if let Some(ro_arr) = ownership.get("read_only_regions").and_then(Value::as_array) {
            for r in ro_arr {
                if let Some(spec) = r.as_str().and_then(|s| parse_region_spec(s, &params)) {
                    read_only_regions.push(spec);
                }
            }
        }
        if let Some(wr_arr) = ownership.get("writable_regions").and_then(Value::as_array) {
            for r in wr_arr {
                if let Some(spec) = r.as_str().and_then(|s| parse_region_spec(s, &params)) {
                    writable_regions.push(spec);
                }
            }
        }
        if ownership.get("io_mutated").and_then(Value::as_bool) == Some(false) {
            if let Some(io_p) = params.iter().find(|p| p.is_buffer && p.name == "io") {
                read_only_regions.push(ByteRangeSpec {
                    buf_idx: io_p.index,
                    start: 0,
                    end: io_p.min_bytes,
                });
            }
        }
    }
    for p in &params {
        if p.is_buffer && p.access == ParamAccessMode::ReadOnly {
            let full = ByteRangeSpec {
                buf_idx: p.index,
                start: 0,
                end: p.min_bytes,
            };
            if !read_only_regions.contains(&full) {
                read_only_regions.push(full);
            }
        }
    }

    let nvme_subarena_bytes = contract_json_val
        .as_ref()
        .and_then(|c| c.pointer("/ownership/protected_subarenas/nvme_state/len"))
        .and_then(Value::as_u64)
        .and_then(|u| usize::try_from(u).ok());

    let max_stack_bytes = abi_json_val
        .as_ref()
        .and_then(|a| a.get("max_stack_bytes"))
        .and_then(Value::as_u64)
        .or_else(|| {
            abi_entries[0]
                .get("max_stack_bytes")
                .and_then(Value::as_u64)
        })
        .and_then(|u| usize::try_from(u).ok())
        .unwrap_or(4_096);

    let max_code_bytes = abi_json_val
        .as_ref()
        .and_then(|a| a.get("max_text_bytes"))
        .and_then(Value::as_u64)
        .or_else(|| {
            abi_entries[0]
                .get("max_text_bytes")
                .and_then(Value::as_u64)
        })
        .or_else(|| {
            spec_json_val
                .as_ref()
                .and_then(|s| s.pointer("/pure_spec_ast/max_code_bytes"))
                .and_then(Value::as_u64)
        })
        .and_then(|u| usize::try_from(u).ok())
        .unwrap_or(DEFAULT_GENERIC_MAX_CODE_BYTES);

    Ok(VerifiedDossier {
        dossier_path: dossier_path.display().to_string(),
        title,
        frozen,
        dossier_blake3: declared_dossier_b3,
        spec_id: declared_spec_id,
        contract_id: declared_contract_id,
        abi_id: declared_abi_id,
        spec_sem_id,
        entry_symbol,
        params,
        read_only_regions,
        writable_regions,
        max_stack_bytes,
        max_code_bytes,
        nvme_subarena_bytes,
        oracle_vectors,
    })
}

// ----------------------------------------------------------------------------
// Fast Static Interval Bounds Pre-Checker (Mirrors `X86_64StoreWorldSem`)
// ----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AbsVal {
    Top,
    Const(u64),
    Range { lo: u64, hi: u64 },
    PtrPlusConst { arg_idx: usize, off: u64 },
}

impl AbsVal {
    fn hi_u64(self) -> Option<u64> {
        match self {
            Self::Const(c) => Some(c),
            Self::Range { hi, .. } => Some(hi),
            Self::Top | Self::PtrPlusConst { .. } => None,
        }
    }

    fn range_bounds(self) -> Option<(u64, u64)> {
        match self {
            Self::Const(c) => Some((c, c)),
            Self::Range { lo, hi } => Some((lo, hi)),
            Self::Top | Self::PtrPlusConst { .. } => None,
        }
    }

    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Const(a), Self::Const(b)) => {
                if a == b {
                    Self::Const(a)
                } else {
                    Self::Range {
                        lo: a.min(b),
                        hi: a.max(b),
                    }
                }
            }
            (Self::Const(a), Self::Range { lo, hi }) | (Self::Range { lo, hi }, Self::Const(a)) => {
                Self::Range {
                    lo: a.min(lo),
                    hi: a.max(hi),
                }
            }
            (Self::Range { lo: l1, hi: h1 }, Self::Range { lo: l2, hi: h2 }) => Self::Range {
                lo: l1.min(l2),
                hi: h1.max(h2),
            },
            (
                Self::PtrPlusConst { arg_idx: a1, off: o1 },
                Self::PtrPlusConst { arg_idx: a2, off: o2 },
            ) if a1 == a2 && o1 == o2 => Self::PtrPlusConst { arg_idx: a1, off: o1 },
            _ => Self::Top,
        }
    }
}

#[derive(Clone, Debug)]
enum GuardFact {
    UpperBound { slot: usize, max_val: u64 },
    LowerBound { slot: usize, min_val: u64 },
    Exact { slot: usize, val: u64 },
    UpperBySlot { slot: usize, bound_slot: usize },
    StrictUpperBySlot { slot: usize, bound_slot: usize },
}

#[derive(Clone, Debug)]
struct AbsState {
    slots: Vec<AbsVal>,
    true_guards: BTreeMap<usize, Vec<GuardFact>>,
    false_guards: BTreeMap<usize, Vec<GuardFact>>,
    active_facts: Vec<GuardFact>,
}

#[derive(Clone, Debug)]
struct IntervalOobViolation {
    op: &'static str,
    buffer_param_index: Option<usize>,
    buffer_name: String,
    base_const_offset: Option<u64>,
    access_width_bytes: usize,
    inferred_idx_lo: Option<u64>,
    inferred_idx_hi: Option<u64>,
    required_max_end_offset: Option<u64>,
    inferred_max_end_offset: Option<u64>,
    reason: String,
}

fn bit_or_upper(a: u64, b: u64) -> u64 {
    let m = a | b;
    if m == 0 {
        0
    } else {
        u64::MAX >> m.leading_zeros()
    }
}

fn collect_written_slots(stmt: &StoreWorldStmt, out: &mut BTreeSet<usize>) {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => {}
        StoreWorldStmt::SetConst { dst, .. }
        | StoreWorldStmt::Copy { dst, .. }
        | StoreWorldStmt::BinOp { dst, .. }
        | StoreWorldStmt::Load { dst, .. }
        | StoreWorldStmt::LoadBE { dst, .. }
        | StoreWorldStmt::Call { dst, .. }
        | StoreWorldStmt::CallSW { dst, .. } => {
            out.insert(*dst);
        }
        StoreWorldStmt::IfNz {
            then_body,
            else_body,
            ..
        } => {
            collect_written_slots(then_body, out);
            collect_written_slots(else_body, out);
        }
        StoreWorldStmt::ForLoop {
            iter_slot, body, ..
        } => {
            out.insert(*iter_slot);
            collect_written_slots(body, out);
        }
        StoreWorldStmt::Pair(a, b) => {
            collect_written_slots(a, out);
            collect_written_slots(b, out);
        }
    }
}

fn apply_guard_facts(state: &mut AbsState, facts: &[GuardFact]) {
    for _pass in 0..2 {
        for fact in facts {
            match *fact {
                GuardFact::Exact { slot, val } => {
                    if slot < state.slots.len() {
                        state.slots[slot] = AbsVal::Const(val);
                    }
                }
                GuardFact::UpperBound { slot, max_val } => {
                    if slot < state.slots.len() {
                        let cur = state.slots[slot];
                        state.slots[slot] = match cur {
                            AbsVal::Const(c) => AbsVal::Const(c.min(max_val)),
                            AbsVal::Range { lo, hi } => AbsVal::Range {
                                lo: lo.min(max_val),
                                hi: hi.min(max_val),
                            },
                            AbsVal::Top => AbsVal::Range { lo: 0, hi: max_val },
                            AbsVal::PtrPlusConst { .. } => cur,
                        };
                    }
                }
                GuardFact::LowerBound { slot, min_val } => {
                    if slot < state.slots.len() {
                        let cur = state.slots[slot];
                        state.slots[slot] = match cur {
                            AbsVal::Const(c) => AbsVal::Const(c),
                            AbsVal::Range { lo, hi } => AbsVal::Range {
                                lo: lo.max(min_val).min(hi),
                                hi,
                            },
                            AbsVal::Top => AbsVal::Range {
                                lo: min_val,
                                hi: u64::MAX,
                            },
                            AbsVal::PtrPlusConst { .. } => cur,
                        };
                    }
                }
                GuardFact::UpperBySlot { slot, bound_slot } => {
                    if slot < state.slots.len() && bound_slot < state.slots.len() {
                        if let Some(b_hi) = state.slots[bound_slot].hi_u64() {
                            let cur = state.slots[slot];
                            state.slots[slot] = match cur {
                                AbsVal::Const(c) => AbsVal::Const(c.min(b_hi)),
                                AbsVal::Range { lo, hi } => AbsVal::Range {
                                    lo: lo.min(b_hi),
                                    hi: hi.min(b_hi),
                                },
                                AbsVal::Top => AbsVal::Range { lo: 0, hi: b_hi },
                                AbsVal::PtrPlusConst { .. } => cur,
                            };
                        }
                    }
                }
                GuardFact::StrictUpperBySlot { slot, bound_slot } => {
                    if slot < state.slots.len() && bound_slot < state.slots.len() {
                        if let Some(b_hi) = state.slots[bound_slot].hi_u64().filter(|&h| h > 0) {
                            let max_v = b_hi - 1;
                            let cur = state.slots[slot];
                            state.slots[slot] = match cur {
                                AbsVal::Const(c) => AbsVal::Const(c.min(max_v)),
                                AbsVal::Range { lo, hi } => AbsVal::Range {
                                    lo: lo.min(max_v),
                                    hi: hi.min(max_v),
                                },
                                AbsVal::Top => AbsVal::Range { lo: 0, hi: max_v },
                                AbsVal::PtrPlusConst { .. } => cur,
                            };
                        }
                    }
                }
            }
        }
    }
}

fn check_mem_access_bounds(
    op: &'static str,
    is_store: bool,
    base: usize,
    idx: usize,
    width: usize,
    state: &AbsState,
    buf_spans: &BTreeMap<usize, (u64, bool, String)>,
) -> Result<(), Box<IntervalOobViolation>> {
    let base_val = state.slots.get(base).copied().unwrap_or(AbsVal::Top);
    let idx_val = state.slots.get(idx).copied().unwrap_or(AbsVal::Top);
    let AbsVal::PtrPlusConst { arg_idx, off } = base_val else {
        return Err(Box::new(IntervalOobViolation {
            op,
            buffer_param_index: None,
            buffer_name: format!("slot_{base}"),
            base_const_offset: None,
            access_width_bytes: width,
            inferred_idx_lo: idx_val.range_bounds().map(|(l, _)| l),
            inferred_idx_hi: idx_val.hi_u64(),
            required_max_end_offset: None,
            inferred_max_end_offset: None,
            reason: format!(
                "{op} base slot {base} is not statically derived from a declared `@pre` buffer parameter"
            ),
        }));
    };

    let Some(&(span_len, writable, ref buf_name)) = buf_spans.get(&arg_idx) else {
        return Err(Box::new(IntervalOobViolation {
            op,
            buffer_param_index: Some(arg_idx),
            buffer_name: format!("arg{arg_idx}"),
            base_const_offset: Some(off),
            access_width_bytes: width,
            inferred_idx_lo: idx_val.range_bounds().map(|(l, _)| l),
            inferred_idx_hi: idx_val.hi_u64(),
            required_max_end_offset: None,
            inferred_max_end_offset: None,
            reason: format!(
                "{op} targets arg{arg_idx} which has no `@pre` buffer extent declaration"
            ),
        }));
    };

    if is_store && !writable {
        return Err(Box::new(IntervalOobViolation {
            op,
            buffer_param_index: Some(arg_idx),
            buffer_name: buf_name.clone(),
            base_const_offset: Some(off),
            access_width_bytes: width,
            inferred_idx_lo: idx_val.range_bounds().map(|(l, _)| l),
            inferred_idx_hi: idx_val.hi_u64(),
            required_max_end_offset: Some(span_len),
            inferred_max_end_offset: None,
            reason: format!(
                "{op} writes to read-only buffer `{buf_name}` (arg {arg_idx}) declared without `@pre writable_const`"
            ),
        }));
    }

    let Some((idx_lo, idx_hi)) = idx_val.range_bounds() else {
        return Err(Box::new(IntervalOobViolation {
            op,
            buffer_param_index: Some(arg_idx),
            buffer_name: buf_name.clone(),
            base_const_offset: Some(off),
            access_width_bytes: width,
            inferred_idx_lo: None,
            inferred_idx_hi: None,
            required_max_end_offset: Some(span_len),
            inferred_max_end_offset: None,
            reason: format!(
                "{op} on `{buf_name}` (len={span_len} B, base_off={off}) uses unbounded index slot {idx}; mask with `i64.and` or guard with `i64.ult`/`i64.ule`"
            ),
        }));
    };

    let inferred_end = off
        .checked_add(idx_hi)
        .and_then(|s| s.checked_add(width as u64));
    let in_bounds = inferred_end.is_some_and(|e| e <= span_len);
    if !in_bounds {
        return Err(Box::new(IntervalOobViolation {
            op,
            buffer_param_index: Some(arg_idx),
            buffer_name: buf_name.clone(),
            base_const_offset: Some(off),
            access_width_bytes: width,
            inferred_idx_lo: Some(idx_lo),
            inferred_idx_hi: Some(idx_hi),
            required_max_end_offset: Some(span_len),
            inferred_max_end_offset: inferred_end,
            reason: format!(
                "{op} on `{buf_name}` exceeds declared extent {span_len} B: base_off={off} + idx_hi={idx_hi} + width={width} > {span_len}"
            ),
        }));
    }
    Ok(())
}

fn eval_abs_stmt(
    stmt: &StoreWorldStmt,
    state: &mut AbsState,
    buf_spans: &BTreeMap<usize, (u64, bool, String)>,
) -> Result<(), Box<IntervalOobViolation>> {
    match stmt {
        StoreWorldStmt::Nop => Ok(()),
        StoreWorldStmt::SetConst { dst, imm } => {
            state.slots[*dst] = AbsVal::Const(*imm);
            state.true_guards.remove(dst);
            state.false_guards.remove(dst);
            Ok(())
        }
        StoreWorldStmt::Copy { dst, src } => {
            state.slots[*dst] = state.slots[*src];
            if let Some(tg) = state.true_guards.get(src).cloned() {
                state.true_guards.insert(*dst, tg);
            } else {
                state.true_guards.remove(dst);
            }
            if let Some(fg) = state.false_guards.get(src).cloned() {
                state.false_guards.insert(*dst, fg);
            } else {
                state.false_guards.remove(dst);
            }
            Ok(())
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let lv = state.slots[*lhs];
            let rv = state.slots[*rhs];
            state.true_guards.remove(dst);
            state.false_guards.remove(dst);

            let out = match op {
                ScalarBinOp::Add => match (lv, rv) {
                    (AbsVal::PtrPlusConst { arg_idx, off }, AbsVal::Const(c))
                    | (AbsVal::Const(c), AbsVal::PtrPlusConst { arg_idx, off }) => off
                        .checked_add(c)
                        .filter(|&sum| sum < (1u64 << 62))
                        .map_or(AbsVal::Top, |sum| AbsVal::PtrPlusConst {
                            arg_idx,
                            off: sum,
                        }),
                    (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(a.wrapping_add(b)),
                    _ => match (lv.range_bounds(), rv.range_bounds()) {
                        (Some((l1, h1)), Some((l2, h2))) => {
                            if let (Some(lo), Some(hi)) = (l1.checked_add(l2), h1.checked_add(h2)) {
                                AbsVal::Range { lo, hi }
                            } else {
                                AbsVal::Top
                            }
                        }
                        _ => AbsVal::Top,
                    },
                },
                ScalarBinOp::Sub => match (lv, rv) {
                    (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(a.wrapping_sub(b)),
                    _ => match (lv.range_bounds(), rv.range_bounds()) {
                        (Some((l1, h1)), Some((l2, h2))) if l1 >= h2 => AbsVal::Range {
                            lo: l1 - h2,
                            hi: h1 - l2,
                        },
                        _ => AbsVal::Top,
                    },
                },
                ScalarBinOp::Mul => match (lv, rv) {
                    (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(a.wrapping_mul(b)),
                    _ => match (lv.range_bounds(), rv.range_bounds()) {
                        (Some((l1, h1)), Some((l2, h2))) => {
                            if let (Some(lo), Some(hi)) = (l1.checked_mul(l2), h1.checked_mul(h2)) {
                                AbsVal::Range { lo, hi }
                            } else {
                                AbsVal::Top
                            }
                        }
                        _ => AbsVal::Top,
                    },
                },
                ScalarBinOp::Band => {
                    let mut tg = Vec::new();
                    if let Some(g1) = state.true_guards.get(lhs) {
                        tg.extend(g1.iter().cloned());
                    }
                    if let Some(g2) = state.true_guards.get(rhs) {
                        tg.extend(g2.iter().cloned());
                    }
                    if !tg.is_empty() {
                        state.true_guards.insert(*dst, tg);
                    }
                    match (lv, rv) {
                        (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(a & b),
                        (AbsVal::Const(m), other) | (other, AbsVal::Const(m)) => {
                            let hi = other.hi_u64().map_or(m, |h| h.min(m));
                            AbsVal::Range { lo: 0, hi }
                        }
                        _ => match (lv.hi_u64(), rv.hi_u64()) {
                            (Some(h1), Some(h2)) => AbsVal::Range {
                                lo: 0,
                                hi: h1.min(h2),
                            },
                            (Some(h), None) | (None, Some(h)) => AbsVal::Range { lo: 0, hi: h },
                            (None, None) => AbsVal::Top,
                        },
                    }
                }
                ScalarBinOp::Bor => match (lv, rv) {
                    (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(a | b),
                    _ => match (lv.hi_u64(), rv.hi_u64()) {
                        (Some(h1), Some(h2)) => AbsVal::Range {
                            lo: 0,
                            hi: bit_or_upper(h1, h2),
                        },
                        _ => AbsVal::Top,
                    },
                },
                ScalarBinOp::Bxor => match (lv, rv) {
                    (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(a ^ b),
                    _ => match (lv.hi_u64(), rv.hi_u64()) {
                        (Some(h1), Some(h2)) => AbsVal::Range {
                            lo: 0,
                            hi: bit_or_upper(h1, h2),
                        },
                        _ => AbsVal::Top,
                    },
                },
                ScalarBinOp::Shl => match (lv, rv) {
                    (AbsVal::Const(a), AbsVal::Const(b)) => {
                        AbsVal::Const(a.wrapping_shl((b & 63) as u32))
                    }
                    (other, AbsVal::Const(b)) if b < 64 => {
                        if let Some((l1, h1)) = other.range_bounds() {
                            if h1 <= (u64::MAX >> b) {
                                AbsVal::Range {
                                    lo: l1 << b,
                                    hi: h1 << b,
                                }
                            } else {
                                AbsVal::Top
                            }
                        } else {
                            AbsVal::Top
                        }
                    }
                    _ => AbsVal::Top,
                },
                ScalarBinOp::Shr => match (lv, rv) {
                    (AbsVal::Const(a), AbsVal::Const(b)) => {
                        AbsVal::Const(a.wrapping_shr((b & 63) as u32))
                    }
                    (other, AbsVal::Const(b)) if b < 64 => {
                        if let Some((l1, h1)) = other.range_bounds() {
                            AbsVal::Range {
                                lo: l1 >> b,
                                hi: h1 >> b,
                            }
                        } else {
                            AbsVal::Range {
                                lo: 0,
                                hi: u64::MAX >> b,
                            }
                        }
                    }
                    (other, _) => other
                        .hi_u64()
                        .map_or(AbsVal::Top, |h| AbsVal::Range { lo: 0, hi: h }),
                },
                ScalarBinOp::Ult => {
                    let mut tg = Vec::new();
                    let mut fg = Vec::new();
                    if let AbsVal::Const(k) = rv {
                        if k > 0 {
                            tg.push(GuardFact::UpperBound {
                                slot: *lhs,
                                max_val: k - 1,
                            });
                        }
                        fg.push(GuardFact::LowerBound {
                            slot: *lhs,
                            min_val: k,
                        });
                    } else {
                        tg.push(GuardFact::StrictUpperBySlot {
                            slot: *lhs,
                            bound_slot: *rhs,
                        });
                    }
                    if !tg.is_empty() {
                        state.true_guards.insert(*dst, tg);
                    }
                    if !fg.is_empty() {
                        state.false_guards.insert(*dst, fg);
                    }
                    match (lv, rv) {
                        (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(u64::from(a < b)),
                        _ => AbsVal::Range { lo: 0, hi: 1 },
                    }
                }
                ScalarBinOp::Ule => {
                    let mut tg = Vec::new();
                    let mut fg = Vec::new();
                    if let AbsVal::Const(k) = rv {
                        tg.push(GuardFact::UpperBound {
                            slot: *lhs,
                            max_val: k,
                        });
                        if let Some(kp1) = k.checked_add(1) {
                            fg.push(GuardFact::LowerBound {
                                slot: *lhs,
                                min_val: kp1,
                            });
                        }
                    } else {
                        tg.push(GuardFact::UpperBySlot {
                            slot: *lhs,
                            bound_slot: *rhs,
                        });
                    }
                    if let AbsVal::Const(k) = lv {
                        tg.push(GuardFact::LowerBound {
                            slot: *rhs,
                            min_val: k,
                        });
                    }
                    if !tg.is_empty() {
                        state.true_guards.insert(*dst, tg);
                    }
                    if !fg.is_empty() {
                        state.false_guards.insert(*dst, fg);
                    }
                    match (lv, rv) {
                        (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(u64::from(a <= b)),
                        _ => AbsVal::Range { lo: 0, hi: 1 },
                    }
                }
                ScalarBinOp::Eq => {
                    if let AbsVal::Const(k) = rv {
                        state
                            .true_guards
                            .insert(*dst, vec![GuardFact::Exact { slot: *lhs, val: k }]);
                    } else if let AbsVal::Const(k) = lv {
                        state
                            .true_guards
                            .insert(*dst, vec![GuardFact::Exact { slot: *rhs, val: k }]);
                    }
                    match (lv, rv) {
                        (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(u64::from(a == b)),
                        _ => AbsVal::Range { lo: 0, hi: 1 },
                    }
                }
                ScalarBinOp::Ne => {
                    if let AbsVal::Const(k) = rv {
                        state
                            .false_guards
                            .insert(*dst, vec![GuardFact::Exact { slot: *lhs, val: k }]);
                    } else if let AbsVal::Const(k) = lv {
                        state
                            .false_guards
                            .insert(*dst, vec![GuardFact::Exact { slot: *rhs, val: k }]);
                    }
                    match (lv, rv) {
                        (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(u64::from(a != b)),
                        _ => AbsVal::Range { lo: 0, hi: 1 },
                    }
                }
                ScalarBinOp::Slt | ScalarBinOp::Sle => match (lv, rv) {
                    (AbsVal::Const(a), AbsVal::Const(b)) => AbsVal::Const(op.eval(a, b)),
                    _ => AbsVal::Range { lo: 0, hi: 1 },
                },
            };
            state.slots[*dst] = out;
            Ok(())
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        }
        | StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err(Box::new(IntervalOobViolation {
                    op: "load",
                    buffer_param_index: None,
                    buffer_name: "mmio".to_string(),
                    base_const_offset: None,
                    access_width_bytes: load_width_bytes(*width),
                    inferred_idx_lo: None,
                    inferred_idx_hi: None,
                    required_max_end_offset: None,
                    inferred_max_end_offset: None,
                    reason: "forbidden non-RAM load in RAM-only StoreWorld kernel".to_string(),
                }));
            }
            check_mem_access_bounds(
                "load",
                false,
                *base,
                *idx,
                load_width_bytes(*width),
                state,
                buf_spans,
            )?;
            state.slots[*dst] = match width {
                LoadWidth::U8 => AbsVal::Range { lo: 0, hi: 255 },
                LoadWidth::U16 => AbsVal::Range { lo: 0, hi: 65_535 },
                LoadWidth::U32 => AbsVal::Range {
                    lo: 0,
                    hi: u64::from(u32::MAX),
                },
                LoadWidth::U64 => AbsVal::Top,
            };
            state.true_guards.remove(dst);
            state.false_guards.remove(dst);
            Ok(())
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val: _,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err(Box::new(IntervalOobViolation {
                    op: "store",
                    buffer_param_index: None,
                    buffer_name: "mmio".to_string(),
                    base_const_offset: None,
                    access_width_bytes: width.byte_len(),
                    inferred_idx_lo: None,
                    inferred_idx_hi: None,
                    required_max_end_offset: None,
                    inferred_max_end_offset: None,
                    reason: "forbidden non-RAM store in RAM-only StoreWorld kernel".to_string(),
                }));
            }
            check_mem_access_bounds(
                "store",
                true,
                *base,
                *idx,
                width.byte_len(),
                state,
                buf_spans,
            )
        }
        StoreWorldStmt::Call { dst, .. } | StoreWorldStmt::CallSW { dst, .. } => {
            state.slots[*dst] = AbsVal::Top;
            state.true_guards.remove(dst);
            state.false_guards.remove(dst);
            Ok(())
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let mut then_st = state.clone();
            if let Some(tg) = state.true_guards.get(cond).cloned() {
                apply_guard_facts(&mut then_st, &tg);
                then_st.active_facts.extend(tg);
            }
            let mut else_st = state.clone();
            if let Some(fg) = state.false_guards.get(cond).cloned() {
                apply_guard_facts(&mut else_st, &fg);
                else_st.active_facts.extend(fg);
            }
            eval_abs_stmt(then_body, &mut then_st, buf_spans)?;
            eval_abs_stmt(else_body, &mut else_st, buf_spans)?;

            // Propagate flag-guard implications: if a slot is 1 iff then_branch ran (0 in else),
            // then `if %flag` inherits all active path facts of `then_st`!
            let mut new_true_guards: BTreeMap<usize, Vec<GuardFact>> = BTreeMap::new();
            let mut new_false_guards: BTreeMap<usize, Vec<GuardFact>> = BTreeMap::new();
            let mut written_then = BTreeSet::new();
            let mut written_else = BTreeSet::new();
            collect_written_slots(then_body, &mut written_then);
            collect_written_slots(else_body, &mut written_else);
            for (&k, v) in &state.true_guards {
                if !written_then.contains(&k) && !written_else.contains(&k) {
                    new_true_guards.insert(k, v.clone());
                }
            }
            for (&k, v) in &state.false_guards {
                if !written_then.contains(&k) && !written_else.contains(&k) {
                    new_false_guards.insert(k, v.clone());
                }
            }
            for i in 0..state.slots.len() {
                match (then_st.slots[i], else_st.slots[i]) {
                    (AbsVal::Const(a), AbsVal::Const(0))
                        if a != 0 && !then_st.active_facts.is_empty() =>
                    {
                        new_true_guards.insert(i, then_st.active_facts.clone());
                    }
                    (AbsVal::Const(0), AbsVal::Const(b))
                        if b != 0 && !else_st.active_facts.is_empty() =>
                    {
                        new_true_guards.insert(i, else_st.active_facts.clone());
                    }
                    (_, AbsVal::Const(0)) => {
                        if let Some(tg) = then_st.true_guards.get(&i) {
                            let mut combined = tg.clone();
                            combined.extend(then_st.active_facts.iter().cloned());
                            if !combined.is_empty() {
                                new_true_guards.insert(i, combined);
                            }
                        }
                    }
                    (AbsVal::Const(0), _) => {
                        if let Some(tg) = else_st.true_guards.get(&i) {
                            let mut combined = tg.clone();
                            combined.extend(else_st.active_facts.iter().cloned());
                            if !combined.is_empty() {
                                new_true_guards.insert(i, combined);
                            }
                        }
                    }
                    _ => {}
                }
                state.slots[i] = then_st.slots[i].join(else_st.slots[i]);
            }
            state.true_guards = new_true_guards;
            state.false_guards = new_false_guards;
            Ok(())
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let mut written = BTreeSet::new();
            collect_written_slots(body, &mut written);
            let mut inv = state.clone();
            for &s in &written {
                if s < inv.slots.len() {
                    inv.slots[s] = AbsVal::Top;
                    inv.true_guards.remove(&s);
                    inv.false_guards.remove(&s);
                }
            }
            inv.true_guards.retain(|k, _| !written.contains(k));
            inv.false_guards.retain(|k, _| !written.contains(k));

            let mut body_st = inv.clone();
            body_st.slots[*iter_slot] = match state.slots[*count_slot].hi_u64() {
                Some(0) => AbsVal::Const(0),
                Some(hi) => AbsVal::Range { lo: 0, hi: hi - 1 },
                None => AbsVal::Top,
            };
            eval_abs_stmt(body, &mut body_st, buf_spans)?;
            *state = inv;
            Ok(())
        }
        StoreWorldStmt::BreakIf { cond_slot: _ } => Ok(()),
        StoreWorldStmt::Pair(a, b) => {
            eval_abs_stmt(a, state, buf_spans)?;
            eval_abs_stmt(b, state, buf_spans)
        }
    }
}

fn check_static_interval_bounds(
    prog: &StoreWorldSsaProgram,
    param_names: &BTreeMap<usize, String>,
) -> Result<(), Box<IntervalOobViolation>> {
    let mut buf_spans: BTreeMap<usize, (u64, bool, String)> = BTreeMap::new();
    for &(arg_idx, len) in &prog.entry_pre().readable_const {
        let name = param_names
            .get(&arg_idx)
            .cloned()
            .unwrap_or_else(|| format!("arg{arg_idx}"));
        buf_spans.insert(arg_idx, (len, false, name));
    }
    for &(arg_idx, len) in &prog.entry_pre().writable_const {
        let name = param_names
            .get(&arg_idx)
            .cloned()
            .unwrap_or_else(|| format!("arg{arg_idx}"));
        buf_spans.insert(arg_idx, (len, true, name));
    }

    let mut slots = vec![AbsVal::Top; prog.num_slots()];
    for &arg_idx in buf_spans.keys() {
        if arg_idx < slots.len() {
            slots[arg_idx] = AbsVal::PtrPlusConst { arg_idx, off: 0 };
        }
    }
    for &(arg_idx, lo, hi) in &prog.entry_pre().arg_bounds {
        if arg_idx < slots.len() {
            slots[arg_idx] = AbsVal::Range { lo, hi };
        }
    }

    let mut state = AbsState {
        slots,
        true_guards: BTreeMap::new(),
        false_guards: BTreeMap::new(),
        active_facts: Vec::new(),
    };
    eval_abs_stmt(prog.body(), &mut state, &buf_spans)
}

// ----------------------------------------------------------------------------
// Generic Multi-Buffer Tracked Evaluator & Dossier Vector Harness
// ----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
struct GenericWriteEvent {
    buf_idx: usize,
    offset: usize,
    len: usize,
}

#[derive(Clone, Debug)]
struct GenericEvalBuffers {
    /// Maps parameter index -> buffer bytes (base address = `GENERIC_BUF_BASES[buf_idx]`).
    bufs: Vec<Option<Vec<u8>>>,
}

impl GenericEvalBuffers {
    fn resolve_slice(&self, addr: u64, len: usize) -> Result<&[u8], String> {
        let end = addr
            .checked_add(len as u64)
            .ok_or_else(|| format!("address overflow at 0x{addr:x} + {len}"))?;
        for (idx, maybe_buf) in self.bufs.iter().enumerate() {
            if let Some(buf) = maybe_buf {
                let base = GENERIC_BUF_BASES[idx];
                let limit = base + buf.len() as u64;
                if addr >= base && end <= limit {
                    let off = (addr - base) as usize;
                    return Ok(&buf[off..off + len]);
                }
            }
        }
        Err(format!(
            "out-of-bounds memory load [0x{addr:x}..0x{end:x}) outside declared dossier buffers"
        ))
    }

    fn resolve_slice_mut(&mut self, addr: u64, len: usize) -> Result<(usize, usize, &mut [u8]), String> {
        let end = addr
            .checked_add(len as u64)
            .ok_or_else(|| format!("address overflow at 0x{addr:x} + {len}"))?;
        for (idx, maybe_buf) in self.bufs.iter_mut().enumerate() {
            if let Some(buf) = maybe_buf {
                let base = GENERIC_BUF_BASES[idx];
                let limit = base + buf.len() as u64;
                if addr >= base && end <= limit {
                    let off = (addr - base) as usize;
                    return Ok((idx, off, &mut buf[off..off + len]));
                }
            }
        }
        Err(format!(
            "out-of-bounds memory store [0x{addr:x}..0x{end:x}) outside declared dossier buffers"
        ))
    }
}

fn eval_sw_stmt_generic(
    stmt: &StoreWorldStmt,
    slots: &mut [u64],
    mem: &mut GenericEvalBuffers,
    writes: &mut Vec<GenericWriteEvent>,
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
                return Err("forbidden non-RAM load in RAM-only StoreWorld kernel".to_string());
            }
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let bytes = mem.resolve_slice(addr, load_width_bytes(*width))?;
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
                return Err("forbidden non-RAM load_be in RAM-only StoreWorld kernel".to_string());
            }
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let bytes = mem.resolve_slice(addr, load_width_bytes(*width))?;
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
                return Err("forbidden non-RAM store in RAM-only StoreWorld kernel".to_string());
            }
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let len = width.byte_len();
            let v = slots[*val];
            let (buf_idx, off, dst_slice) = mem.resolve_slice_mut(addr, len)?;
            writes.push(GenericWriteEvent {
                buf_idx,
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
                return Err("forbidden non-RAM store_be in RAM-only StoreWorld kernel".to_string());
            }
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let len = width.byte_len();
            let v = slots[*val];
            let (buf_idx, off, dst_slice) = mem.resolve_slice_mut(addr, len)?;
            writes.push(GenericWriteEvent {
                buf_idx,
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
            Err("generic fast-filter requires leaf StoreWorld kernel (zero call/call_sw)".to_string())
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_sw_stmt_generic(then_body, slots, mem, writes)
            } else {
                eval_sw_stmt_generic(else_body, slots, mem, writes)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = slots[*count_slot];
            if cnt > GENERIC_MAX_EVAL_LOOP_ITERS {
                return Err(format!(
                    "forLoop trip count {cnt} exceeds fast-fail cap {GENERIC_MAX_EVAL_LOOP_ITERS}"
                ));
            }
            slots[*iter_slot] = 0;
            for i in 0..cnt {
                eval_sw_stmt_generic(body, slots, mem, writes)?;
                slots[*iter_slot] = i.wrapping_add(1);
            }
            Ok(())
        }
        StoreWorldStmt::BreakIf { cond_slot } => Err(format!(
            "E_SYNTH_UNSUPPORTED_BREAK_IF: break_if (cond_slot={cond_slot}) not supported in generic synth eval"
        )),
        StoreWorldStmt::Pair(a, b) => {
            eval_sw_stmt_generic(a, slots, mem, writes)?;
            eval_sw_stmt_generic(b, slots, mem, writes)
        }
    }
}

fn run_generic_prog(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    mem: &mut GenericEvalBuffers,
) -> Result<(i64, Vec<GenericWriteEvent>), String> {
    let mut slots = vec![0u64; prog.num_slots()];
    for (idx, val) in args.iter().enumerate() {
        if idx < slots.len() {
            slots[idx] = *val;
        }
    }
    let mut writes = Vec::with_capacity(64);
    eval_sw_stmt_generic(prog.body(), &mut slots, mem, &mut writes)?;
    Ok((slots[prog.ret_slot()] as i64, writes))
}

fn check_writes_against_ro_regions(
    writes: &[GenericWriteEvent],
    ro_regions: &[ByteRangeSpec],
    param_names: &BTreeMap<usize, String>,
) -> Option<(GenericWriteEvent, ByteRangeSpec, String)> {
    for w in writes {
        let w_end = w.offset.saturating_add(w.len);
        for ro in ro_regions {
            if w.buf_idx == ro.buf_idx && w.offset < ro.end && w_end > ro.start {
                let name = param_names
                    .get(&w.buf_idx)
                    .cloned()
                    .unwrap_or_else(|| format!("buf{}", w.buf_idx));
                return Some((*w, *ro, name));
            }
        }
    }
    None
}

fn read_u64_le_slice(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

fn read_u32_le_slice(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

#[derive(Clone, Debug)]
struct VectorFailure {
    category: DiagnosticCategory,
    error_code: &'static str,
    vector_name: String,
    message: String,
    minimal_input: Value,
    expected_rc: Option<i64>,
    actual_rc: Option<i64>,
    memory_diff: Value,
    violating_write: Option<Value>,
}

fn check_declarative_memory_vector(
    prog: &StoreWorldSsaProgram,
    dossier: &VerifiedDossier,
    vec_val: &Value,
    param_names: &BTreeMap<usize, String>,
    canary_override: Option<u8>,
) -> Result<(), Box<VectorFailure>> {
    let name = vec_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("declarative_vector")
        .to_string();
    let input = vec_val.get("input").unwrap_or(&Value::Null);
    let expected = vec_val.get("expected").unwrap_or(&Value::Null);
    let canary = canary_override.unwrap_or_else(|| {
        input
            .get("canary_fill")
            .and_then(parse_u64_json)
            .map_or(0xA5, |v| (v & 0xFF) as u8)
    });

    let mut bufs: Vec<Option<Vec<u8>>> = vec![None; 4];
    for p in &dossier.params {
        if p.is_buffer && p.index < 4 {
            bufs[p.index] = Some(vec![canary; p.min_bytes]);
        }
    }

    if let Some(buf_map) = input.get("buffers").and_then(Value::as_object) {
        for (k, spec) in buf_map {
            let idx = k
                .parse::<usize>()
                .ok()
                .or_else(|| dossier.params.iter().find(|p| p.name == *k).map(|p| p.index));
            if let Some(buf_idx) = idx.filter(|&i| i < 4) {
                let buf = bufs[buf_idx].get_or_insert_with(|| vec![canary; 4096]);
                if let Some(fill) = spec.get("fill").and_then(parse_u64_json) {
                    buf.fill((fill & 0xFF) as u8);
                }
                if let Some(hex_str) = spec.get("hex").and_then(Value::as_str) {
                    if let Ok(bytes) = decode_hex_bytes(hex_str) {
                        let copy_len = bytes.len().min(buf.len());
                        buf[..copy_len].copy_from_slice(&bytes[..copy_len]);
                    }
                }
                if let Some(arr) = spec.get("bytes").and_then(Value::as_array) {
                    for (i, b) in arr.iter().enumerate() {
                        if i < buf.len() {
                            if let Some(v) = parse_u64_json(b) {
                                buf[i] = (v & 0xFF) as u8;
                            }
                        }
                    }
                }
                if let Some(u64_map) = spec.get("u64_le").and_then(Value::as_object) {
                    for (off_s, val_j) in u64_map {
                        if let (Ok(off), Some(v)) = (off_s.parse::<usize>(), parse_u64_json(val_j))
                        {
                            if off + 8 <= buf.len() {
                                write_u64_le(buf, off, v);
                            }
                        }
                    }
                }
            }
        }
    }

    let mut args = [0u64; 4];
    for i in 0..4 {
        if bufs[i].is_some() {
            args[i] = GENERIC_BUF_BASES[i];
        }
    }
    if let Some(arg_arr) = input.get("args").and_then(Value::as_array) {
        for (i, v) in arg_arr.iter().enumerate().take(4) {
            if bufs[i].is_none() {
                if let Some(val) = parse_u64_json(v) {
                    args[i] = val;
                }
            }
        }
    }

    let mut mem = GenericEvalBuffers { bufs };
    let (actual_rc, writes) = run_generic_prog(prog, args, &mut mem).map_err(|msg| {
        Box::new(VectorFailure {
            category: DiagnosticCategory::IntervalOob,
            error_code: "E_SYNTH_INTERVAL_OOB",
            vector_name: name.clone(),
            message: format!("runtime memory fault on `{name}`: {msg}"),
            minimal_input: input.clone(),
            expected_rc: expected.get("rc").and_then(parse_i64_json),
            actual_rc: None,
            memory_diff: json!({ "runtime_error": msg }),
            violating_write: None,
        })
    })?;

    // Write-footprint checks (contract-level read-only + vector-level constraints)
    if let Some((w, ro, bname)) =
        check_writes_against_ro_regions(&writes, &dossier.read_only_regions, param_names)
    {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::WriteFootprintLeak,
            error_code: "E_SYNTH_WRITE_FOOTPRINT_LEAK",
            vector_name: name.clone(),
            message: format!(
                "vector `{name}` wrote to read-only region `{bname}[{}..{})` at offset {} (len {})",
                ro.start, ro.end, w.offset, w.len
            ),
            minimal_input: input.clone(),
            expected_rc: expected.get("rc").and_then(parse_i64_json),
            actual_rc: Some(actual_rc),
            memory_diff: json!({ "executed_writes": writes.len() }),
            violating_write: Some(json!({
                "buf_idx": w.buf_idx,
                "buf_name": bname,
                "offset": w.offset,
                "len": w.len,
                "forbidden_read_only_region": [ro.start, ro.end]
            })),
        }));
    }
    if expected.get("forbid_all_writes").and_then(Value::as_bool) == Some(true) {
        if let Some(first) = writes.first() {
            let bname = param_names
                .get(&first.buf_idx)
                .cloned()
                .unwrap_or_else(|| format!("buf{}", first.buf_idx));
            return Err(Box::new(VectorFailure {
                category: DiagnosticCategory::WriteFootprintLeak,
                error_code: "E_SYNTH_WRITE_FOOTPRINT_LEAK",
                vector_name: name.clone(),
                message: format!(
                    "vector `{name}` forbids all writes (including transient store-then-restore), but executed {} write(s); first at `{bname}[{}..{})`",
                    writes.len(),
                    first.offset,
                    first.offset + first.len
                ),
                minimal_input: input.clone(),
                expected_rc: expected.get("rc").and_then(parse_i64_json),
                actual_rc: Some(actual_rc),
                memory_diff: json!({ "executed_writes": writes.len() }),
                violating_write: Some(json!({
                    "buf_idx": first.buf_idx,
                    "buf_name": bname,
                    "offset": first.offset,
                    "len": first.len
                })),
            }));
        }
    }
    if let Some(allowed) = expected
        .get("allowed_write_ranges")
        .and_then(Value::as_array)
    {
        for w in &writes {
            let w_end = w.offset + w.len;
            let ok = allowed.iter().any(|r| {
                let b = r.get("buf").and_then(parse_u64_json).map(|u| u as usize);
                let s = r.get("start").and_then(parse_u64_json).map(|u| u as usize);
                let e = r.get("end").and_then(parse_u64_json).map(|u| u as usize);
                matches!((b, s, e), (Some(bi), Some(st), Some(en)) if bi == w.buf_idx && w.offset >= st && w_end <= en)
            });
            if !ok {
                let bname = param_names
                    .get(&w.buf_idx)
                    .cloned()
                    .unwrap_or_else(|| format!("buf{}", w.buf_idx));
                return Err(Box::new(VectorFailure {
                    category: DiagnosticCategory::WriteFootprintLeak,
                    error_code: "E_SYNTH_WRITE_FOOTPRINT_LEAK",
                    vector_name: name.clone(),
                    message: format!(
                        "vector `{name}` wrote outside allowed_write_ranges at `{bname}[{}..{})`",
                        w.offset, w_end
                    ),
                    minimal_input: input.clone(),
                    expected_rc: expected.get("rc").and_then(parse_i64_json),
                    actual_rc: Some(actual_rc),
                    memory_diff: json!({ "executed_writes": writes.len() }),
                    violating_write: Some(json!({
                        "buf_idx": w.buf_idx,
                        "buf_name": bname,
                        "offset": w.offset,
                        "len": w.len
                    })),
                }));
            }
        }
    }

    if let Some(exp_rc) = expected.get("rc").and_then(parse_i64_json) {
        if actual_rc != exp_rc {
            return Err(Box::new(VectorFailure {
                category: DiagnosticCategory::BehavioralMismatch,
                error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                vector_name: name.clone(),
                message: format!(
                    "return code mismatch on `{name}`: expected {exp_rc}, actual {actual_rc}"
                ),
                minimal_input: input.clone(),
                expected_rc: Some(exp_rc),
                actual_rc: Some(actual_rc),
                memory_diff: json!({ "rc_expected": exp_rc, "rc_actual": actual_rc }),
                violating_write: None,
            }));
        }
    }

    if let Some(exp_bufs) = expected.get("buffers").and_then(Value::as_object) {
        for (k, spec) in exp_bufs {
            let idx = k
                .parse::<usize>()
                .ok()
                .or_else(|| dossier.params.iter().find(|p| p.name == *k).map(|p| p.index));
            if let Some(buf_idx) = idx.filter(|&i| i < 4) {
                if let Some(actual_buf) = &mem.bufs[buf_idx] {
                    if let Some(u64_map) = spec.get("u64_le").and_then(Value::as_object) {
                        for (off_s, val_j) in u64_map {
                            if let (Ok(off), Some(exp_v)) =
                                (off_s.parse::<usize>(), parse_u64_json(val_j))
                            {
                                if off + 8 <= actual_buf.len() {
                                    let act_v = read_u64_le_slice(actual_buf, off);
                                    if act_v != exp_v {
                                        return Err(Box::new(VectorFailure {
                                            category: DiagnosticCategory::BehavioralMismatch,
                                            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                                            vector_name: name.clone(),
                                            message: format!(
                                                "buffer `{k}` u64 mismatch at offset {off} on `{name}`: expected {exp_v}, actual {act_v}"
                                            ),
                                            minimal_input: input.clone(),
                                            expected_rc: expected.get("rc").and_then(parse_i64_json),
                                            actual_rc: Some(actual_rc),
                                            memory_diff: json!({
                                                "buffer": k,
                                                "offset": off,
                                                "expected_u64": exp_v.to_string(),
                                                "actual_u64": act_v.to_string()
                                            }),
                                            violating_write: None,
                                        }));
                                    }
                                }
                            }
                        }
                    }
                    if let Some(hex_str) = spec.get("hex").and_then(Value::as_str) {
                        if let Ok(exp_bytes) = decode_hex_bytes(hex_str) {
                            let len = exp_bytes.len().min(actual_buf.len());
                            if actual_buf[..len] != exp_bytes[..len] {
                                let (cnt, sample) =
                                    diff_slice(&exp_bytes[..len], &actual_buf[..len], 16);
                                return Err(Box::new(VectorFailure {
                                    category: DiagnosticCategory::BehavioralMismatch,
                                    error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                                    vector_name: name.clone(),
                                    message: format!(
                                        "buffer `{k}` byte mismatch on `{name}` ({cnt} bytes differ)"
                                    ),
                                    minimal_input: input.clone(),
                                    expected_rc: expected.get("rc").and_then(parse_i64_json),
                                    actual_rc: Some(actual_rc),
                                    memory_diff: json!({
                                        "buffer": k,
                                        "changed_count": cnt,
                                        "diff_sample": sample
                                    }),
                                    violating_write: None,
                                }));
                            }
                        }
                    }
                }
            }
        }
    }

    Ok(())
}

fn check_mcp_egress_vector(
    prog: &StoreWorldSsaProgram,
    dossier: &VerifiedDossier,
    vec_val: &Value,
    param_names: &BTreeMap<usize, String>,
    canary: u8,
) -> Result<(), Box<VectorFailure>> {
    let name = vec_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("mcp_vector")
        .to_string();
    let input = vec_val.get("input").unwrap_or(&Value::Null);
    let expected = vec_val.get("expected").unwrap_or(&Value::Null);

    let mut req = vec![canary; 4096];
    let mut policy = vec![canary; 128];

    if let Some(arr) = input.get("req_bytes").and_then(Value::as_array) {
        for (i, b) in arr.iter().enumerate() {
            if i < req.len() {
                req[i] = parse_u64_json(b).unwrap_or(0) as u8;
            }
        }
    }
    let req_len = input
        .get("req_len")
        .and_then(parse_u64_json)
        .unwrap_or(0);
    let flags = input.get("flags").and_then(parse_u64_json).unwrap_or(0);
    let min_len = input.get("min_len").and_then(parse_u64_json).unwrap_or(2);
    let max_len = input
        .get("max_len")
        .and_then(parse_u64_json)
        .unwrap_or(4096);
    let slot_count = input
        .get("slot_count")
        .and_then(parse_u64_json)
        .unwrap_or(0);
    let prefix_offset = input
        .get("prefix_offset")
        .and_then(parse_u64_json)
        .unwrap_or(0);

    write_u64_le(&mut policy, 0, min_len);
    write_u64_le(&mut policy, 8, max_len);
    write_u64_le(&mut policy, 16, slot_count);
    write_u64_le(&mut policy, 24, prefix_offset);
    for s in 0..4usize {
        let base = 32 + s * 16;
        policy[base..base + 16].fill(0);
        if let Some(slot_str) = input
            .get("slots")
            .and_then(Value::as_array)
            .and_then(|arr| arr.get(s))
            .and_then(Value::as_str)
        {
            let b = slot_str.as_bytes();
            let clamped = b.len().min(15);
            policy[base] = clamped as u8;
            policy[base + 1..base + 1 + clamped].copy_from_slice(&b[..clamped]);
        }
    }

    let mut mem = GenericEvalBuffers {
        bufs: vec![Some(req), Some(policy), None, None],
    };
    let args = [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], req_len, flags];
    let (actual_rc, writes) =
        run_generic_prog(prog, args, &mut mem).map_err(|msg| Box::new(VectorFailure {
            category: DiagnosticCategory::IntervalOob,
            error_code: "E_SYNTH_INTERVAL_OOB",
            vector_name: name.clone(),
            message: format!("runtime memory fault on `{name}`: {msg}"),
            minimal_input: input.clone(),
            expected_rc: expected.get("decision").and_then(parse_i64_json),
            actual_rc: None,
            memory_diff: json!({ "runtime_error": msg }),
            violating_write: None,
        }))?;

    if let Some((w, ro, bname)) =
        check_writes_against_ro_regions(&writes, &dossier.read_only_regions, param_names)
    {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::WriteFootprintLeak,
            error_code: "E_SYNTH_WRITE_FOOTPRINT_LEAK",
            vector_name: name.clone(),
            message: format!(
                "vector `{name}` mutated read-only region `{bname}[{}..{})` at offset {} (len {})",
                ro.start, ro.end, w.offset, w.len
            ),
            minimal_input: input.clone(),
            expected_rc: expected.get("decision").and_then(parse_i64_json),
            actual_rc: Some(actual_rc),
            memory_diff: json!({ "executed_writes": writes.len() }),
            violating_write: Some(json!({
                "buf_idx": w.buf_idx,
                "buf_name": bname,
                "offset": w.offset,
                "len": w.len,
                "forbidden_read_only_region": [ro.start, ro.end]
            })),
        }));
    }

    let exp_decision = expected
        .get("decision")
        .and_then(parse_i64_json)
        .unwrap_or(0);
    let exp_offending = expected
        .get("offending_offset")
        .and_then(parse_u64_json)
        .unwrap_or(0);
    let exp_slot = expected
        .get("matched_slot")
        .and_then(parse_i64_json)
        .unwrap_or(-1);
    let exp_scanned = expected
        .get("scanned_bytes")
        .and_then(parse_u64_json)
        .unwrap_or(0);

    let pol = mem.bufs[1].as_deref().unwrap_or(&[]);
    let act_decision = read_u64_le_slice(pol, 96) as i64;
    let act_offending = read_u64_le_slice(pol, 104);
    let act_slot = read_u64_le_slice(pol, 112) as i64;
    let act_scanned = read_u64_le_slice(pol, 120);

    if actual_rc != exp_decision
        || act_decision != exp_decision
        || act_offending != exp_offending
        || act_slot != exp_slot
        || act_scanned != exp_scanned
    {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!(
                "MCP egress filter mismatch on `{name}`: expected (rc={exp_decision}, off={exp_offending}, slot={exp_slot}, scanned={exp_scanned}), actual (rc={actual_rc}, audit_rc={act_decision}, off={act_offending}, slot={act_slot}, scanned={act_scanned})"
            ),
            minimal_input: input.clone(),
            expected_rc: Some(exp_decision),
            actual_rc: Some(actual_rc),
            memory_diff: json!({
                "expected_audit": {
                    "decision": exp_decision,
                    "offending_offset": exp_offending,
                    "matched_slot": exp_slot,
                    "scanned_bytes": exp_scanned
                },
                "actual_audit": {
                    "decision": act_decision,
                    "offending_offset": act_offending,
                    "matched_slot": act_slot,
                    "scanned_bytes": act_scanned
                }
            }),
            violating_write: None,
        }));
    }
    Ok(())
}

fn check_gpu_compositor_vector(
    prog: &StoreWorldSsaProgram,
    vec_val: &Value,
    param_names: &BTreeMap<usize, String>,
    canary: u8,
) -> Result<(), Box<VectorFailure>> {
    let name = vec_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("gpu_vector")
        .to_string();
    let input = vec_val.get("input").unwrap_or(&Value::Null);
    let expected = vec_val.get("expected").unwrap_or(&Value::Null);

    let mut disp = vec![canary; 4096];
    let mut io = vec![canary; 64];

    let g = |k: &str| input.get(k).and_then(parse_u64_json).unwrap_or(0);
    let a0 = g("a0");
    let op = g("op");
    let arg = g("arg");
    write_u64_le(&mut disp, 0, g("fb_width"));
    write_u64_le(&mut disp, 8, g("fb_height"));
    write_u64_le(&mut disp, 16, g("surface_count"));
    write_u64_le(&mut disp, 40, g("frame_seq"));

    let slot = (a0 & 7) as usize;
    let s_base = 64 + slot * 64;
    write_u64_le(&mut disp, s_base, g("s_active"));
    write_u64_le(&mut disp, s_base + 8, g("s_owner"));
    write_u64_le(&mut disp, s_base + 16, g("s_x"));
    write_u64_le(&mut disp, s_base + 24, g("s_y"));
    write_u64_le(&mut disp, s_base + 32, g("s_w"));
    write_u64_le(&mut disp, s_base + 40, g("s_h"));
    write_u64_le(&mut disp, s_base + 48, g("s_rgba"));
    write_u64_le(&mut disp, s_base + 56, g("s_z"));

    for (i, key) in ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"]
        .iter()
        .enumerate()
    {
        write_u64_le(&mut io, i * 8, g(key));
    }

    let mut mem = GenericEvalBuffers {
        bufs: vec![Some(disp), Some(io), None, None],
    };
    let (actual_rc, writes) =
        run_generic_prog(prog, [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], op, arg], &mut mem)
            .map_err(|msg| Box::new(VectorFailure {
                category: DiagnosticCategory::IntervalOob,
                error_code: "E_SYNTH_INTERVAL_OOB",
                vector_name: name.clone(),
                message: format!("runtime memory fault on `{name}`: {msg}"),
                minimal_input: input.clone(),
                expected_rc: expected.get("rc").and_then(parse_i64_json),
                actual_rc: None,
                memory_diff: json!({ "runtime_error": msg }),
                violating_write: None,
            }))?;

    let exp_rc = expected.get("rc").and_then(parse_i64_json).unwrap_or(0);
    let outcome = expected
        .get("outcome")
        .and_then(Value::as_str)
        .unwrap_or("");
    let is_zero_mutation = matches!(
        outcome,
        "create_oob" | "create_denied" | "composite_denied" | "invalid_op"
    );

    if is_zero_mutation {
        if let Some(first) = writes.first() {
            let bname = param_names
                .get(&first.buf_idx)
                .cloned()
                .unwrap_or_else(|| format!("buf{}", first.buf_idx));
            return Err(Box::new(VectorFailure {
                category: DiagnosticCategory::WriteFootprintLeak,
                error_code: "E_SYNTH_WRITE_FOOTPRINT_LEAK",
                vector_name: name.clone(),
                message: format!(
                    "error path `{outcome}` on `{name}` executed forbidden write to `{bname}[{}..{})`",
                    first.offset,
                    first.offset + first.len
                ),
                minimal_input: input.clone(),
                expected_rc: Some(exp_rc),
                actual_rc: Some(actual_rc),
                memory_diff: json!({ "executed_writes": writes.len(), "outcome": outcome }),
                violating_write: Some(json!({
                    "buf_idx": first.buf_idx,
                    "buf_name": bname,
                    "offset": first.offset,
                    "len": first.len
                })),
            }));
        }
    }

    if actual_rc != exp_rc {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!(
                "GPU compositor rc mismatch on `{name}`: expected {exp_rc}, actual {actual_rc}"
            ),
            minimal_input: input.clone(),
            expected_rc: Some(exp_rc),
            actual_rc: Some(actual_rc),
            memory_diff: json!({ "outcome": outcome }),
            violating_write: None,
        }));
    }

    if let Some(st) = expected.get("state") {
        let d = mem.bufs[0].as_deref().unwrap_or(&[]);
        let checks = [
            ("fb_width", 0usize, st.get("fb_width")),
            ("fb_height", 8usize, st.get("fb_height")),
            ("surface_count", 16usize, st.get("surface_count")),
            ("frame_seq", 40usize, st.get("frame_seq")),
        ];
        for (field, off, exp_v) in checks {
            if let Some(ev) = exp_v.and_then(parse_u64_json) {
                let av = read_u64_le_slice(d, off);
                if av != ev {
                    return Err(Box::new(VectorFailure {
                        category: DiagnosticCategory::BehavioralMismatch,
                        error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                        vector_name: name.clone(),
                        message: format!(
                            "GPU compositor header `{field}` mismatch on `{name}`: expected {ev}, actual {av}"
                        ),
                        minimal_input: input.clone(),
                        expected_rc: Some(exp_rc),
                        actual_rc: Some(actual_rc),
                        memory_diff: json!({ "field": field, "offset": off, "expected": ev.to_string(), "actual": av.to_string() }),
                        violating_write: None,
                    }));
                }
            }
        }
        if let Some(surf) = st.get("surface") {
            let s_checks = [
                ("active", 0usize),
                ("owner", 8),
                ("x", 16),
                ("y", 24),
                ("w", 32),
                ("h", 40),
                ("rgba", 48),
                ("z", 56),
            ];
            for (field, rel) in s_checks {
                if let Some(ev) = surf.get(field).and_then(parse_u64_json) {
                    let av = read_u64_le_slice(d, s_base + rel);
                    if av != ev {
                        return Err(Box::new(VectorFailure {
                            category: DiagnosticCategory::BehavioralMismatch,
                            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                            vector_name: name.clone(),
                            message: format!(
                                "GPU surface[{slot}].{field} mismatch on `{name}`: expected {ev}, actual {av}"
                            ),
                            minimal_input: input.clone(),
                            expected_rc: Some(exp_rc),
                            actual_rc: Some(actual_rc),
                            memory_diff: json!({ "surface_slot": slot, "field": field, "expected": ev.to_string(), "actual": av.to_string() }),
                            violating_write: None,
                        }));
                    }
                }
            }
        }
        if let Some(fb_writes) = st.get("fb_writes").and_then(Value::as_array) {
            for fw in fb_writes {
                let off = fw.get("off").and_then(parse_u64_json).unwrap_or(0) as usize;
                let exp_rgba = fw.get("rgba").and_then(parse_u64_json).unwrap_or(0) as u32;
                let act_rgba = read_u32_le_slice(d, 1088 + off);
                if act_rgba != exp_rgba {
                    return Err(Box::new(VectorFailure {
                        category: DiagnosticCategory::BehavioralMismatch,
                        error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                        vector_name: name.clone(),
                        message: format!(
                            "GPU framebuffer pixel mismatch at disp[{}] on `{name}`: expected 0x{exp_rgba:08x}, actual 0x{act_rgba:08x}",
                            1088 + off
                        ),
                        minimal_input: input.clone(),
                        expected_rc: Some(exp_rc),
                        actual_rc: Some(actual_rc),
                        memory_diff: json!({ "fb_offset": 1088 + off, "expected_rgba": exp_rgba, "actual_rgba": act_rgba }),
                        violating_write: None,
                    }));
                }
            }
        }
    }
    Ok(())
}

fn check_nvme_v1_v2_vector(
    prog: &StoreWorldSsaProgram,
    vec_val: &Value,
    io_len: usize,
    unified_mailbox: bool,
    param_names: &BTreeMap<usize, String>,
    canary: u8,
) -> Result<(), Box<VectorFailure>> {
    let name = vec_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("nvme_vector")
        .to_string();
    let input = vec_val.get("input").unwrap_or(&Value::Null);
    let expected = vec_val.get("expected").unwrap_or(&Value::Null);

    let g = |k: &str, default: u64| input.get(k).and_then(parse_u64_json).unwrap_or(default);
    let qsize = g("qsize", 16);
    let sq_tail = g("sq_tail", 0);
    let cq_head = g("cq_head", 0);
    let cq_phase = g("cq_phase", 1);
    let max_lba = g("max_lba", 2048);
    let submitted = g("submitted", 0);
    let completed = g("completed", 0);
    let opcode = g("opcode", 1);
    let nsid = g("nsid", 1);
    let slba = g("slba", 0);
    let nlb = g("nlb", 1);
    let prp1 = g("prp1", 131_072);
    let cqe_cid = g("cqe_cid", 0) as u16;
    let cqe_status = g("cqe_status", 1) as u16;
    let op = if unified_mailbox {
        g("sub_op", 1)
    } else {
        g("op", 1)
    };

    let mut nvme = vec![canary; 4096];
    let mut io = vec![canary; io_len];
    write_u64_le(&mut nvme, 0, qsize);
    write_u64_le(&mut nvme, 8, sq_tail);
    write_u64_le(&mut nvme, 16, cq_head);
    write_u64_le(&mut nvme, 24, cq_phase);
    write_u64_le(&mut nvme, 32, max_lba);
    write_u64_le(&mut nvme, 40, submitted);
    write_u64_le(&mut nvme, 48, completed);
    write_u64_le(&mut nvme, 56, 0);

    let cq_slot = (cq_head & 15) as usize;
    let cq_off = 1088 + cq_slot * 16;
    write_u16_le(&mut nvme, cq_off + 12, cqe_cid);
    write_u16_le(&mut nvme, cq_off + 14, cqe_status);

    let io_in_base = if unified_mailbox { 32 } else { 0 };
    write_u64_le(&mut io, io_in_base, opcode);
    write_u64_le(&mut io, io_in_base + 8, nsid);
    write_u64_le(&mut io, io_in_base + 16, slba);
    write_u64_le(&mut io, io_in_base + 24, nlb);
    write_u64_le(&mut io, io_in_base + 32, prp1);

    let mut mem = GenericEvalBuffers {
        bufs: vec![Some(nvme), Some(io), None, None],
    };
    let (actual_rc, writes) =
        run_generic_prog(prog, [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], op, 0], &mut mem)
            .map_err(|msg| Box::new(VectorFailure {
                category: DiagnosticCategory::IntervalOob,
                error_code: "E_SYNTH_INTERVAL_OOB",
                vector_name: name.clone(),
                message: format!("runtime memory fault on `{name}`: {msg}"),
                minimal_input: input.clone(),
                expected_rc: expected.get("rc").and_then(parse_i64_json),
                actual_rc: None,
                memory_diff: json!({ "runtime_error": msg }),
                violating_write: None,
            }))?;

    let exp_rc = expected.get("rc").and_then(parse_i64_json).unwrap_or(0);
    let outcome = expected
        .get("outcome")
        .and_then(Value::as_str)
        .unwrap_or("");
    let zero_mutation = matches!(
        outcome,
        "bad_qsize"
            | "bad_op"
            | "submit_bad_cmd"
            | "submit_full"
            | "sq_full"
            | "poll_stale_cqe"
            | "poll_no_cqe"
    );

    if zero_mutation {
        if let Some(first) = writes.first() {
            let bname = param_names
                .get(&first.buf_idx)
                .cloned()
                .unwrap_or_else(|| format!("buf{}", first.buf_idx));
            return Err(Box::new(VectorFailure {
                category: DiagnosticCategory::WriteFootprintLeak,
                error_code: "E_SYNTH_WRITE_FOOTPRINT_LEAK",
                vector_name: name.clone(),
                message: format!(
                    "zero-mutation path `{outcome}` on `{name}` executed write to `{bname}[{}..{})`",
                    first.offset,
                    first.offset + first.len
                ),
                minimal_input: input.clone(),
                expected_rc: Some(exp_rc),
                actual_rc: Some(actual_rc),
                memory_diff: json!({ "executed_writes": writes.len(), "outcome": outcome }),
                violating_write: Some(json!({
                    "buf_idx": first.buf_idx,
                    "buf_name": bname,
                    "offset": first.offset,
                    "len": first.len
                })),
            }));
        }
    }

    if actual_rc != exp_rc {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!("NVMe rc mismatch on `{name}`: expected {exp_rc}, actual {actual_rc}"),
            minimal_input: input.clone(),
            expected_rc: Some(exp_rc),
            actual_rc: Some(actual_rc),
            memory_diff: json!({ "outcome": outcome }),
            violating_write: None,
        }));
    }

    if let Some(st) = expected.get("state") {
        let nv = mem.bufs[0].as_deref().unwrap_or(&[]);
        for (field, off) in [
            ("sq_tail", 8usize),
            ("cq_head", 16),
            ("cq_phase", 24),
            ("submitted", 40),
            ("completed", 48),
        ] {
            if let Some(ev) = st.get(field).and_then(parse_u64_json) {
                let av = read_u64_le_slice(nv, off);
                if av != ev {
                    return Err(Box::new(VectorFailure {
                        category: DiagnosticCategory::BehavioralMismatch,
                        error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                        vector_name: name.clone(),
                        message: format!(
                            "NVMe header `{field}` mismatch on `{name}`: expected {ev}, actual {av}"
                        ),
                        minimal_input: input.clone(),
                        expected_rc: Some(exp_rc),
                        actual_rc: Some(actual_rc),
                        memory_diff: json!({ "field": field, "offset": off, "expected": ev.to_string(), "actual": av.to_string() }),
                        violating_write: None,
                    }));
                }
            }
        }
        if let Some(sqe) = st.get("sqe").and_then(Value::as_object) {
            let slot = sqe.get("slot").and_then(parse_u64_json).unwrap_or(0) as usize;
            let sb = 64 + (slot & 15) * 64;
            if let Some(ev) = sqe.get("cdw0").and_then(parse_u64_json) {
                let av = u64::from(read_u32_le_slice(nv, sb));
                if av != ev {
                    return Err(Box::new(VectorFailure {
                        category: DiagnosticCategory::BehavioralMismatch,
                        error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                        vector_name: name.clone(),
                        message: format!(
                            "NVMe SQE[{slot}].cdw0 mismatch on `{name}`: expected {ev}, actual {av}"
                        ),
                        minimal_input: input.clone(),
                        expected_rc: Some(exp_rc),
                        actual_rc: Some(actual_rc),
                        memory_diff: json!({ "sqe_slot": slot, "field": "cdw0", "expected": ev, "actual": av }),
                        violating_write: None,
                    }));
                }
            }
            if let Some(ev) = sqe.get("slba").and_then(parse_u64_json) {
                let av = read_u64_le_slice(nv, sb + 40);
                if av != ev {
                    return Err(Box::new(VectorFailure {
                        category: DiagnosticCategory::BehavioralMismatch,
                        error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                        vector_name: name.clone(),
                        message: format!(
                            "NVMe SQE[{slot}].slba mismatch on `{name}`: expected {ev}, actual {av}"
                        ),
                        minimal_input: input.clone(),
                        expected_rc: Some(exp_rc),
                        actual_rc: Some(actual_rc),
                        memory_diff: json!({ "sqe_slot": slot, "field": "slba", "expected": ev, "actual": av }),
                        violating_write: None,
                    }));
                }
            }
        }
    }
    Ok(())
}

fn check_rfc8439_aead_vector(
    prog: &StoreWorldSsaProgram,
    vec_val: &Value,
    canary: u8,
) -> Result<(), Box<VectorFailure>> {
    let name = vec_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("rfc8439_vector")
        .to_string();
    let input = vec_val.get("input").unwrap_or(&Value::Null);
    let expected = vec_val.get("expected").unwrap_or(&Value::Null);

    let key = decode_hex_bytes(input.get("key_hex").and_then(Value::as_str).unwrap_or(""))
        .unwrap_or_default();
    let nonce = decode_hex_bytes(input.get("nonce_hex").and_then(Value::as_str).unwrap_or(""))
        .unwrap_or_default();
    let aad = decode_hex_bytes(input.get("aad_hex").and_then(Value::as_str).unwrap_or(""))
        .unwrap_or_default();
    let msg = decode_hex_bytes(input.get("msg_hex").and_then(Value::as_str).unwrap_or(""))
        .unwrap_or_default();
    let op = input.get("op").and_then(parse_u64_json).unwrap_or(1);
    let aad_len = input
        .get("override_aad_len")
        .and_then(parse_u64_json)
        .unwrap_or(aad.len() as u64);
    let msg_len = input
        .get("override_msg_len")
        .and_then(parse_u64_json)
        .unwrap_or(msg.len() as u64);

    let mut ctx = vec![canary; 512];
    let mut io = vec![canary; 2048];
    let klen = key.len().min(32);
    ctx[..klen].copy_from_slice(&key[..klen]);
    let nlen = nonce.len().min(12);
    ctx[32..32 + nlen].copy_from_slice(&nonce[..nlen]);
    write_u32_le(&mut ctx, 44, aad_len as u32);
    if let Some(tag_hex) = input.get("tag_hex").and_then(Value::as_str) {
        if let Ok(tag) = decode_hex_bytes(tag_hex) {
            let tlen = tag.len().min(16);
            ctx[48..48 + tlen].copy_from_slice(&tag[..tlen]);
        }
    }
    let alen = aad.len().min(256);
    io[..alen].copy_from_slice(&aad[..alen]);
    let mlen = msg.len().min(896);
    io[256..256 + mlen].copy_from_slice(&msg[..mlen]);

    let mut mem = GenericEvalBuffers {
        bufs: vec![Some(ctx), Some(io), None, None],
    };
    let (actual_rc, _writes) = run_generic_prog(
        prog,
        [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], op, msg_len],
        &mut mem,
    )
    .map_err(|msg| Box::new(VectorFailure {
        category: DiagnosticCategory::IntervalOob,
        error_code: "E_SYNTH_INTERVAL_OOB",
        vector_name: name.clone(),
        message: format!("runtime memory fault on `{name}`: {msg}"),
        minimal_input: input.clone(),
        expected_rc: expected.get("rc").and_then(parse_i64_json),
        actual_rc: None,
        memory_diff: json!({ "runtime_error": msg }),
        violating_write: None,
    }))?;

    let exp_rc = expected.get("rc").and_then(parse_i64_json).unwrap_or(0);
    if actual_rc != exp_rc {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!(
                "RFC 8439 AEAD rc mismatch on `{name}`: expected {exp_rc}, actual {actual_rc}"
            ),
            minimal_input: input.clone(),
            expected_rc: Some(exp_rc),
            actual_rc: Some(actual_rc),
            memory_diff: json!({}),
            violating_write: None,
        }));
    }

    if let Some(exp_out_hex) = expected.get("out_hex").and_then(Value::as_str) {
        if !exp_out_hex.is_empty() {
            if let Ok(exp_out) = decode_hex_bytes(exp_out_hex) {
                let io_out = mem.bufs[1].as_deref().unwrap_or(&[]);
                let act_out = &io_out[1152..1152 + exp_out.len()];
                if act_out != exp_out.as_slice() {
                    let (cnt, sample) = diff_slice(&exp_out, act_out, 16);
                    return Err(Box::new(VectorFailure {
                        category: DiagnosticCategory::BehavioralMismatch,
                        error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                        vector_name: name.clone(),
                        message: format!(
                            "RFC 8439 AEAD output bytes mismatch on `{name}` ({cnt} bytes differ)"
                        ),
                        minimal_input: input.clone(),
                        expected_rc: Some(exp_rc),
                        actual_rc: Some(actual_rc),
                        memory_diff: json!({ "buffer": "io[1152..]", "changed_count": cnt, "diff_sample": sample }),
                        violating_write: None,
                    }));
                }
            }
        }
    }
    if op == 1 && exp_rc == 0 {
        if let Some(exp_tag_hex) = expected.get("tag_hex").and_then(Value::as_str) {
            if let Ok(exp_tag) = decode_hex_bytes(exp_tag_hex) {
                let ctx_out = mem.bufs[0].as_deref().unwrap_or(&[]);
                let act_tag = &ctx_out[48..48 + exp_tag.len().min(16)];
                if act_tag != exp_tag.as_slice() {
                    let (cnt, sample) = diff_slice(&exp_tag, act_tag, 16);
                    return Err(Box::new(VectorFailure {
                        category: DiagnosticCategory::BehavioralMismatch,
                        error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                        vector_name: name.clone(),
                        message: format!(
                            "RFC 8439 AEAD tag mismatch on `{name}` ({cnt} bytes differ)"
                        ),
                        minimal_input: input.clone(),
                        expected_rc: Some(exp_rc),
                        actual_rc: Some(actual_rc),
                        memory_diff: json!({ "buffer": "ctx[48..64)", "changed_count": cnt, "diff_sample": sample }),
                        violating_write: None,
                    }));
                }
            }
        }
    }
    Ok(())
}

fn check_pqc_lms_vector(
    prog: &StoreWorldSsaProgram,
    dossier: &VerifiedDossier,
    vec_val: &Value,
    param_names: &BTreeMap<usize, String>,
    canary: u8,
) -> Result<(), Box<VectorFailure>> {
    let name = vec_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("lms_vector")
        .to_string();
    let input = vec_val.get("input").unwrap_or(&Value::Null);
    let expected = vec_val.get("expected").unwrap_or(&Value::Null);

    let pub_bytes = decode_hex_bytes(input.get("pub_hex").and_then(Value::as_str).unwrap_or(""))
        .unwrap_or_default();
    let sig_bytes = decode_hex_bytes(input.get("sig_hex").and_then(Value::as_str).unwrap_or(""))
        .unwrap_or_default();
    let msg_bytes = decode_hex_bytes(input.get("msg_hex").and_then(Value::as_str).unwrap_or(""))
        .unwrap_or_default();
    let op = input.get("op").and_then(parse_u64_json).unwrap_or(1);
    let msg_len = input
        .get("override_len")
        .and_then(parse_u64_json)
        .unwrap_or(msg_bytes.len() as u64);

    let ctx = vec![canary; 4096];
    let mut io = vec![canary; 4096];
    let plen = pub_bytes.len().min(56);
    io[..plen].copy_from_slice(&pub_bytes[..plen]);
    let slen = sig_bytes.len().min(1292);
    io[64..64 + slen].copy_from_slice(&sig_bytes[..slen]);
    let mlen = msg_bytes.len().min(1024);
    io[1536..1536 + mlen].copy_from_slice(&msg_bytes[..mlen]);

    let mut mem = GenericEvalBuffers {
        bufs: vec![Some(ctx), Some(io), None, None],
    };
    let (actual_rc, writes) = run_generic_prog(
        prog,
        [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], op, msg_len],
        &mut mem,
    )
    .map_err(|msg| Box::new(VectorFailure {
        category: DiagnosticCategory::IntervalOob,
        error_code: "E_SYNTH_INTERVAL_OOB",
        vector_name: name.clone(),
        message: format!("runtime memory fault on `{name}`: {msg}"),
        minimal_input: input.clone(),
        expected_rc: expected.get("rc").and_then(parse_i64_json),
        actual_rc: None,
        memory_diff: json!({ "runtime_error": msg }),
        violating_write: None,
    }))?;

    if let Some((w, ro, bname)) =
        check_writes_against_ro_regions(&writes, &dossier.read_only_regions, param_names)
    {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::WriteFootprintLeak,
            error_code: "E_SYNTH_WRITE_FOOTPRINT_LEAK",
            vector_name: name.clone(),
            message: format!(
                "LMS vector `{name}` mutated read-only `{bname}[{}..{})` at offset {} (len {})",
                ro.start, ro.end, w.offset, w.len
            ),
            minimal_input: input.clone(),
            expected_rc: expected.get("rc").and_then(parse_i64_json),
            actual_rc: Some(actual_rc),
            memory_diff: json!({ "executed_writes": writes.len() }),
            violating_write: Some(json!({
                "buf_idx": w.buf_idx,
                "buf_name": bname,
                "offset": w.offset,
                "len": w.len
            })),
        }));
    }

    let exp_rc = expected.get("rc").and_then(parse_i64_json).unwrap_or(0);
    if actual_rc != exp_rc {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!("LMS verify rc mismatch on `{name}`: expected {exp_rc}, actual {actual_rc}"),
            minimal_input: input.clone(),
            expected_rc: Some(exp_rc),
            actual_rc: Some(actual_rc),
            memory_diff: json!({}),
            violating_write: None,
        }));
    }
    Ok(())
}

fn check_pqc_mldsa87_verify_gate_vector(
    prog: &StoreWorldSsaProgram,
    vec_val: &Value,
    param_names: &BTreeMap<usize, String>,
    canary: u8,
) -> Result<(), Box<VectorFailure>> {
    let name = vec_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("mldsa87_vector")
        .to_string();
    let input = vec_val.get("input").unwrap_or(&Value::Null);
    let expected = vec_val.get("expected").unwrap_or(&Value::Null);

    let c1 = decode_hex_bytes(input.get("ctilde_hex").and_then(Value::as_str).unwrap_or(""))
        .unwrap_or_default();
    let c2 = decode_hex_bytes(
        input
            .get("ctilde_prime_hex")
            .and_then(Value::as_str)
            .unwrap_or(""),
    )
    .unwrap_or_default();
    let z_norm = input.get("z_norm").and_then(parse_u64_json).unwrap_or(0);
    let hint_cnt = input.get("hint_cnt").and_then(parse_u64_json).unwrap_or(0);

    let mut ctilde = vec![canary; 128];
    let out = vec![canary; 64];
    let c1_len = c1.len().min(64);
    ctilde[..c1_len].copy_from_slice(&c1[..c1_len]);
    let c2_len = c2.len().min(64);
    ctilde[64..64 + c2_len].copy_from_slice(&c2[..c2_len]);

    let mut mem = GenericEvalBuffers {
        bufs: vec![Some(ctilde), Some(out), None, None],
    };
    let (actual_rc, writes) = run_generic_prog(
        prog,
        [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], z_norm, hint_cnt],
        &mut mem,
    )
    .map_err(|msg| Box::new(VectorFailure {
        category: DiagnosticCategory::IntervalOob,
        error_code: "E_SYNTH_INTERVAL_OOB",
        vector_name: name.clone(),
        message: format!("runtime memory fault on `{name}`: {msg}"),
        minimal_input: input.clone(),
        expected_rc: expected.get("rc").and_then(parse_i64_json),
        actual_rc: None,
        memory_diff: json!({ "runtime_error": msg }),
        violating_write: None,
    }))?;

    if let Some(w) = writes.iter().find(|w| w.buf_idx == 0) {
        let bname = param_names
            .get(&0)
            .cloned()
            .unwrap_or_else(|| "ctilde".to_string());
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::WriteFootprintLeak,
            error_code: "E_SYNTH_WRITE_FOOTPRINT_LEAK",
            vector_name: name.clone(),
            message: format!(
                "ML-DSA-87 verify gate `{name}` mutated input `{bname}[{}..{})`",
                w.offset,
                w.offset + w.len
            ),
            minimal_input: input.clone(),
            expected_rc: expected.get("rc").and_then(parse_i64_json),
            actual_rc: Some(actual_rc),
            memory_diff: json!({ "executed_writes": writes.len() }),
            violating_write: Some(json!({ "buf_idx": 0, "buf_name": bname, "offset": w.offset, "len": w.len })),
        }));
    }

    let exp_rc = expected.get("rc").and_then(parse_i64_json).unwrap_or(0);
    let exp_flag = expected.get("flag").and_then(parse_u64_json).unwrap_or(0);
    let act_flag = read_u64_le_slice(mem.bufs[1].as_deref().unwrap_or(&[0; 8]), 0);
    if actual_rc != exp_rc || act_flag != exp_flag {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!(
                "ML-DSA-87 verify gate mismatch on `{name}`: expected (rc={exp_rc}, flag={exp_flag}), actual (rc={actual_rc}, flag={act_flag})"
            ),
            minimal_input: input.clone(),
            expected_rc: Some(exp_rc),
            actual_rc: Some(actual_rc),
            memory_diff: json!({ "expected_flag": exp_flag, "actual_flag": act_flag }),
            violating_write: None,
        }));
    }
    Ok(())
}

fn check_pqc_mlkem1024_ntt_vector(
    prog: &StoreWorldSsaProgram,
    vec_val: &Value,
    canary: u8,
) -> Result<(), Box<VectorFailure>> {
    let name = vec_val
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("mlkem_ntt_vector")
        .to_string();
    let input = vec_val.get("input").unwrap_or(&Value::Null);
    let expected = vec_val.get("expected").unwrap_or(&Value::Null);

    let a = input
        .get("a")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    let b = input
        .get("b")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    let exp_poly = expected
        .get("poly")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();

    let ctx = vec![canary; 1024];
    let mut io = vec![canary; 2048];
    for i in 0..256usize {
        let av = a.get(i).and_then(parse_u64_json).unwrap_or(0) as u16;
        write_u16_le(&mut io, i * 2, av);
    }
    let mut mem = GenericEvalBuffers {
        bufs: vec![Some(ctx), Some(io), None, None],
    };

    // 1. Forward NTT(a) in-place at io[0..512)
    let (rc1, _) =
        run_generic_prog(prog, [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], 1, 0], &mut mem)
            .map_err(|msg| Box::new(VectorFailure {
                category: DiagnosticCategory::IntervalOob,
                error_code: "E_SYNTH_INTERVAL_OOB",
                vector_name: name.clone(),
                message: format!("ML-KEM NTT(a) runtime fault on `{name}`: {msg}"),
                minimal_input: json!({ "step": "ntt_a", "vector": name }),
                expected_rc: Some(0),
                actual_rc: None,
                memory_diff: json!({ "runtime_error": msg }),
                violating_write: None,
            }))?;
    if rc1 != 0 {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!("ML-KEM NTT(a) rc={rc1} != 0 on `{name}`"),
            minimal_input: json!({ "step": "ntt_a" }),
            expected_rc: Some(0),
            actual_rc: Some(rc1),
            memory_diff: json!({}),
            violating_write: None,
        }));
    }
    let ntt_a = mem.bufs[1].as_deref().unwrap_or(&[])[..512].to_vec();

    // 2. Forward NTT(b) in-place at io[0..512)
    if let Some(io_buf) = mem.bufs[1].as_mut() {
        for i in 0..256usize {
            let bv = b.get(i).and_then(parse_u64_json).unwrap_or(0) as u16;
            write_u16_le(io_buf, i * 2, bv);
        }
    }
    let (rc2, _) =
        run_generic_prog(prog, [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], 1, 0], &mut mem)
            .map_err(|msg| Box::new(VectorFailure {
                category: DiagnosticCategory::IntervalOob,
                error_code: "E_SYNTH_INTERVAL_OOB",
                vector_name: name.clone(),
                message: format!("ML-KEM NTT(b) runtime fault on `{name}`: {msg}"),
                minimal_input: json!({ "step": "ntt_b", "vector": name }),
                expected_rc: Some(0),
                actual_rc: None,
                memory_diff: json!({ "runtime_error": msg }),
                violating_write: None,
            }))?;
    if rc2 != 0 {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!("ML-KEM NTT(b) rc={rc2} != 0 on `{name}`"),
            minimal_input: json!({ "step": "ntt_b" }),
            expected_rc: Some(0),
            actual_rc: Some(rc2),
            memory_diff: json!({}),
            violating_write: None,
        }));
    }
    let ntt_b = mem.bufs[1].as_deref().unwrap_or(&[])[..512].to_vec();

    // 3. MultiplyNTTs(ntt_a, ntt_b) -> io[1024..1536)
    if let Some(io_buf) = mem.bufs[1].as_mut() {
        io_buf[..512].copy_from_slice(&ntt_a);
        io_buf[512..1024].copy_from_slice(&ntt_b);
    }
    let (rc3, _) =
        run_generic_prog(prog, [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], 3, 0], &mut mem)
            .map_err(|msg| Box::new(VectorFailure {
                category: DiagnosticCategory::IntervalOob,
                error_code: "E_SYNTH_INTERVAL_OOB",
                vector_name: name.clone(),
                message: format!("ML-KEM MultiplyNTTs runtime fault on `{name}`: {msg}"),
                minimal_input: json!({ "step": "mul_ntt", "vector": name }),
                expected_rc: Some(0),
                actual_rc: None,
                memory_diff: json!({ "runtime_error": msg }),
                violating_write: None,
            }))?;
    if rc3 != 0 {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!("ML-KEM MultiplyNTTs rc={rc3} != 0 on `{name}`"),
            minimal_input: json!({ "step": "mul_ntt" }),
            expected_rc: Some(0),
            actual_rc: Some(rc3),
            memory_diff: json!({}),
            violating_write: None,
        }));
    }

    // 4. Inverse NTT of product copied into io[0..512)
    let prod = mem.bufs[1].as_deref().unwrap_or(&[])[1024..1536].to_vec();
    if let Some(io_buf) = mem.bufs[1].as_mut() {
        io_buf[..512].copy_from_slice(&prod);
    }
    let (rc4, _) =
        run_generic_prog(prog, [GENERIC_BUF_BASES[0], GENERIC_BUF_BASES[1], 2, 0], &mut mem)
            .map_err(|msg| Box::new(VectorFailure {
                category: DiagnosticCategory::IntervalOob,
                error_code: "E_SYNTH_INTERVAL_OOB",
                vector_name: name.clone(),
                message: format!("ML-KEM INTT runtime fault on `{name}`: {msg}"),
                minimal_input: json!({ "step": "intt", "vector": name }),
                expected_rc: Some(0),
                actual_rc: None,
                memory_diff: json!({ "runtime_error": msg }),
                violating_write: None,
            }))?;
    if rc4 != 0 {
        return Err(Box::new(VectorFailure {
            category: DiagnosticCategory::BehavioralMismatch,
            error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
            vector_name: name.clone(),
            message: format!("ML-KEM INTT rc={rc4} != 0 on `{name}`"),
            minimal_input: json!({ "step": "intt" }),
            expected_rc: Some(0),
            actual_rc: Some(rc4),
            memory_diff: json!({}),
            violating_write: None,
        }));
    }

    let io_out = mem.bufs[1].as_deref().unwrap_or(&[]);
    for i in 0..256usize {
        let ev = exp_poly.get(i).and_then(parse_u64_json).unwrap_or(0) as u16;
        let av = read_u16_le(io_out, i * 2);
        if av != ev {
            return Err(Box::new(VectorFailure {
                category: DiagnosticCategory::BehavioralMismatch,
                error_code: "E_SYNTH_BEHAVIORAL_MISMATCH",
                vector_name: name.clone(),
                message: format!(
                    "ML-KEM NTT mul polynomial mismatch at coeff[{i}] on `{name}`: expected {ev}, actual {av}"
                ),
                minimal_input: json!({ "coeff_index": i, "vector": name }),
                expected_rc: Some(0),
                actual_rc: Some(0),
                memory_diff: json!({ "coeff_index": i, "expected": ev, "actual": av }),
                violating_write: None,
            }));
        }
    }
    Ok(())
}

type VectorRunner<'a> = &'a dyn Fn(&Value, u8) -> Result<(), Box<VectorFailure>>;

/// Deterministic delta-shrinking for generic vector failures: simplifies `canary_fill` -> 0
/// and shrinks scalar input fields when the vector stays failing.
fn shrink_generic_vector_failure(
    prog: &StoreWorldSsaProgram,
    dossier: &VerifiedDossier,
    vec_val: &Value,
    param_names: &BTreeMap<usize, String>,
    initial: Box<VectorFailure>,
    run_one: VectorRunner<'_>,
) -> Box<VectorFailure> {
    let mut best_vec = vec_val.clone();
    let mut best_fail = initial;
    let mut best_canary = 0xA5u8;

    // 1. Try simplifying canary fill to 0 first
    if let Err(f) = run_one(&best_vec, 0) {
        best_canary = 0;
        best_fail = f;
    }

    // 2. For declarative memory-state vectors, try shrinking scalar args toward 0
    if best_vec
        .pointer("/input/args")
        .and_then(Value::as_array)
        .is_some()
    {
        for idx in 0..4usize {
            let cur = best_vec
                .pointer(&format!("/input/args/{idx}"))
                .and_then(parse_u64_json);
            if let Some(v) = cur.filter(|&x| x > 0) {
                for cand in shrink_u64_candidates(v, &[0, 1]) {
                    let mut probe = best_vec.clone();
                    if let Some(arr) = probe
                        .get_mut("input")
                        .and_then(Value::as_object_mut)
                        .and_then(|o| o.get_mut("args"))
                        .and_then(Value::as_array_mut)
                    {
                        if idx < arr.len() {
                            arr[idx] = json!(cand);
                            if let Err(f) = check_declarative_memory_vector(
                                prog,
                                dossier,
                                &probe,
                                param_names,
                                Some(best_canary),
                            ) {
                                best_vec = probe;
                                best_fail = f;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    best_fail
}

fn check_candidate_against_dossier(
    ssa_src: &str,
    dossier_path: &Path,
) -> GenericSynthOutcome {
    let start = Instant::now();
    let elapsed_ms = || start.elapsed().as_millis() as u64;

    // 1. Independently load & cryptographically verify the 4-layer frozen dossier
    let dossier = match load_and_verify_dossier(dossier_path) {
        Ok(d) => d,
        Err((code, msg, hint)) => {
            return GenericSynthOutcome::Fail(Box::new(GenericSynthFailReport {
                schema: SYNTH_CHECK_GENERIC_SCHEMA.to_string(),
                passed: false,
                trust_role: SYNTH_TRUST_ROLE.to_string(),
                stage: "dossier".to_string(),
                category: DiagnosticCategory::DossierIntegrity,
                error_code: code,
                error: msg,
                dossier_blake3: None,
                spec_id: None,
                contract_id: None,
                abi_id: None,
                canonical_ssa_blake3: None,
                portable_prog_blake3: None,
                repair_hint: hint,
                elapsed_ms: elapsed_ms(),
            }));
        }
    };

    let make_fail = |stage: &str,
                     category: DiagnosticCategory,
                     error_code: String,
                     error: String,
                     ssa_b3: Option<String>,
                     portable_b3: Option<String>,
                     repair_hint: Value| {
        GenericSynthOutcome::Fail(Box::new(GenericSynthFailReport {
            schema: SYNTH_CHECK_GENERIC_SCHEMA.to_string(),
            passed: false,
            trust_role: SYNTH_TRUST_ROLE.to_string(),
            stage: stage.to_string(),
            category,
            error_code,
            error,
            dossier_blake3: Some(dossier.dossier_blake3.clone()),
            spec_id: Some(dossier.spec_id.clone()),
            contract_id: Some(dossier.contract_id.clone()),
            abi_id: Some(dossier.abi_id.clone()),
            canonical_ssa_blake3: ssa_b3,
            portable_prog_blake3: portable_b3,
            repair_hint,
            elapsed_ms: elapsed_ms(),
        }))
    };

    // 2. Parse candidate `.nssa` (checks syntax, nesting, and definite assignment `E_SW_UNINIT_VAR`)
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = match parse_store_world_ssa(ssa_src, &reg) {
        Ok(p) => p,
        Err(e) => {
            let (stage, category, suggestion) = if e.code == "E_SW_UNINIT_VAR" {
                (
                    "def_init",
                    DiagnosticCategory::DefInit,
                    "Initialize every `let mut` / SSA variable on all control-flow paths (including before `for` loops and in both `if`/`else` arms) before reading it.",
                )
            } else {
                (
                    "parse",
                    DiagnosticCategory::Parse,
                    "Fix StoreWorld `.nssa` syntax, `@pre` declarations, or unreachable code after `ret`.",
                )
            };
            return make_fail(
                stage,
                category,
                e.code,
                e.message.clone(),
                None,
                None,
                json!({
                    "suggestion": suggestion,
                    "parser_detail": e.message
                }),
            );
        }
    };

    let canonical_ssa_b3 = prog.ssa_blake3().to_string();
    let portable_prog_b3 = match compute_portable_store_world_prog_blake3(&prog) {
        Ok(h) => {
            let mut s = String::with_capacity(64);
            for b in h {
                use std::fmt::Write as _;
                let _ = write!(&mut s, "{b:02x}");
            }
            s
        }
        Err(e) => {
            return make_fail(
                "parse",
                DiagnosticCategory::Parse,
                e.code,
                e.message,
                Some(canonical_ssa_b3),
                None,
                json!({ "suggestion": "Ensure valid portable StoreWorld AST structure." }),
            );
        }
    };

    // Detect whether candidate targets the `nvme_state` leaf subarena of `r5-composed-auth-nvme`
    let pre = prog.entry_pre();
    let is_composed_nvme_leaf = dossier.spec_sem_id == "noble-composed-auth-nvme-behavioral-sem/v1"
        && dossier.nvme_subarena_bytes == Some(4096)
        && pre.writable_const.contains(&(0, 4096))
        && pre.writable_const.contains(&(1, 128));

    // Check arity against dossier contract
    let expected_arity = if dossier.params.is_empty() {
        4
    } else {
        dossier.params.len()
    };
    if prog.arity() != expected_arity {
        return make_fail(
            "parse",
            DiagnosticCategory::Parse,
            "E_SYNTH_ARITY".to_string(),
            format!(
                "candidate arity {} != dossier required arity {expected_arity}",
                prog.arity()
            ),
            Some(canonical_ssa_b3),
            Some(portable_prog_b3),
            json!({
                "inferred_arity": prog.arity(),
                "required_arity": expected_arity,
                "suggestion": format!("Declare exactly {expected_arity} function parameters matching the dossier contract.")
            }),
        );
    }

    // Check `@pre` buffer extents against dossier params
    let mut param_names: BTreeMap<usize, String> = BTreeMap::new();
    for p in &dossier.params {
        param_names.insert(p.index, p.name.clone());
    }
    if is_composed_nvme_leaf {
        param_names.insert(0, "nvme".to_string());
    }

    if !is_composed_nvme_leaf && !dossier.params.is_empty() {
        for p in &dossier.params {
            if !p.is_buffer || p.min_bytes == 0 {
                continue;
            }
            let declared_wr = pre
                .writable_const
                .iter()
                .find(|&&(idx, _)| idx == p.index)
                .map(|&(_, len)| len);
            let declared_ro = pre
                .readable_const
                .iter()
                .find(|&&(idx, _)| idx == p.index)
                .map(|&(_, len)| len);
            let declared_len = match p.access {
                ParamAccessMode::ReadOnly => declared_wr.or(declared_ro),
                ParamAccessMode::Writable => declared_wr,
            };
            let ok = declared_len.is_some_and(|len| len >= p.min_bytes as u64);
            if !ok {
                return make_fail(
                    "interval_oob",
                    DiagnosticCategory::IntervalOob,
                    "E_SYNTH_PRECONDITIONS".to_string(),
                    format!(
                        "parameter {} (`{}`) requires `@pre writable_const {} {}` (or readable_const if read-only), got writable={:?}, readable={:?}",
                        p.index, p.name, p.index, p.min_bytes, pre.writable_const, pre.readable_const
                    ),
                    Some(canonical_ssa_b3),
                    Some(portable_prog_b3),
                    json!({
                        "param_index": p.index,
                        "param_name": p.name,
                        "required_min_bytes": p.min_bytes,
                        "declared_bytes": declared_len,
                        "suggestion": format!("Add `@pre writable_const {} {}` above the function header.", p.index, p.min_bytes)
                    }),
                );
            }
        }
    }

    // 3. Static interval safety pre-check (catches OOB/unmasked offsets in < 1 ms before Lean!)
    if let Err(oob) = check_static_interval_bounds(&prog, &param_names) {
        return make_fail(
            "interval_oob",
            DiagnosticCategory::IntervalOob,
            "E_SYNTH_INTERVAL_OOB".to_string(),
            oob.reason.clone(),
            Some(canonical_ssa_b3),
            Some(portable_prog_b3),
            json!({
                "op": oob.op,
                "buffer_param_index": oob.buffer_param_index,
                "buffer_name": oob.buffer_name,
                "base_const_offset": oob.base_const_offset,
                "access_width_bytes": oob.access_width_bytes,
                "inferred_idx_lo": oob.inferred_idx_lo,
                "inferred_idx_hi": oob.inferred_idx_hi,
                "required_max_end_offset": oob.required_max_end_offset,
                "inferred_max_end_offset": oob.inferred_max_end_offset,
                "suggestion": "Mask dynamic indices with `i64.and %idx, <mask>` or guard with `i64.ult`/`i64.ule` so `base_off + idx_hi + width <= buffer_len`."
            }),
        );
    }

    // 4. Compile via `compile_store_world_ssa_to_linked_elf` and enforce ABI code-size & stack budgets
    let compiled = match compile_store_world_ssa_to_linked_elf(ssa_src, None) {
        Ok(art) => art,
        Err(e) => {
            return make_fail(
                "compile",
                DiagnosticCategory::CodeSize,
                e.code,
                e.message.clone(),
                Some(canonical_ssa_b3),
                Some(portable_prog_b3),
                json!({ "compiler_detail": e.message }),
            );
        }
    };

    let compiled_bytes_len = compiled.linked_text_bytes.len();
    let effective_max_code = if is_composed_nvme_leaf {
        MAX_CANDIDATE_CODE_BYTES.min(dossier.max_code_bytes)
    } else {
        dossier.max_code_bytes
    };
    if compiled_bytes_len == 0 || compiled_bytes_len > effective_max_code {
        return make_fail(
            "code_size",
            DiagnosticCategory::CodeSize,
            "E_SYNTH_CODE_SIZE".to_string(),
            format!(
                "compiled code size {compiled_bytes_len} B exceeds dossier max_code_bytes {effective_max_code} B"
            ),
            Some(canonical_ssa_b3),
            Some(portable_prog_b3),
            json!({
                "compiled_bytes_len": compiled_bytes_len,
                "max_code_bytes": effective_max_code,
                "excess_bytes": compiled_bytes_len.saturating_sub(effective_max_code),
                "suggestion": "Reduce statement count, hoist repeated constants, or fuse redundant branches."
            }),
        );
    }
    if compiled.linked_text_bytes.last() != Some(&0xC3) {
        return make_fail(
            "code_size",
            DiagnosticCategory::CodeSize,
            "E_SYNTH_MISSING_RET".to_string(),
            format!(
                "compiled text last byte is {:?}, required 0xC3 (ret)",
                compiled.linked_text_bytes.last()
            ),
            Some(canonical_ssa_b3),
            Some(portable_prog_b3),
            json!({ "required_last_byte": "0xC3" }),
        );
    }

    let static_stack_bytes = compiled.static_stack_bound_bytes;
    let effective_max_stack = if is_composed_nvme_leaf {
        MAX_CANDIDATE_STACK_BYTES.min(dossier.max_stack_bytes)
    } else {
        dossier.max_stack_bytes
    };
    if static_stack_bytes > effective_max_stack {
        return make_fail(
            "stack_budget",
            DiagnosticCategory::StackBudget,
            "E_SYNTH_STACK_BUDGET".to_string(),
            format!(
                "static_stack_bytes ({static_stack_bytes} B) exceeds dossier ABI max_stack_bytes ({effective_max_stack} B)"
            ),
            Some(canonical_ssa_b3),
            Some(portable_prog_b3),
            json!({
                "inferred_stack_bytes": static_stack_bytes,
                "required_max_stack_bytes": effective_max_stack,
                "excess_bytes": static_stack_bytes.saturating_sub(effective_max_stack),
                "num_slots": prog.num_slots(),
                "frame_bytes": compiled.frame_bytes,
                "suggestion": format!(
                    "Reuse `let mut` slots or hoist shared constants to eliminate at least {} SSA slot(s) (8 B/slot).",
                    static_stack_bytes
                        .saturating_sub(effective_max_stack)
                        .div_ceil(8)
                )
            }),
        );
    }

    // 5. Behavioral & Write-Footprint Evaluation against Dossier Oracle Vectors
    let mut vectors_checked = 0usize;
    let has_declarative_vectors = dossier
        .oracle_vectors
        .iter()
        .any(|v| v.pointer("/input/buffers").is_some());

    for vec_val in &dossier.oracle_vectors {
        if has_declarative_vectors && vec_val.pointer("/input/buffers").is_some() {
            vectors_checked += 1;
            let runner = |v: &Value, c: u8| {
                check_declarative_memory_vector(&prog, &dossier, v, &param_names, Some(c))
            };
            if let Err(first_fail) = runner(vec_val, 0xA5) {
                let shrunk = shrink_generic_vector_failure(
                    &prog,
                    &dossier,
                    vec_val,
                    &param_names,
                    first_fail,
                    &runner,
                );
                let stage = if shrunk.category == DiagnosticCategory::WriteFootprintLeak {
                    "write_footprint"
                } else {
                    "behavioral"
                };
                return make_fail(
                    stage,
                    shrunk.category,
                    shrunk.error_code.to_string(),
                    shrunk.message,
                    Some(canonical_ssa_b3),
                    Some(portable_prog_b3),
                    json!({
                        "violated_vector": shrunk.vector_name,
                        "minimal_input": shrunk.minimal_input,
                        "expected_rc": shrunk.expected_rc,
                        "actual_rc": shrunk.actual_rc,
                        "memory_diff": shrunk.memory_diff,
                        "violating_write": shrunk.violating_write
                    }),
                );
            }
            continue;
        }

        let res: Option<Result<(), Box<VectorFailure>>> = match dossier.spec_sem_id.as_str() {
            "noble-mcp-egress-gatekeeper-sem/v1" => {
                vectors_checked += 1;
                let runner = |v: &Value, c: u8| {
                    check_mcp_egress_vector(&prog, &dossier, v, &param_names, c)
                };
                Some(runner(vec_val, 0xA5).map_err(|f| {
                    shrink_generic_vector_failure(&prog, &dossier, vec_val, &param_names, f, &runner)
                }))
            }
            "noble-gpu-compositor-behavioral-sem/v1" => {
                vectors_checked += 1;
                let runner = |v: &Value, c: u8| {
                    check_gpu_compositor_vector(&prog, v, &param_names, c)
                };
                Some(runner(vec_val, 0xA5).map_err(|f| {
                    shrink_generic_vector_failure(&prog, &dossier, vec_val, &param_names, f, &runner)
                }))
            }
            "noble-nvme-queue-behavioral-sem/v1" | "noble-nvme-queue-behavioral-sem/v2" => {
                vectors_checked += 1;
                let runner = |v: &Value, c: u8| {
                    check_nvme_v1_v2_vector(&prog, v, 64, false, &param_names, c)
                };
                Some(runner(vec_val, 0xA5).map_err(|f| {
                    shrink_generic_vector_failure(&prog, &dossier, vec_val, &param_names, f, &runner)
                }))
            }
            "noble-composed-auth-nvme-behavioral-sem/v1" if is_composed_nvme_leaf => {
                if vec_val
                    .pointer("/expected/queue_child_invoked")
                    .and_then(Value::as_bool)
                    == Some(true)
                {
                    vectors_checked += 1;
                    let runner = |v: &Value, c: u8| {
                        check_nvme_v1_v2_vector(&prog, v, 128, true, &param_names, c)
                    };
                    Some(runner(vec_val, 0xA5).map_err(|f| {
                        shrink_generic_vector_failure(
                            &prog,
                            &dossier,
                            vec_val,
                            &param_names,
                            f,
                            &runner,
                        )
                    }))
                } else {
                    None
                }
            }
            "noble-rfc8439-chacha20-poly1305-sem/v1" => {
                if vec_val.pointer("/input/kind").and_then(Value::as_str) == Some("aead") {
                    vectors_checked += 1;
                    let runner = |v: &Value, c: u8| check_rfc8439_aead_vector(&prog, v, c);
                    Some(runner(vec_val, 0xA5).map_err(|f| {
                        shrink_generic_vector_failure(
                            &prog,
                            &dossier,
                            vec_val,
                            &param_names,
                            f,
                            &runner,
                        )
                    }))
                } else {
                    None
                }
            }
            "noble-pqc-keccak-lms-cnsa2-sem/v1" | "noble-pqc-lms-cnsa2-sem/v1" => {
                if vec_val.pointer("/input/kind").and_then(Value::as_str) == Some("lms") {
                    vectors_checked += 1;
                    let runner = |v: &Value, c: u8| {
                        check_pqc_lms_vector(&prog, &dossier, v, &param_names, c)
                    };
                    Some(runner(vec_val, 0xA5).map_err(|f| {
                        shrink_generic_vector_failure(
                            &prog,
                            &dossier,
                            vec_val,
                            &param_names,
                            f,
                            &runner,
                        )
                    }))
                } else {
                    None
                }
            }
            "noble-pqc-mldsa87-cnsa2-sem/v1" => {
                if vec_val.pointer("/input/kind").and_then(Value::as_str) == Some("verify_gate") {
                    vectors_checked += 1;
                    let runner = |v: &Value, c: u8| {
                        check_pqc_mldsa87_verify_gate_vector(&prog, v, &param_names, c)
                    };
                    Some(runner(vec_val, 0xA5).map_err(|f| {
                        shrink_generic_vector_failure(
                            &prog,
                            &dossier,
                            vec_val,
                            &param_names,
                            f,
                            &runner,
                        )
                    }))
                } else {
                    None
                }
            }
            "noble-pqc-mlkem1024-cnsa2-sem/v1" => {
                if vec_val.pointer("/input/kind").and_then(Value::as_str) == Some("ntt_mul") {
                    vectors_checked += 1;
                    let runner = |v: &Value, c: u8| check_pqc_mlkem1024_ntt_vector(&prog, v, c);
                    Some(runner(vec_val, 0xA5).map_err(|f| {
                        shrink_generic_vector_failure(
                            &prog,
                            &dossier,
                            vec_val,
                            &param_names,
                            f,
                            &runner,
                        )
                    }))
                } else {
                    None
                }
            }
            _ => None,
        };

        if let Some(Err(fail)) = res {
            let stage = if fail.category == DiagnosticCategory::WriteFootprintLeak {
                "write_footprint"
            } else {
                "behavioral"
            };
            return make_fail(
                stage,
                fail.category,
                fail.error_code.to_string(),
                fail.message,
                Some(canonical_ssa_b3),
                Some(portable_prog_b3),
                json!({
                    "violated_vector": fail.vector_name,
                    "minimal_input": fail.minimal_input,
                    "expected_rc": fail.expected_rc,
                    "actual_rc": fail.actual_rc,
                    "memory_diff": fail.memory_diff,
                    "violating_write": fail.violating_write
                }),
            );
        }
    }

    let _ = (&dossier.title, dossier.frozen, &dossier.writable_regions);
    GenericSynthOutcome::Pass(Box::new(GenericSynthPassReport {
        schema: SYNTH_CHECK_GENERIC_SCHEMA.to_string(),
        passed: true,
        trust_role: SYNTH_TRUST_ROLE.to_string(),
        dossier_path: dossier.dossier_path,
        dossier_blake3: dossier.dossier_blake3,
        spec_id: dossier.spec_id,
        contract_id: dossier.contract_id,
        abi_id: dossier.abi_id,
        spec_sem_id: dossier.spec_sem_id,
        entry_symbol: dossier.entry_symbol,
        canonical_ssa_blake3: canonical_ssa_b3,
        portable_prog_blake3: portable_prog_b3,
        compiled_bytes_len,
        max_code_bytes: effective_max_code,
        static_stack_bytes,
        max_stack_bytes: effective_max_stack,
        vectors_checked,
        elapsed_ms: elapsed_ms(),
    }))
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
                "error": "usage: noble-synth-check --ssa <PATH.nssa> [--dossier <DOSSIER.json>] [--json] [--cases 10000] [--cap-arena-ssa <PATH.nssa>]"
            })
        );
        return 2;
    };

    let dossier_path = match arg_val(args, "--dossier") {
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

    // Accept `--json` and `--dossier` explicitly while rejecting unknown flags fail-closed.
    let mut i = 0usize;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--json" {
            i += 1;
        } else if a == "--ssa"
            || a == "--nssa"
            || a == "--dossier"
            || a == "--cases"
            || a == "--cap-arena-ssa"
        {
            i += 2;
        } else if a.starts_with("--ssa=")
            || a.starts_with("--nssa=")
            || a.starts_with("--dossier=")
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

    if let Some(dp) = dossier_path {
        let outcome = check_candidate_against_dossier(&ssa_src, &dp);
        println!("{}", outcome.to_json_string());
        return if outcome.passed() { 0 } else { 1 };
    }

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

    fn repo_path(rel: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel)
    }

    #[test]
    fn generic_dossier_mode_passes_across_all_committed_frozen_dossiers() {
        let pairs: [(&str, &str, usize); 9] = [
            (
                "tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json",
                "kernels/gatekeeper/mcp_egress_filter.nssa",
                28,
            ),
            (
                "tools/noble-spec-dossier/dossiers/r5-gpu-compositor.v1.json",
                "kernels/os/os_gpu_compositor.nssa",
                10,
            ),
            (
                "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json",
                "kernels/os/os_nvme_queue_v2.nssa",
                8,
            ),
            (
                "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json",
                "kernels/os/os_nvme_queue_v2_ai_b.nssa",
                8,
            ),
            (
                "tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json",
                "kernels/os/os_nvme_queue.nssa",
                7,
            ),
            (
                "tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v1.json",
                "kernels/crypto/chacha20_poly1305_aead.nssa",
                9,
            ),
            (
                "tools/noble-spec-dossier/dossiers/pqc-mldsa87-cnsa2.v1.json",
                "kernels/crypto/ml_dsa87_verify_gate.nssa",
                5,
            ),
            (
                "tools/noble-spec-dossier/dossiers/pqc-lms-cnsa2.v1.json",
                "kernels/crypto/lms_verify.nssa",
                15,
            ),
            (
                "tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json",
                "kernels/crypto/mlkem1024_ntt.nssa",
                2,
            ),
        ];

        for (dossier_rel, kernel_rel, min_vectors) in pairs {
            let dossier_path = repo_path(dossier_rel);
            let ssa_path = repo_path(kernel_rel);
            let ssa_src = std::fs::read_to_string(&ssa_path)
                .unwrap_or_else(|e| panic!("failed reading {kernel_rel}: {e}"));
            let outcome = check_candidate_against_dossier(&ssa_src, &dossier_path);
            let GenericSynthOutcome::Pass(report) = outcome else {
                panic!(
                    "expected {kernel_rel} to pass against {dossier_rel}, got:\n{}",
                    outcome.to_json_string()
                );
            };
            assert!(report.passed);
            assert_eq!(report.schema, SYNTH_CHECK_GENERIC_SCHEMA);
            assert_eq!(report.trust_role, SYNTH_TRUST_ROLE);
            assert!(
                report.vectors_checked >= min_vectors,
                "{kernel_rel} checked {} vectors < expected {min_vectors}",
                report.vectors_checked
            );
            assert!(report.static_stack_bytes <= report.max_stack_bytes);
            assert!(report.compiled_bytes_len <= report.max_code_bytes);
            assert_eq!(report.canonical_ssa_blake3.len(), 64);
            assert_eq!(report.portable_prog_blake3.len(), 64);
            let json_out = GenericSynthOutcome::Pass(report).to_json_string();
            assert!(
                !json_out.contains("independent_kernel_verified"),
                "noble-synth-check MUST NEVER emit independent_kernel_verified"
            );
        }
    }

    fn build_custom_declarative_dossier_file(
        max_stack_bytes: u64,
        max_text_bytes: u64,
        tamper_dossier_hash: bool,
    ) -> PathBuf {
        let pure_ast = json!({
            "entry_symbol": "custom_add_kernel",
            "max_code_bytes": max_text_bytes
        });
        let spec_id_res = compute_spec_id(&pure_ast, "noble-custom-declarative-test/v1")
            .expect("compute spec_id");
        let contract_input = ContractInput {
            spec_id: spec_id_res.spec_id.clone(),
            types: json!({
                "entry_symbol": "custom_add_kernel",
                "params": [
                    { "index": 0, "name": "ro_in", "kind": "buf.u8", "min_bytes": 64, "access": "read_only_ram" },
                    { "index": 1, "name": "wr_out", "kind": "buf.u8", "min_bytes": 64, "access": "writable_ram" },
                    { "index": 2, "name": "k", "kind": "i64" },
                    { "index": 3, "name": "mode", "kind": "i64" }
                ],
                "ret": "i64"
            }),
            ownership: json!({
                "read_only_regions": ["ro_in[0..64)"],
                "writable_regions": ["wr_out[0..64)"],
                "memory_effect": "ram_only"
            }),
            capabilities: vec![],
            sparse_grades: json!({}),
            oom_success_region: json!("no_dynamic_allocation"),
        };
        let contract_id_res = compute_contract_id(&contract_input).expect("compute contract_id");
        let abi_input = AbiInput {
            contract_id: contract_id_res.contract_id.clone(),
            target: "x86_64-sysv-pic-so".to_string(),
            calling_conv: "sysv_amd64_storeworld_4arg".to_string(),
            max_stack_bytes,
            allowed_clobbers: vec!["rax".to_string(), "rcx".to_string(), "rdx".to_string()],
        };
        let abi_id_res = compute_abi_id(&abi_input).expect("compute abi_id");

        let vec_ok_core = json!({
            "name": "mode_0_store_sum",
            "input": {
                "args": [0, 0, 7, 0],
                "buffers": {
                    "0": { "u64_le": { "0": 35 } }
                },
                "canary_fill": 165
            },
            "expected": {
                "rc": 42,
                "buffers": {
                    "1": { "u64_le": { "0": 42 } }
                },
                "allowed_write_ranges": [{ "buf": 1, "start": 0, "end": 8 }]
            }
        });
        let vec_ok_b3 = blake3_domain(
            DOMAIN_ORACLE_VECTOR,
            &canonical_json_bytes(&vec_ok_core).expect("canon vec"),
        );
        let mut vec_ok = vec_ok_core;
        if let Some(obj) = vec_ok.as_object_mut() {
            obj.insert("vector_blake3".to_string(), json!(vec_ok_b3));
        }

        let vec_err_core = json!({
            "name": "mode_99_forbid_all_writes",
            "input": {
                "args": [0, 0, 7, 99],
                "buffers": {
                    "0": { "u64_le": { "0": 35 } }
                },
                "canary_fill": 165
            },
            "expected": {
                "rc": -1,
                "forbid_all_writes": true
            }
        });
        let vec_err_b3 = blake3_domain(
            DOMAIN_ORACLE_VECTOR,
            &canonical_json_bytes(&vec_err_core).expect("canon vec2"),
        );
        let mut vec_err = vec_err_core;
        if let Some(obj) = vec_err.as_object_mut() {
            obj.insert("vector_blake3".to_string(), json!(vec_err_b3));
        }

        let dossier_core = json!({
            "schema": DOMAIN_DOSSIER,
            "title": "Custom Declarative Synthetic Test Dossier",
            "frozen": true,
            "identity": {
                "spec_id": spec_id_res.spec_id,
                "spec_sem_id": "noble-custom-declarative-test/v1",
                "contract_id": contract_id_res.contract_id,
                "abi_ids": [{
                    "abi_id": abi_id_res.abi_id,
                    "target": "x86_64-sysv-pic-so",
                    "calling_conv": "sysv_amd64_storeworld_4arg",
                    "max_stack_bytes": max_stack_bytes,
                    "max_text_bytes": max_text_bytes
                }]
            },
            "oracle_vectors": [vec_ok, vec_err]
        });
        let mut dossier_b3 = blake3_domain(
            DOMAIN_DOSSIER,
            &canonical_json_bytes(&dossier_core).expect("canon dossier"),
        );
        if tamper_dossier_hash {
            dossier_b3.replace_range(0..2, if dossier_b3.starts_with("00") { "ff" } else { "00" });
        }
        let mut dossier_full = dossier_core;
        if let Some(obj) = dossier_full.as_object_mut() {
            obj.insert("dossier_blake3".to_string(), json!(dossier_b3));
        }

        let outer = json!({
            "schema": "noble-frozen-spec-dossier-artifact/v2",
            "spec_canonical_json": spec_id_res.canonical_json,
            "contract_canonical_json": contract_id_res.canonical_json,
            "abi_canonical_json": abi_id_res.canonical_json,
            "dossier": dossier_full
        });
        static DOSSIER_TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = DOSSIER_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "noble-synth-test-dossier-{}-{}-{}-{}-{}.json",
            std::process::id(),
            seq,
            max_stack_bytes,
            max_text_bytes,
            u8::from(tamper_dossier_hash)
        ));
        std::fs::write(&path, serde_json::to_string_pretty(&outer).expect("ser"))
            .expect("write temp dossier");
        path
    }

    #[test]
    fn generic_dossier_mode_catches_all_structured_ai_repair_diagnostic_categories() {
        let valid_ssa = r#"
@pre writable_const 0 64
@pre writable_const 1 64
fn custom_add_kernel(buf.u8 %ro_in, buf.u8 %wr_out, %k: i64, %mode: i64) -> i64 {
  %c0 = const 0
  %is_ok = i64.eq %mode, %c0
  let mut %rc = -1
  if %is_ok {
    %x = buf.load.u64 %ro_in, %c0
    %sum = i64.add %x, %k
    buf.store.u64 %wr_out, %c0, %sum
    %rc = copy %sum
  } else {
  }
  ret %rc
}
"#;
        let dossier_ok = build_custom_declarative_dossier_file(512, 4096, false);

        // 0. Positive control on custom declarative memory-state dossier
        match check_candidate_against_dossier(valid_ssa, &dossier_ok) {
            GenericSynthOutcome::Pass(r) => {
                assert!(r.passed);
                assert_eq!(r.vectors_checked, 2);
            }
            other => panic!("expected declarative positive control pass, got: {}", other.to_json_string()),
        }

        // 1. Tampered dossier BLAKE3 -> dossier_integrity
        let dossier_tampered = build_custom_declarative_dossier_file(512, 4096, true);
        match check_candidate_against_dossier(valid_ssa, &dossier_tampered) {
            GenericSynthOutcome::Fail(f) => {
                assert_eq!(f.category, DiagnosticCategory::DossierIntegrity);
                assert_eq!(f.error_code, "E_SYNTH_DOSSIER_INTEGRITY");
            }
            other => panic!("expected dossier_integrity fail, got: {}", other.to_json_string()),
        }

        // 2. Parse error -> parse
        let bad_parse = "fn broken(";
        match check_candidate_against_dossier(bad_parse, &dossier_ok) {
            GenericSynthOutcome::Fail(f) => {
                assert_eq!(f.category, DiagnosticCategory::Parse);
            }
            other => panic!("expected parse fail, got: {}", other.to_json_string()),
        }

        // 3. Definite-assignment error -> def_init (`E_SW_UNINIT_VAR`)
        let bad_def_init = r#"
@pre writable_const 0 64
@pre writable_const 1 64
fn custom_add_kernel(buf.u8 %ro_in, buf.u8 %wr_out, %k: i64, %mode: i64) -> i64 {
  %c0 = const 0
  if %mode {
    %x = const 1
  } else {
  }
  ret %x
}
"#;
        match check_candidate_against_dossier(bad_def_init, &dossier_ok) {
            GenericSynthOutcome::Fail(f) => {
                assert_eq!(f.category, DiagnosticCategory::DefInit);
                assert_eq!(f.error_code, "E_SW_UNINIT_VAR");
            }
            other => panic!("expected def_init fail, got: {}", other.to_json_string()),
        }

        // 4. Static interval OOB -> interval_oob (`E_SYNTH_INTERVAL_OOB`)
        let bad_oob = r#"
@pre writable_const 0 64
@pre writable_const 1 64
fn custom_add_kernel(buf.u8 %ro_in, buf.u8 %wr_out, %k: i64, %mode: i64) -> i64 {
  %x = buf.load.u64 %ro_in, %k
  ret %x
}
"#;
        match check_candidate_against_dossier(bad_oob, &dossier_ok) {
            GenericSynthOutcome::Fail(f) => {
                assert_eq!(f.category, DiagnosticCategory::IntervalOob);
                assert_eq!(f.error_code, "E_SYNTH_INTERVAL_OOB");
                assert_eq!(f.repair_hint.get("buffer_name").and_then(Value::as_str), Some("ro_in"));
            }
            other => panic!("expected interval_oob fail, got: {}", other.to_json_string()),
        }

        // 5. Stack budget exceeded -> stack_budget (`E_SYNTH_STACK_BUDGET`)
        let dossier_tiny_stack = build_custom_declarative_dossier_file(16, 4096, false);
        match check_candidate_against_dossier(valid_ssa, &dossier_tiny_stack) {
            GenericSynthOutcome::Fail(f) => {
                assert_eq!(f.category, DiagnosticCategory::StackBudget);
                assert_eq!(f.error_code, "E_SYNTH_STACK_BUDGET");
                assert!(f.repair_hint.get("excess_bytes").and_then(Value::as_u64).unwrap_or(0) > 0);
            }
            other => panic!("expected stack_budget fail, got: {}", other.to_json_string()),
        }

        // 6. Code size exceeded -> code_size (`E_SYNTH_CODE_SIZE`)
        let dossier_tiny_code = build_custom_declarative_dossier_file(512, 32, false);
        match check_candidate_against_dossier(valid_ssa, &dossier_tiny_code) {
            GenericSynthOutcome::Fail(f) => {
                assert_eq!(f.category, DiagnosticCategory::CodeSize);
                assert_eq!(f.error_code, "E_SYNTH_CODE_SIZE");
            }
            other => panic!("expected code_size fail, got: {}", other.to_json_string()),
        }

        // 7. Behavioral mismatch -> behavioral_mismatch (`E_SYNTH_BEHAVIORAL_MISMATCH`)
        // Delta-shrinker minimizes `args[2]` (`k`: 7 -> 0), yielding `actual_rc = 35 != 42`.
        let bad_behavior = valid_ssa.replace("%sum = i64.add %x, %k", "%sum = i64.sub %x, %k");
        match check_candidate_against_dossier(&bad_behavior, &dossier_ok) {
            GenericSynthOutcome::Fail(f) => {
                assert_eq!(f.category, DiagnosticCategory::BehavioralMismatch);
                assert_eq!(f.error_code, "E_SYNTH_BEHAVIORAL_MISMATCH");
                assert_eq!(f.repair_hint.get("expected_rc").and_then(Value::as_i64), Some(42));
                assert_eq!(f.repair_hint.get("actual_rc").and_then(Value::as_i64), Some(35));
                assert_eq!(
                    f.repair_hint
                        .pointer("/minimal_input/args/2")
                        .and_then(Value::as_u64),
                    Some(0),
                    "delta shrinker should minimize scalar arg k from 7 down to 0"
                );
            }
            other => panic!("expected behavioral_mismatch fail, got: {}", other.to_json_string()),
        }

        // 8. Transient store-then-restore write-footprint leak on read-only buffer -> write_footprint_leak
        let bad_ro_write = valid_ssa.replace(
            "%x = buf.load.u64 %ro_in, %c0",
            "%x = buf.load.u64 %ro_in, %c0\n    buf.store.u64 %ro_in, %c0, %c0\n    buf.store.u64 %ro_in, %c0, %x",
        );
        match check_candidate_against_dossier(&bad_ro_write, &dossier_ok) {
            GenericSynthOutcome::Fail(f) => {
                assert_eq!(f.category, DiagnosticCategory::WriteFootprintLeak);
                assert_eq!(f.error_code, "E_SYNTH_WRITE_FOOTPRINT_LEAK");
                assert!(f.repair_hint.get("violating_write").is_some());
            }
            other => panic!("expected write_footprint_leak fail, got: {}", other.to_json_string()),
        }

        let _ = std::fs::remove_file(dossier_ok);
        let _ = std::fs::remove_file(dossier_tampered);
        let _ = std::fs::remove_file(dossier_tiny_stack);
        let _ = std::fs::remove_file(dossier_tiny_code);
    }

    #[test]
    fn dossier_gate_rejects_missing_or_schema_invalid_canonical_json_layers() {
        let base_path = build_custom_declarative_dossier_file(512, 4096, false);
        let base_raw = std::fs::read_to_string(&base_path).expect("read base dossier");
        let base_val: Value = serde_json::from_str(&base_raw).expect("parse base dossier");
        let tmp_dir = std::env::temp_dir();

        // 1. Missing spec_canonical_json / contract_canonical_json / abi_canonical_json MUST fail closed
        for field in [
            "spec_canonical_json",
            "contract_canonical_json",
            "abi_canonical_json",
        ] {
            let mut stripped = base_val.clone();
            stripped.as_object_mut().expect("obj").remove(field);
            let p = tmp_dir.join(format!("p2_5_missing_{field}_{}.json", std::process::id()));
            std::fs::write(&p, serde_json::to_string_pretty(&stripped).unwrap()).unwrap();
            let err = load_and_verify_dossier(&p)
                .expect_err(&format!("missing {field} MUST fail closed"));
            assert_eq!(err.0, "E_SYNTH_DOSSIER_INTEGRITY");
            let _ = std::fs::remove_file(&p);
        }

        // 2. Schema-invalid contract_canonical_json (missing `types` / `ownership`) MUST fail closed
        {
            let mut bad = base_val.clone();
            let spec_id = bad["dossier"]["identity"]["spec_id"]
                .as_str()
                .unwrap()
                .to_string();
            let bad_contract = serde_json::to_string(&json!({ "spec_id": spec_id })).unwrap();
            let bad_cid = blake3_domain(DOMAIN_CONTRACT, bad_contract.as_bytes());
            bad["contract_canonical_json"] = Value::String(bad_contract);
            bad["dossier"]["identity"]["contract_id"] = Value::String(bad_cid);
            // Recompute dossier_blake3 so we specifically hit Layer 2 schema decode failure
            let d_obj = bad["dossier"].as_object().unwrap().clone();
            let mut core = Map::new();
            for (k, v) in d_obj {
                if k != "dossier_blake3" {
                    core.insert(k, v);
                }
            }
            let new_db3 = blake3_domain(
                DOMAIN_DOSSIER,
                &canonical_json_bytes(&Value::Object(core)).unwrap(),
            );
            bad["dossier"]["dossier_blake3"] = Value::String(new_db3);
            let p = tmp_dir.join(format!("p2_5_bad_contract_schema_{}.json", std::process::id()));
            std::fs::write(&p, serde_json::to_string_pretty(&bad).unwrap()).unwrap();
            let err = load_and_verify_dossier(&p)
                .expect_err("schema-invalid contract_canonical_json MUST fail closed");
            assert_eq!(err.0, "E_SYNTH_DOSSIER_PARSE");
            let _ = std::fs::remove_file(&p);
        }

        // 3. Schema-invalid abi_canonical_json (missing `target` / `calling_conv`) MUST fail closed
        {
            let mut bad = base_val.clone();
            let contract_id = bad["dossier"]["identity"]["contract_id"]
                .as_str()
                .unwrap()
                .to_string();
            let bad_abi = serde_json::to_string(&json!({ "contract_id": contract_id })).unwrap();
            let bad_aid = blake3_domain(DOMAIN_ABI, bad_abi.as_bytes());
            bad["abi_canonical_json"] = Value::String(bad_abi);
            bad["dossier"]["identity"]["abi_ids"][0]["abi_id"] = Value::String(bad_aid);
            let d_obj = bad["dossier"].as_object().unwrap().clone();
            let mut core = Map::new();
            for (k, v) in d_obj {
                if k != "dossier_blake3" {
                    core.insert(k, v);
                }
            }
            let new_db3 = blake3_domain(
                DOMAIN_DOSSIER,
                &canonical_json_bytes(&Value::Object(core)).unwrap(),
            );
            bad["dossier"]["dossier_blake3"] = Value::String(new_db3);
            let p = tmp_dir.join(format!("p2_5_bad_abi_schema_{}.json", std::process::id()));
            std::fs::write(&p, serde_json::to_string_pretty(&bad).unwrap()).unwrap();
            let err = load_and_verify_dossier(&p)
                .expect_err("schema-invalid abi_canonical_json MUST fail closed");
            assert_eq!(err.0, "E_SYNTH_DOSSIER_PARSE");
            let _ = std::fs::remove_file(&p);
        }

        let _ = std::fs::remove_file(&base_path);
    }
}
