#![forbid(unsafe_code)]
//! Canonical Loader-View ELF64 Parser, Static-PVH Entry Verifier, Claim Registry Evaluator,
//! and R5 Static-PVH Release Profile Authority (`crates/noble-pcc/src/pcc_report.rs`).
//!
//! Legacy multi-schema offline `coverage-report` and `check-coverage-gate` ingestion live in
//! `crates/noble-pcc-legacy/src/pcc_report.rs`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_pcc_core::elf64_loader::PAGE_SIZE;
use noble_pcc_core::pvh_pt_audit::{
    is_valid_static_pvh_boot_layout, ExecInterval, R5_BOOT_ENTRY, R5_COMPOSED_BOOT_ENTRY,
    R5_COMPOSED_BOOT_LAYOUT, R5_COMPOSED_CAP_ARENA_LEN, R5_COMPOSED_CAP_ARENA_VADDR,
    R5_COMPOSED_GPU_AUTH_LEN, R5_COMPOSED_GPU_AUTH_VADDR, R5_COMPOSED_GUARD_VADDR,
    R5_COMPOSED_NVME_BOOT_INIT_LEN, R5_COMPOSED_NVME_BOOT_INIT_VADDR,
    R5_COMPOSED_NVME_QUEUE_V2_LEN, R5_COMPOSED_NVME_QUEUE_V2_VADDR, R5_COMPOSED_PML4_VADDR,
    R5_COMPOSED_ROOT_CALLER_LEN, R5_COMPOSED_ROOT_VADDR, R5_COMPOSED_RX_PAGE_COUNT, R5_GPU_LEN,
    R5_GPU_VADDR, R5_GUARD_VADDR, R5_NVME_LEN, R5_NVME_VADDR, R5_PML4_VADDR, R5_RX_PAGE_COUNT,
};
use noble_ssa::identity::{
    compute_abi_id, compute_contract_id, compute_spec_id, AbiInput, ContractInput,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{hex_to_bytes, parse_strict_json_object, Blake3Hex, CalleeRegistry, StrictJsonError};
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, parse_store_world_ssa,
    parse_store_world_ssa_with_exact_imports, StoreWorldSsaProgram,
};
use noble_ssa::os_roles::{
    check_os_node, ArenaSubregion, ArenaSubregionKind, CheckedNodeRoleKind, EventDispatchSpec,
    ExactImportCatalog, MailboxWordInvariant, NodeRole, OwnedEffectSet, ParamContractKind,
    ParamRole, PermitConsumptionSpec, PermitKind, PermitProductionSpec, ProfileNodeRule,
    ProtectedRegionSpec, SuccessPredicate, SwImportId,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes, PccElfError};

use crate::bridge_audit::{
    audit_composed_nvme_bridge_for_image, evaluate_composed_nvme_ratchets,
    ComposedNvmeBridgeReceipt, ComposedNvmeBridgeSpec, PredecessorBaseline, RatchetPolicy,
    RatchetVerdict, VaddrRange as BridgeVaddrRange,
};
use crate::claim_registry::{
    ClaimKind, ClaimKindCounts, ClaimProvenance, ClaimRecord, ClaimRegistry,
};
use crate::linkset::{
    compute_linkset_blake3, derive_sysv_x86_64_clobbers, AdmitPolicy, CallSiteAssumption,
    CertifiedRootGraph, LinkEdge, LinkNode, LinksetManifest, LiveReleaseEvidenceAttestationInput,
    NodeReceiptAttestation, OomSuccessRegion, ParsedCallSwSite, RequiredServiceEdge,
    RootGraphNodeBinding, RootGraphReleasePolicy, TargetFabric, VerifiedEmbeddedCallee, VerifyTier,
    DEFAULT_RX_PAGE_SIZE, LINKSET_SCHEMA, PCC_CHECKER_ID_LEAN435_V1,
};
use crate::loader_image::{
    AdmittedEntry, AdmittedOsImage, CandidatePinPolicy, ComposedNvmeParametricAdmissionInput,
    ComposedNvmePvhContract, ConnectedEvidenceIdentity, LoaderImage, ProfileEntry,
    ReplayedKernelClaim, StaticPvh, StaticPvhProfileContract, VerifiedDossierApproval,
    E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE, E_LOADER_R5_BOOT_AUDIT,
    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED, E_PROFILE_MISSING_CONNECTED_OBLIGATION,
    E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED, STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH,
};
use crate::pcc_elf::{read_u16_le, read_u32_le, read_u64_le, resolve_and_verify_lean_toolchain, LeanTrustOptions};
use crate::pcc_linked::VerifiedCallSiteInfo;
use crate::pcc_store_world::{canonicalize_store_world_proof_dir, CodeBodySubrange};
use crate::pcc_store_world_regalloc::{
    derive_sw_import_id_with_role_binding, SwImportRoleBinding, SwImportRolePolicy,
};
use crate::release::check::{
    decode_hex_32, BoundObligation, ComposedNvmeAuthE2EObligationInput,
    ComposedNvmeAuthParametricObligationInput, GpuConnectedE2EObligationInput, ReleaseChecker,
    StoreWorldConnectedNvmeObligationInput, StoreWorldSsaObligationInput,
    COMPOSED_NVME_AUTH_E2E_ASSUMPTIONS, COMPOSED_NVME_AUTH_E2E_THEOREM,
    COMPOSED_NVME_AUTH_PARAMETRIC_ASSUMPTIONS, COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM,
    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES,
    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES, COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET,
    COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES, CONNECTED_GPU_E2E_THEOREM,
};
use crate::release::custody::{ApprovedSourceClosure, CustodyMode, PinnedToolchain};
use crate::release::receipt::{ReleasePolicy, ReleaseReceipt, UntrustedReceipt};

/// Strict 8 MiB `nanoda_bin` stack limit enforced across ALL schemas under
/// `--require-independent-kernel` (`E_PCC_NANODA_STACK_LIMIT_MISMATCH` if violated).
pub const REQUIRED_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Hard upper bound (64 MiB) on cumulative `PT_LOAD` mapped file bytes hashed by
/// `parse_elf64_loader_view` (further capped at `2 * elf_bytes.len()` to defeat aliased-segment
/// amplification fail-closed with `E_PCC_ELF_HASH_BUDGET_EXCEEDED`).
pub const MAX_ELF_LOADER_HASH_BYTES: u64 = 64 * 1024 * 1024;

/// Domain tag for canonical loader-view `image_id` BLAKE3 digest.
pub const PCC_IMAGE_ID_DOMAIN: &str = "noble-pcc-image-id/v1";

/// Compiled-in BLAKE3 pin of `verify-mem-pcc --proof-mode resp-index-avx512` semantics closure
/// (`noble-pcc-mem-semantics/v6-resp-index-avx512`) on `HEAD`.
pub const PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3: &str =
    "e869c82420ee1b0de0bf60052b17d6de962b2fcd60b8e65af10dd98eeac7c232";

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
const ELF64_EHDR_SIZE: usize = 64;
const ELF64_PHDR_SIZE: usize = 56;
const PN_XNUM: u16 = 0xffff;

const PT_LOAD: u32 = 1;
const PT_NOTE: u32 = 4;
const PT_GNU_STACK: u32 = 0x6474_e551;
const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;

/// Half-open virtual-address byte range `[vaddr_start, vaddr_end)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct VaddrRange {
    pub vaddr_start: u64,
    pub vaddr_end: u64,
}

impl VaddrRange {
    pub fn len(self) -> u64 {
        self.vaddr_end.saturating_sub(self.vaddr_start)
    }

    pub fn is_empty(self) -> bool {
        self.vaddr_start >= self.vaddr_end
    }
}

/// Loader-view executable `PF_X` `PT_LOAD` segment descriptor.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExecSegmentRange {
    pub p_vaddr: u64,
    pub p_offset: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_flags: u32,
}


#[derive(Clone, Debug)]
struct RawPhdr {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
}

/// Parsed loader-view summary of an ELF64 executable or shared object (zero section-header trust).
///
/// Fields are `pub(crate)` (`R34 P2-6`) so external callers cannot forge or mutate a
/// `LoaderViewElf` outside `noble-pcc`; only `parse_elf64_loader_view` constructs it.
#[derive(Clone, Debug)]
pub struct LoaderViewElf {
    pub(crate) image_id: String,
    pub(crate) total_exec_bytes: u64,
    pub(crate) exec_segments: Vec<ExecSegmentRange>,
}

impl LoaderViewElf {
    pub fn image_id(&self) -> &str {
        &self.image_id
    }

    pub fn total_exec_bytes(&self) -> u64 {
        self.total_exec_bytes
    }

    pub fn exec_segments(&self) -> &[ExecSegmentRange] {
        &self.exec_segments
    }
}


/// Parse an ELF64 image strictly from its ELF header and Program Header Table (NEVER reading
/// section headers or `.text`!).
///
/// Enforces fail-closed:
/// - ELF64 little-endian `EM_X86_64`, `ET_EXEC` or `ET_DYN`
/// - Zero W+X `PT_LOAD` segments (`E_PCC_WX_SEGMENT`)
/// - Zero empty (`p_memsz == 0`) `PT_LOAD` segments (`E_PCC_ELF_EMPTY_PT_LOAD`)
/// - Zero overlapping `PT_LOAD` segments (`E_PCC_OVERLAPPING_PT_LOAD`)
/// - Zero executable `PT_GNU_STACK` (`E_PCC_EXEC_STACK_FORBIDDEN`)
/// - All `PT_LOAD` `p_filesz <= p_memsz` and file slices in bounds
pub fn parse_elf64_loader_view(bytes: &[u8]) -> Result<LoaderViewElf, PccElfError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("file too small ({} bytes) to be an ELF64 image", bytes.len()),
        ));
    }
    if bytes[0..4] != ELF_MAGIC {
        return Err(PccElfError::new("E_PCC_NOT_ELF64", "missing ELF magic bytes"));
    }
    if bytes[4] != ELFCLASS64 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF class {} (expected ELFCLASS64=2)", bytes[4]),
        ));
    }
    if bytes[5] != ELFDATA2LSB {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF endianness {} (expected ELFDATA2LSB=1)", bytes[5]),
        ));
    }
    if bytes[6] != EV_CURRENT {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF ident version {} (expected 1)", bytes[6]),
        ));
    }

    let e_type = read_u16_le(bytes, 16)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_type"))?;
    let e_machine = read_u16_le(bytes, 18)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_machine"))?;
    let e_version = read_u32_le(bytes, 20)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_version"))?;
    let e_entry = read_u64_le(bytes, 24)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_entry"))?;
    let e_phoff = read_u64_le(bytes, 32)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phoff"))?;
    let e_flags = read_u32_le(bytes, 48)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_flags"))?;
    let e_ehsize = read_u16_le(bytes, 52)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_ehsize"))?;
    let e_phentsize = read_u16_le(bytes, 54)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phentsize"))?;
    let e_phnum = read_u16_le(bytes, 56)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phnum"))?;

    if e_version != u32::from(EV_CURRENT) {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_VERSION",
            format!("unsupported ELF e_version {e_version} (expected EV_CURRENT=1)"),
        ));
    }
    if e_machine != EM_X86_64 {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ARCH",
            format!("unsupported ELF machine {e_machine} (expected EM_X86_64={EM_X86_64})"),
        ));
    }
    if !matches!(e_type, ET_EXEC | ET_DYN) {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ELF_TYPE",
            format!("unsupported ELF e_type {e_type} (expected ET_EXEC=2 or ET_DYN=3)"),
        ));
    }
    if usize::from(e_ehsize) < ELF64_EHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("invalid e_ehsize {e_ehsize} (expected >= {ELF64_EHDR_SIZE})"),
        ));
    }
    if e_phoff == 0 || e_phnum == 0 {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ELF64 image has no Program Header Table (e_phoff == 0 or e_phnum == 0)",
        ));
    }
    if e_phnum == PN_XNUM {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "extended PN_XNUM program header count is unsupported in loader-view mode (requires section header 0)",
        ));
    }
    let phentsize = usize::from(e_phentsize);
    if phentsize != ELF64_PHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_PHENTSIZE",
            format!("invalid e_phentsize {phentsize} (expected exact {ELF64_PHDR_SIZE})"),
        ));
    }
    let phoff = usize::try_from(e_phoff)
        .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "e_phoff overflows usize"))?;
    let phnum = usize::from(e_phnum);
    let ph_table_bytes = phnum
        .checked_mul(phentsize)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "program header table size overflow"))?;
    let ph_table_end = phoff
        .checked_add(ph_table_bytes)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "program header table end overflow"))?;
    if ph_table_end > bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "program header table exceeds file bounds ({ph_table_end} > {})",
                bytes.len()
            ),
        ));
    }

    let mut phdrs = Vec::with_capacity(phnum);
    for i in 0..phnum {
        let base = phoff + i * phentsize;
        let p_type = read_u32_le(bytes, base)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_type"))?;
        let p_flags = read_u32_le(bytes, base + 4)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_flags"))?;
        let p_offset = read_u64_le(bytes, base + 8)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_offset"))?;
        let p_vaddr = read_u64_le(bytes, base + 16)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_vaddr"))?;
        let p_paddr = read_u64_le(bytes, base + 24)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_paddr"))?;
        let p_filesz = read_u64_le(bytes, base + 32)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_filesz"))?;
        let p_memsz = read_u64_le(bytes, base + 40)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_memsz"))?;
        let p_align = read_u64_le(bytes, base + 48)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_align"))?;
        phdrs.push(RawPhdr {
            p_type,
            p_flags,
            p_offset,
            p_vaddr,
            p_paddr,
            p_filesz,
            p_memsz,
            p_align,
        });
    }

    // Validate PT_LOAD and PT_GNU_STACK invariants fail-closed.
    let mut load_vaddr_ranges: Vec<(u64, u64, usize)> = Vec::new();
    let mut exec_segments: Vec<ExecSegmentRange> = Vec::new();
    let mut load_count = 0usize;
    let mut total_mapped_filesz = 0u64;
    let max_hash_budget = (bytes.len() as u64)
        .saturating_mul(2)
        .min(MAX_ELF_LOADER_HASH_BYTES);

    for (idx, ph) in phdrs.iter().enumerate() {
        match ph.p_type {
            PT_LOAD => {
                load_count += 1;
                total_mapped_filesz =
                    total_mapped_filesz.checked_add(ph.p_filesz).ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_ELF_HASH_BUDGET_EXCEEDED",
                            format!(
                                "PT_LOAD segment {idx} cumulative p_filesz overflowed u64 hash budget"
                            ),
                        )
                    })?;
                if total_mapped_filesz > max_hash_budget {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_HASH_BUDGET_EXCEEDED",
                        format!(
                            "cumulative PT_LOAD p_filesz ({total_mapped_filesz} B) exceeds loader hash budget ({max_hash_budget} B; file_size={} B, max={MAX_ELF_LOADER_HASH_BYTES} B)",
                            bytes.len()
                        ),
                    ));
                }
                if (ph.p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(PccElfError::new(
                        "E_PCC_WX_SEGMENT",
                        format!(
                            "PT_LOAD segment {idx} (vaddr=0x{:x}) has forbidden W+X flags (0x{:x})",
                            ph.p_vaddr, ph.p_flags
                        ),
                    ));
                }
                if ph.p_filesz > ph.p_memsz {
                    return Err(PccElfError::new(
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        format!(
                            "PT_LOAD segment {idx} has p_filesz ({}) > p_memsz ({})",
                            ph.p_filesz, ph.p_memsz
                        ),
                    ));
                }
                if ph.p_memsz == 0 {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_EMPTY_PT_LOAD",
                        format!(
                            "PT_LOAD segment {idx} (vaddr=0x{:x}, offset=0x{:x}) has forbidden zero p_memsz",
                            ph.p_vaddr, ph.p_offset
                        ),
                    ));
                }
                let seg_mem_end = ph.p_vaddr.checked_add(ph.p_memsz).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        format!("PT_LOAD segment {idx} vaddr+memsz overflow"),
                    )
                })?;
                let file_off = usize::try_from(ph.p_offset).map_err(|_| {
                    PccElfError::new("E_PCC_NOT_ELF64", "PT_LOAD p_offset overflows usize")
                })?;
                let file_sz = usize::try_from(ph.p_filesz).map_err(|_| {
                    PccElfError::new("E_PCC_NOT_ELF64", "PT_LOAD p_filesz overflows usize")
                })?;
                let file_end = file_off.checked_add(file_sz).ok_or_else(|| {
                    PccElfError::new("E_PCC_NOT_ELF64", "PT_LOAD file range overflow")
                })?;
                if file_end > bytes.len() {
                    return Err(PccElfError::new(
                        "E_PCC_NOT_ELF64",
                        format!(
                            "PT_LOAD segment {idx} file range [0x{file_off:x}, 0x{file_end:x}) exceeds file size {}",
                            bytes.len()
                        ),
                    ));
                }

                load_vaddr_ranges.push((ph.p_vaddr, seg_mem_end, idx));

                // Omit zero-file-size PF_X segments from `exec_segments` (while retaining them in
                // `load_vaddr_ranges` above for overlap enforcement) so `parse_elf64_loader_view`
                // never emits a segment that `validate_coverage_report_invariants` rejects (R26 P2 #1).
                if (ph.p_flags & PF_X) != 0 && ph.p_filesz > 0 {
                    exec_segments.push(ExecSegmentRange {
                        p_vaddr: ph.p_vaddr,
                        p_offset: ph.p_offset,
                        p_filesz: ph.p_filesz,
                        p_memsz: ph.p_memsz,
                        p_flags: ph.p_flags,
                    });
                }
            }
            PT_GNU_STACK if (ph.p_flags & PF_X) != 0 => {
                return Err(PccElfError::new(
                    "E_PCC_EXEC_STACK_FORBIDDEN",
                    format!(
                        "PT_GNU_STACK segment {idx} has forbidden executable stack flag PF_X (flags=0x{:x})",
                        ph.p_flags
                    ),
                ));
            }
            _ => {}
        }
    }

    if load_count == 0 {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ELF64 image contains zero PT_LOAD segments",
        ));
    }

    // Reject ANY overlapping PT_LOAD virtual-address ranges in O(n log n) time (R25 P2 #2).
    load_vaddr_ranges.sort_unstable_by_key(|&(start, end, idx)| (start, end, idx));
    for win in load_vaddr_ranges.windows(2) {
        let (prev_start, prev_end, prev_idx) = win[0];
        let (cur_start, cur_end, cur_idx) = win[1];
        if prev_end > cur_start {
            return Err(PccElfError::new(
                "E_PCC_OVERLAPPING_PT_LOAD",
                format!(
                    "PT_LOAD segment {cur_idx} [0x{cur_start:x}, 0x{cur_end:x}) overlaps PT_LOAD segment {prev_idx} [0x{prev_start:x}, 0x{prev_end:x})"
                ),
            ));
        }
    }

    exec_segments.sort_by_key(|s| (s.p_vaddr, s.p_offset));
    let mut total_exec_bytes = 0u64;
    for seg in &exec_segments {
        total_exec_bytes = total_exec_bytes.checked_add(seg.p_filesz).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                "total executable PF_X byte count overflow",
            )
        })?;
    }

    // Compute canonical `image_id` = domain-separated streaming BLAKE3 over:
    //   1. Consumed ELF64 header fields (excluding e_shoff/e_shentsize/e_shnum/e_shstrndx)
    //   2. PT_LOAD & PT_NOTE program header entries
    //   3. PT_LOAD file bytes
    // Streamed directly into `blake3::Hasher` with ZERO concatenated `Vec<u8>` allocation
    // (R24 P1 #4), producing bit-for-bit identical digests to `blake3_domain(PCC_IMAGE_ID_DOMAIN, ...)`.
    // Appending a non-alloc trailer or mutating section headers does NOT change `image_id`!
    let mut hasher = blake3::Hasher::new();
    hasher.update(PCC_IMAGE_ID_DOMAIN.as_bytes());
    hasher.update(b"\0");
    hasher.update(&bytes[0..16]); // e_ident
    hasher.update(&e_type.to_le_bytes());
    hasher.update(&e_machine.to_le_bytes());
    hasher.update(&e_version.to_le_bytes());
    hasher.update(&e_entry.to_le_bytes());
    hasher.update(&e_flags.to_le_bytes());
    hasher.update(&e_ehsize.to_le_bytes());
    hasher.update(&e_phentsize.to_le_bytes());

    let load_and_note_count = phdrs
        .iter()
        .filter(|ph| matches!(ph.p_type, PT_LOAD | PT_NOTE))
        .count() as u64;
    hasher.update(&load_and_note_count.to_le_bytes());
    for ph in phdrs
        .iter()
        .filter(|ph| matches!(ph.p_type, PT_LOAD | PT_NOTE))
    {
        hasher.update(&ph.p_type.to_le_bytes());
        hasher.update(&ph.p_flags.to_le_bytes());
        hasher.update(&ph.p_offset.to_le_bytes());
        hasher.update(&ph.p_vaddr.to_le_bytes());
        hasher.update(&ph.p_paddr.to_le_bytes());
        hasher.update(&ph.p_filesz.to_le_bytes());
        hasher.update(&ph.p_memsz.to_le_bytes());
        hasher.update(&ph.p_align.to_le_bytes());
    }

    hasher.update(&(load_count as u64).to_le_bytes());
    for ph in phdrs.iter().filter(|ph| ph.p_type == PT_LOAD) {
        let off = ph.p_offset as usize;
        let end = off + (ph.p_filesz as usize);
        hasher.update(&ph.p_vaddr.to_le_bytes());
        hasher.update(&ph.p_filesz.to_le_bytes());
        hasher.update(&bytes[off..end]);
    }

    let image_id = hasher.finalize().to_hex().to_string();

    Ok(LoaderViewElf {
        image_id,
        total_exec_bytes,
        exec_segments,
    })
}


/// leading/trailing whitespace and NOT an empty, malformed, or forged placeholder string
/// (`"0000..."`, `"bbbb..."`, `"abab..."`, `"deadbeef..."`).
pub fn validate_non_placeholder_digest(val: &str, field_name: &str) -> Result<(), PccElfError> {
    if val.len() != 64
        || !val
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err(PccElfError::new(
            "E_PCC_PLACEHOLDER_DIGEST",
            format!(
                "receipt field `{field_name}` must be an exact 64-lowercase-hex cryptographic digest with no whitespace (got len={})",
                val.len()
            ),
        ));
    }
    let bytes = val.as_bytes();
    for period in [1usize, 2, 4, 8] {
        let pat = &bytes[..period];
        if bytes.chunks_exact(period).all(|c| c == pat) {
            return Err(PccElfError::new(
                "E_PCC_PLACEHOLDER_DIGEST",
                format!(
                    "receipt field `{field_name}` contains a forged/placeholder repeating hex digest `{}`",
                    &val[..16]
                ),
            ));
        }
    }
    Ok(())
}


/// Schema tag for `verify-static-pvh-entry` canonical JSON reports.
pub const PCC_STATIC_PVH_ENTRY_SCHEMA: &str = "noble-pcc-static-pvh-entry/v1";

/// Error code when a verified `LoaderImage<StaticPvh>` RX range BLAKE3 digest disagrees with
/// `--expected-blake3`.
pub const E_LOADER_RANGE_BLAKE3_MISMATCH: &str = "E_LOADER_RANGE_BLAKE3_MISMATCH";

/// Schema tag for `check-claim-registry` / `evaluate_release_claim_bundle` reports.
pub const PCC_CLAIM_BUNDLE_REPORT_SCHEMA: &str = "noble-pcc-claim-bundle-report/v1";

/// CLI/library arguments for `noble-pcc verify-static-pvh-entry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyStaticPvhEntryArgs {
    pub elf_path: PathBuf,
    pub vaddr: u64,
    pub len: u64,
    pub expected_blake3: Option<String>,
    pub generation: u64,
}

/// Canonical JSON report emitted by `noble-pcc verify-static-pvh-entry`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticPvhEntryReport {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub image_blake3: String,
    pub image_generation: u64,
    pub vaddr: u64,
    pub file_offset: u64,
    pub len: u64,
    pub range_blake3: String,
    pub file_backed: bool,
    pub wx_enforced: bool,
}

/// Validate a static bare-metal PVH ELF64 image via [`LoaderImage<StaticPvh>`] and verify a
/// strictly file-backed, W^X-compliant (`PF_R | PF_X`, `!PF_W`) executable range `[vaddr, vaddr + len)`.
pub fn run_verify_static_pvh_entry(
    args: &VerifyStaticPvhEntryArgs,
) -> Result<StaticPvhEntryReport, PccElfError> {
    let VerifyStaticPvhEntryArgs {
        elf_path,
        vaddr,
        len,
        expected_blake3,
        generation,
    } = args;

    let expected_hex = match expected_blake3 {
        Some(raw) => Some(Blake3Hex::parse(raw).map_err(|_| {
            PccElfError::new(
                "E_USAGE",
                format!("invalid --expected-blake3 `{raw}` (expected 64-hex BLAKE3 digest)"),
            )
        })?),
        None => None,
    };

    let bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_IO",
            format!("failed reading ELF `{}`: {e}", elf_path.display()),
        )
    })?;

    let img = LoaderImage::<StaticPvh>::from_bytes(bytes, *generation)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let rx = img
        .rx_range(*vaddr, *len)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    let range_blake3 = bytes_to_hex(&rx.range_blake3());
    if let Some(expected) = expected_hex {
        if range_blake3 != expected.as_str() {
            return Err(PccElfError::new(
                E_LOADER_RANGE_BLAKE3_MISMATCH,
                format!(
                    "static PVH RX range [0x{:x}..+0x{:x}) BLAKE3 `{range_blake3}` disagrees with --expected-blake3 `{}`",
                    rx.vaddr(),
                    rx.len(),
                    expected.as_str()
                ),
            ));
        }
    }

    Ok(StaticPvhEntryReport {
        schema: PCC_STATIC_PVH_ENTRY_SCHEMA.to_string(),
        status: "verified".to_string(),
        verified: true,
        image_blake3: bytes_to_hex(&rx.image_blake3()),
        image_generation: rx.image_generation(),
        vaddr: rx.vaddr(),
        file_offset: rx.file_offset(),
        len: rx.len(),
        range_blake3,
        file_backed: true,
        wx_enforced: true,
    })
}

/// Required release-kernel 4-tuple checked against a closed [`ClaimRegistry`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseKernelQuery {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
}

/// Hex-formatted summary of a verified joined (`SourceProperty` + `ByteRefinement`) kernel claim
/// keeping `source_observation_model` and `target_observation_model` distinct and explicitly bound
/// by `composition_theorem`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct JoinedKernelClaimSummary {
    pub source_property_claim_id: String,
    pub byte_refinement_claim_id: String,
    pub entry_symbol: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub canonical_ssa_blake3: String,
    pub artifact_blake3: String,
    pub source_observation_model: String,
    pub target_observation_model: String,
    pub composition_theorem: String,
    pub provenance: String,
}

/// Packager-gate report produced from a closed [`ClaimRegistry`], reading typed counts directly
/// from `ClaimRegistry::kind_counts()` and disclosing provenance honestly.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseClaimBundleReport {
    pub schema: String,
    pub status: String,
    pub passed: bool,
    pub provenance: String,
    pub total_records: usize,
    pub model_theorem_count: usize,
    pub source_property_count: usize,
    pub byte_refinement_count: usize,
    pub image_composition_count: usize,
    pub observed_run_count: usize,
    pub joined_kernels: Vec<JoinedKernelClaimSummary>,
    pub vault_claim_table: String,
}

/// Evaluate a release claim bundle against a closed [`ClaimRegistry`].
///
/// Fails closed if any required kernel lacks a joined (`SourceProperty` + `ByteRefinement`) pair
/// with identical `(entry_symbol, spec_id, contract_id, abi_id, canonical_ssa_blake3)`, explicit
/// non-empty `composition_theorem`, and identical `assumptions`.
pub fn evaluate_release_claim_bundle(
    registry: &ClaimRegistry,
    required_kernels: &[ReleaseKernelQuery],
) -> Result<ReleaseClaimBundleReport, PccElfError> {
    if required_kernels.is_empty() {
        return Err(PccElfError::new(
            "E_CLAIM_NO_REQUIRED_KERNELS",
            "evaluate_release_claim_bundle requires at least one required kernel (0 joins cannot pass)",
        ));
    }
    let mut joined_kernels = Vec::with_capacity(required_kernels.len());
    let mut all_replayed = true;
    for query in required_kernels {
        let ReleaseKernelQuery {
            spec_id,
            contract_id,
            canonical_ssa_blake3,
            artifact_blake3,
        } = query;
        let joined = registry
            .require_release_kernel(
                *spec_id,
                *contract_id,
                *canonical_ssa_blake3,
                *artifact_blake3,
            )
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        if joined.provenance != ClaimProvenance::CheckerReplayed {
            all_replayed = false;
        }
        joined_kernels.push(JoinedKernelClaimSummary {
            source_property_claim_id: bytes_to_hex(&joined.source_property_claim_id),
            byte_refinement_claim_id: bytes_to_hex(&joined.byte_refinement_claim_id),
            entry_symbol: joined.entry_symbol,
            spec_id: bytes_to_hex(&joined.spec_id),
            contract_id: bytes_to_hex(&joined.contract_id),
            abi_id: bytes_to_hex(&joined.abi_id),
            canonical_ssa_blake3: bytes_to_hex(&joined.canonical_ssa_blake3),
            artifact_blake3: bytes_to_hex(&joined.artifact_blake3),
            source_observation_model: joined.source_observation_model,
            target_observation_model: joined.target_observation_model,
            composition_theorem: joined.composition_theorem,
            provenance: joined.provenance.tag().to_string(),
        });
    }

    let vault_claim_table = registry.render_vault_claim_table();
    let ClaimKindCounts {
        total: total_records,
        model_theorem: model_theorem_count,
        source_property: source_property_count,
        byte_refinement: byte_refinement_count,
        image_composition: image_composition_count,
        observed_run: observed_run_count,
    } = registry.kind_counts();

    let bundle_provenance = if all_replayed {
        ClaimProvenance::CheckerReplayed
    } else {
        ClaimProvenance::DeclarativeDisplayOnly
    };

    Ok(ReleaseClaimBundleReport {
        schema: PCC_CLAIM_BUNDLE_REPORT_SCHEMA.to_string(),
        status: "passed".to_string(),
        passed: true,
        provenance: bundle_provenance.tag().to_string(),
        total_records,
        model_theorem_count,
        source_property_count,
        byte_refinement_count,
        image_composition_count,
        observed_run_count,
        joined_kernels,
        vault_claim_table,
    })
}

fn parse_blake3_32(raw: &str, field: &str) -> Result<[u8; 32], PccElfError> {
    let parsed = Blake3Hex::parse(raw).map_err(|_| {
        PccElfError::new(
            "E_USAGE",
            format!("invalid 64-hex BLAKE3 digest for `{field}`: `{raw}`"),
        )
    })?;
    let bytes = hex_to_bytes(parsed.as_str()).map_err(|_| {
        PccElfError::new(
            "E_USAGE",
            format!("failed decoding 64-hex BLAKE3 digest for `{field}`: `{raw}`"),
        )
    })?;
    let arr: [u8; 32] = bytes.try_into().map_err(|_| {
        PccElfError::new(
            "E_USAGE",
            format!("expected 32 bytes for `{field}`"),
        )
    })?;
    Ok(arr)
}

/// Parse `--require-kernel <spec_id:contract_id:ssa_b3:artifact_b3>` into a [`ReleaseKernelQuery`].
pub fn parse_require_kernel_spec(raw: &str) -> Result<ReleaseKernelQuery, PccElfError> {
    let parts: Vec<&str> = raw.split(':').collect();
    if parts.len() != 4 {
        return Err(PccElfError::new(
            "E_USAGE",
            format!(
                "--require-kernel expects `<spec_id:contract_id:ssa_b3:artifact_b3>` (4 colon-separated 64-hex digests), got `{raw}`"
            ),
        ));
    }
    Ok(ReleaseKernelQuery {
        spec_id: parse_blake3_32(parts[0], "require_kernel.spec_id")?,
        contract_id: parse_blake3_32(parts[1], "require_kernel.contract_id")?,
        canonical_ssa_blake3: parse_blake3_32(parts[2], "require_kernel.canonical_ssa_blake3")?,
        artifact_blake3: parse_blake3_32(parts[3], "require_kernel.artifact_blake3")?,
    })
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRecordJson {
    claim_id: String,
    kind: String,
    proposition: String,
    artifact_blake3: String,
    entry_symbol: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    canonical_ssa_blake3: String,
    observation_model: String,
    composition_theorem: Option<String>,
    assumptions: Vec<String>,
    checker_closure: String,
    dependencies: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRegistryJsonFile {
    records: Vec<ClaimRecordJson>,
}

fn parse_claim_kind_str(raw: &str) -> Result<ClaimKind, PccElfError> {
    match raw {
        "ModelTheorem" => Ok(ClaimKind::ModelTheorem),
        "SourceProperty" => Ok(ClaimKind::SourceProperty),
        "ByteRefinement" => Ok(ClaimKind::ByteRefinement),
        "ImageComposition" => Ok(ClaimKind::ImageComposition),
        "ObservedRun" => Ok(ClaimKind::ObservedRun),
        other => Err(PccElfError::new(
            "E_CLAIM_INVALID_KIND",
            format!("unsupported ClaimKind `{other}`"),
        )),
    }
}

/// Load a closed [`ClaimRegistry`] from a strict JSON file (`{"records": [...]}`), validating
/// every record's `claim_id`, dependencies, and acyclicity fail-closed and explicitly tagging
/// every loaded record as [`ClaimProvenance::DeclarativeDisplayOnly`].
pub fn load_claim_registry_json(path: &Path) -> Result<ClaimRegistry, PccElfError> {
    let raw = fs::read_to_string(path).map_err(|e| {
        PccElfError::new(
            "E_IO",
            format!("failed reading claim registry `{}`: {e}", path.display()),
        )
    })?;
    let val = parse_strict_json_object(&raw).map_err(|e| match e {
        StrictJsonError::DuplicateKey(k) => PccElfError::new(
            "E_PCC_DUPLICATE_JSON_KEY",
            format!("duplicate JSON key `{k}` in claim registry `{}`", path.display()),
        ),
        other => PccElfError::new(
            "E_CLAIM_REGISTRY_PARSE",
            format!("invalid JSON in claim registry `{}`: {other}", path.display()),
        ),
    })?;
    let file: ClaimRegistryJsonFile = serde_json::from_value(val).map_err(|e| {
        PccElfError::new(
            "E_CLAIM_REGISTRY_PARSE",
            format!("invalid claim registry schema in `{}`: {e}", path.display()),
        )
    })?;

    let mut registry = ClaimRegistry::new();
    for rec in file.records {
        let ClaimRecordJson {
            claim_id,
            kind,
            proposition,
            artifact_blake3,
            entry_symbol,
            spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3,
            observation_model,
            composition_theorem,
            assumptions,
            checker_closure,
            dependencies,
        } = rec;
        let mut dep_ids = Vec::with_capacity(dependencies.len());
        for d in &dependencies {
            dep_ids.push(parse_blake3_32(d, "claim.dependency")?);
        }
        let record = ClaimRecord {
            claim_id: parse_blake3_32(&claim_id, "claim.claim_id")?,
            kind: parse_claim_kind_str(&kind)?,
            proposition,
            artifact_blake3: parse_blake3_32(&artifact_blake3, "claim.artifact_blake3")?,
            entry_symbol,
            spec_id: parse_blake3_32(&spec_id, "claim.spec_id")?,
            contract_id: parse_blake3_32(&contract_id, "claim.contract_id")?,
            abi_id: parse_blake3_32(&abi_id, "claim.abi_id")?,
            canonical_ssa_blake3: parse_blake3_32(
                &canonical_ssa_blake3,
                "claim.canonical_ssa_blake3",
            )?,
            observation_model,
            composition_theorem,
            assumptions,
            checker_closure,
            dependencies: dep_ids,
        };
        registry
            .register_declarative(record)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
    }
    Ok(registry)
}

/// CLI/library arguments for `noble-pcc check-claim-registry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckClaimRegistryArgs {
    pub registry_path: PathBuf,
    pub required_kernels: Vec<ReleaseKernelQuery>,
    pub out_adoc_path: Option<PathBuf>,
}

/// Execute `noble-pcc check-claim-registry`: load and verify the closed [`ClaimRegistry`],
/// evaluate all required release kernels, and optionally write the deterministic AsciiDoc claim
/// table to `out_adoc_path`.
pub fn run_check_claim_registry(
    args: &CheckClaimRegistryArgs,
) -> Result<ReleaseClaimBundleReport, PccElfError> {
    let CheckClaimRegistryArgs {
        registry_path,
        required_kernels,
        out_adoc_path,
    } = args;

    let registry = load_claim_registry_json(registry_path)?;
    let report = evaluate_release_claim_bundle(&registry, required_kernels)?;
    if let Some(out_path) = out_adoc_path {
        fs::write(out_path, &report.vault_claim_table).map_err(|e| {
            PccElfError::new(
                "E_IO",
                format!(
                    "failed writing vault claim table `{}`: {e}",
                    out_path.display()
                ),
            )
        })?;
    }
    Ok(report)
}

// ============================================================================
// Compiled-In Release Profiles (`R5HwNvmeConnected` vs `R5HwFull`)
// ============================================================================

/// Schema tag for `noble-pcc verify-release-profile` reports.
pub const PCC_RELEASE_PROFILE_REPORT_SCHEMA: &str = "noble-pcc-release-profile/v1";

/// Default SSA source path for live `--require-live-replay` on `os_nvme_queue_exec`.
pub const DEFAULT_R5_NVME_SSA_PATH: &str = "kernels/os/os_nvme_queue.nssa";

/// Canonical BLAKE3 digest of `kernels/os/os_nvme_queue.nssa`.
pub const R5_NVME_CANONICAL_SSA_BLAKE3: &str =
    "2d959111ddee38ad8775ae533dc5d61a453de1d99e3e48aa1310df1704667698";

/// Exact raw BLAKE3 digest of the 3,433-byte `os_nvme_queue_exec` body at `0x0020_d000` in R5-HW.
pub const R5_NVME_ARTIFACT_BLAKE3: &str =
    "b9d99c816340bf449765849a1f5cbdc52d58bc3d18d6dd8b896f65e09cb61c2c";

/// SHA-256 of `verification/gpu-lower/proofs/NobleNvmeConnectedE2E.lean`.
pub const R5_NVME_CONNECTED_SPEC_SHA256: &str =
    "cc2a9a0c51d307465d0286185e4425e7581226f2cedbba19a7f4984104cdf9c3";

/// Exact static stack bound (bytes) for `os_nvme_queue_exec` (`nx-nvme-connected-e2e`).
pub const R5_NVME_STATIC_STACK_BOUND_BYTES: usize = 856;

/// Default SSA source path for live `--require-live-replay` on `os_gpu_compositor_exec`.
pub const DEFAULT_R5_GPU_SSA_PATH: &str = "kernels/os/os_gpu_compositor.nssa";

/// Canonical BLAKE3 digest of `os_gpu_compositor_exec` (`0x0020_e000`, `4,070 B`).
pub const R5_GPU_CANONICAL_SSA_BLAKE3: &str =
    "f6de613fb347c3a26710959f7ccb4821e01c4c902375d329e3d0525c395503c6";

/// Exact raw BLAKE3 digest of the 4,070-byte `os_gpu_compositor_exec` body at `0x0020_e000`.
pub const R5_GPU_ARTIFACT_BLAKE3: &str =
    "f538faa64e03f46d82b658e5f4bc0c7a42e6fa91a14c5e92b32cc0f251ff4010";

/// SHA-256 of `verification/gpu-lower/proofs/NobleGpuIpcNapiSpec.lean`.
pub const R5_GPU_SPEC_SHA256: &str =
    "a1f730c3540369ccaa0c9f7c91cc0163818cf71c490ad30eb1b0c3a9b2db1ddb";

/// Independently frozen Dual-Spec Dossier v1 BLAKE3 (`tools/noble-spec-dossier/dossiers/r5-gpu-compositor.v1.json`).
pub const R5_GPU_FROZEN_DOSSIER_BLAKE3: &str =
    "b52d7305d56f447dfbf8637ea5bd150ad870ebcb09cef49018a0259d2ce42b83";

/// Independently frozen Layer 1 behavioral `spec_id` (`noble-spec/v1`, `noble-gpu-compositor-behavioral-sem/v1`)
/// for `os_gpu_compositor_exec` (exact 6 proved `GpuFrozenCase` theorems of `NobleGpuConnectedE2E`).
pub const R5_GPU_FROZEN_SPEC_ID: &str =
    "c71ae0ed88dc74f7878d7d4744d1aff38c165c5dc01bcb73e9033b01e550f8a2";

/// Independently frozen Layer 2 portable `contract_id` (`noble-contract/v1`) for `os_gpu_compositor_exec`.
pub const R5_GPU_FROZEN_CONTRACT_ID: &str =
    "befe387246c03dceef454748b5909940b552ece683adf8cb68760733593e3869";

/// Independently frozen Layer 3 target `abi_id` (`noble-abi/v1`, `max_stack_bytes = 872`) for
/// `os_gpu_compositor_exec`.
pub const R5_GPU_FROZEN_ABI_ID: &str =
    "8f5ec2a3e231924851bea21bdcc61768f5e2f0826c81d602026e659fd590764a";

/// Independently frozen Dual-Spec Dossier v2 BLAKE3 (`tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json`).
pub const R5_NVME_FROZEN_DOSSIER_BLAKE3: &str =
    "cbb80cca9347b220a33606cfdf9390f16c19405f34b5699667fc465fd5a2d1e8";

/// Independently frozen Layer 1 behavioral `spec_id` (`noble-spec/v1`, `noble-nvme-queue-behavioral-sem/v2`)
/// for `os_nvme_queue_exec` (exact 4 proved wrapping u64 `NvmeFrozenCase` theorems of `NobleNvmeConnectedE2E`).
/// Target-, ISA-, stack-, and candidate-SSA-agnostic.
pub const R5_NVME_FROZEN_SPEC_ID: &str =
    "c6ddf13168995553b55ae51849b2ed0fefacbdfde633349144968942e61e3d5d";

/// Independently frozen Layer 2 portable `contract_id` (`noble-contract/v1`) for `os_nvme_queue_exec` v2.
/// Zero candidate SSA hash and zero target/stack leakage.
pub const R5_NVME_FROZEN_CONTRACT_ID: &str =
    "47fca442e661624dec3463cad5589734e4177e0ce73fccc0d32692d0b2361b01";

/// Independently frozen Layer 3 target `abi_id` (`noble-abi/v1`) for `os_nvme_queue_exec` v2
/// (`x86_64-sysv-pvh`, `sysv_amd64_storeworld_4arg`, `max_stack_bytes = 856`).
pub const R5_NVME_FROZEN_ABI_ID: &str =
    "e9c879bbe3bf1d63deaa09833150caff745ad702b8083b63b2db3401d2106fae";

/// Exact static stack bound (bytes) for `os_gpu_compositor_exec` (`r4-gpu-display-receipt.json`).
/// Note: full GPU behavioral Dual-Spec Dossier is deferred until GPU connected `evalStoreWorldProg`
/// proof work begins.
pub const R5_GPU_STATIC_STACK_BOUND_BYTES: usize = 872;

/// Exact total mapped executable RX bytes of the R5-HW static PVH image (`15 * 4096 = 61,440 B`).
pub const R5_HW_TOTAL_RX_BYTES: u64 = R5_RX_PAGE_COUNT * PAGE_SIZE;

/// Frozen absolute uncovered RX byte ceiling for `ReleaseProfile::R5HwNvmeConnected`:
/// `61,440 - 3,433 = 58,007` bytes.
pub const R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES: u64 = R5_HW_TOTAL_RX_BYTES - R5_NVME_LEN;

/// Frozen absolute uncovered RX byte ceiling for `ReleaseProfile::R5HwFull`:
/// `61,440 - 3,433 - 4,070 = 53,937` bytes.
pub const R5_HW_FULL_MAX_UNVERIFIED_RX_BYTES: u64 =
    R5_HW_TOTAL_RX_BYTES - R5_NVME_LEN - R5_GPU_LEN;

// ============================================================================
// Step 2 Wave 3 Composed Authorized NVMe Release Profile Constants
// (`ReleaseProfile::R5HwComposedAuthorizedNvme` / `r5-hw-composed-authorized-nvme`)
// ============================================================================

/// Default SSA source path for the Step 2 composed root (`os_step_root_nvme_auth_exec`).
pub const DEFAULT_R5_COMPOSED_ROOT_SSA_PATH: &str = "kernels/os/os_step_root_nvme_auth_v2.nssa";

/// Exact pinned raw BLAKE3 digest of the Step 2/3 composed root SSA template
/// (`kernels/os/os_step_root_nvme_auth_v2.nssa`) verified BEFORE Child 3 `SwImportId` substitution.
pub const PINNED_R5_COMPOSED_ROOT_TEMPLATE_BLAKE3: &str =
    "0f6556c1434b6e78347380a34207c4d7af6cec7e668a9424898cac8451fcc732";

/// Fail-closed error code when the composed root SSA template drifts from the pinned Step 2/3 hash.
pub const E_PROFILE_ROOT_TEMPLATE_MISMATCH: &str = "E_PROFILE_ROOT_TEMPLATE_MISMATCH";

/// Independently frozen human-approved Step 2 Dual-Spec Dossier BLAKE3
/// (`tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json`).
pub const R5_COMPOSED_FROZEN_DOSSIER_BLAKE3: &str =
    "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6";

/// Independently frozen Layer 1 behavioral `spec_id` (`noble-spec/v1`,
/// `noble-composed-auth-nvme-behavioral-sem/v1`) for `os_step_root_nvme_auth_exec`.
pub const R5_COMPOSED_FROZEN_SPEC_ID: &str =
    "1056f4185607c2153b1678696c593b5b1ef1a6e1b7e1f6933cf38296500df57f";

/// Independently frozen Layer 2 portable `contract_id` (`noble-contract/v1`) for
/// `os_step_root_nvme_auth_exec`.
pub const R5_COMPOSED_FROZEN_CONTRACT_ID: &str =
    "02dfe41056c9411574be9513f6b04d2828e260b7de3959e789f0531e442e461a";

/// Independently frozen Layer 3 target `abi_id` (`noble-abi/v1`, `max_stack_bytes = 1536`)
/// for `os_step_root_nvme_auth_exec`.
pub const R5_COMPOSED_FROZEN_ABI_ID: &str =
    "ba0e0ba3fb888d87f8fda49e87f4ddd02cf0522bdc310ea332f553ce03885b99";

/// Exact linked root byte length (`[0x0020_1000..+13,891)` including `34 B` of `0xCC` padding).
pub const R5_COMPOSED_ROOT_LINKED_LEN: u64 = 13_891;

/// Exact consumer-derived non-padding body union bytes (`2,966 + 569 + 2,727 + 4,072 + 3,523`).
pub const R5_COMPOSED_PROVEN_BODY_UNION_BYTES: u64 = R5_COMPOSED_ROOT_CALLER_LEN
    + R5_COMPOSED_NVME_BOOT_INIT_LEN
    + R5_COMPOSED_CAP_ARENA_LEN
    + R5_COMPOSED_GPU_AUTH_LEN
    + R5_COMPOSED_NVME_QUEUE_V2_LEN;

/// Exact verified inter-function `0xCC` alignment padding bytes inside `root_linked_range` (`34 B`).
pub const R5_COMPOSED_ROOT_PADDING_BYTES: u64 =
    R5_COMPOSED_ROOT_LINKED_LEN - R5_COMPOSED_PROVEN_BODY_UNION_BYTES;

/// Exact total mapped executable RX bytes of `--r5-hw-composed` (`5 * 4096 = 20,480 B`).
pub const R5_COMPOSED_TOTAL_RX_BYTES: u64 = R5_COMPOSED_RX_PAGE_COUNT * PAGE_SIZE;

/// Exact measured uncovered RX bytes of `--r5-hw-composed` (`20,480 - 13,857 = 6,623 B`).
pub const R5_COMPOSED_MEASURED_UNVERIFIED_RX_BYTES: u64 =
    R5_COMPOSED_TOTAL_RX_BYTES - R5_COMPOSED_PROVEN_BODY_UNION_BYTES;

/// Independently frozen absolute uncovered RX byte ceiling for
/// `ReleaseProfile::R5HwComposedAuthorizedNvme` (`8,192 B`, strictly `< 58,007 B` predecessor
/// and `>= 6,623 B` measured).
pub const R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES: u64 = 8_192;

/// Exact static stack bound (bytes) proved for `os_step_root_nvme_auth_exec` (`<= 1,536 B` ABI cap).
pub const R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES: usize = 1_112;

/// Exact caller frame bytes for `os_step_root_nvme_auth_exec` (`frame_bytes = 104`,
/// `live_stack = 152`, `call_overhead = 8`, max child stack = `952` -> `1,112 B`).
pub const R5_COMPOSED_ROOT_FRAME_BYTES: usize = 104;
pub const R5_COMPOSED_ROOT_LIVE_STACK_BYTES: u64 = 152;
pub const R5_COMPOSED_ROOT_ABI_MAX_STACK_BYTES: u64 = 1_536;

/// Exact raw BLAKE3 digest of the `13,891 B` linked root `[0x0020_1000..+13,891)`.
pub const R5_COMPOSED_ROOT_ARTIFACT_BLAKE3: &str =
    "9b009dccdce94dd159413b9f3f9ee94bf67ae81e750ae7cc2349de9e38c887dd";

/// Exact canonical `StoreWorldSsaProgram::ssa_blake3` of `kernels/os/os_step_root_nvme_auth_v2.nssa`.
pub const R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3: &str =
    "e0ab4d7aeb64b231dc01293a01a84a4c7c7c2792ed0f4028a1173a1d8559351e";

/// Exact Page 0 hardware bridge length and runtime loop entry VA for `--r5-hw-composed`.
pub const R5_COMPOSED_BRIDGE_LEN: u64 = 1_417;
pub const R5_COMPOSED_RUNTIME_LOOP_ENTRY_VADDR: u64 = 0x0020_00b1;

/// Exact static PVH memory map constants for consumer-owned `ComposedNvmeBridgeSpec` (ZERO
/// dependency on `noble-lower`).
const R5_COMPOSED_PAGE_TABLES_LEN: u64 = 0x4000;
const R5_COMPOSED_GDT_IDT_VADDR: u64 = 0x0020_9000;
const R5_COMPOSED_GDT_IDT_LEN: u64 = 0x1000;
const R5_COMPOSED_OS_WORLD_VADDR: u64 = 0x0020_a000;
const R5_COMPOSED_IO_BUF_VADDR: u64 = 0x0020_e000;
const R5_COMPOSED_IO_BUF_LEN: u64 = 0x1000;
const R5_COMPOSED_BRIDGE_STATE_VADDR: u64 = 0x0020_f000;
const R5_COMPOSED_BRIDGE_STATE_LEN: u64 = 0x1000;
const R5_COMPOSED_NVME_IOSQ_VADDR: u64 = 0x0021_0000;
const R5_COMPOSED_NVME_IOCQ_VADDR: u64 = 0x0021_1000;
const R5_COMPOSED_NVME_ADMIN_QUEUES_VADDR: u64 = 0x0021_2000;
const R5_COMPOSED_NVME_ADMIN_QUEUES_LEN: u64 = 0x2000;
const R5_COMPOSED_DMA_BUF_VADDR: u64 = 0x0021_4000;
const R5_COMPOSED_DMA_BUF_LEN: u64 = 0x2000;
const R5_COMPOSED_MMIO_PT_POOL_VADDR: u64 = 0x0021_6000;
const R5_COMPOSED_MMIO_PT_POOL_LEN: u64 = 0x4000;
const R5_COMPOSED_STACK_VADDR: u64 = 0x0021_b000;
const R5_COMPOSED_STACK_LEN: u64 = 0x4000;
const R5_COMPOSED_STATE_OFF_NVME_BAR0: u64 = 0x08;
const R5_COMPOSED_STATE_OFF_NVME_DB_STRIDE: u64 = 0x10;

/// Exact compiled-in placement & digest pins for the 4 certified Step 2 child leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct R5ComposedChildSpec {
    pub callee_idx: usize,
    pub impl_id: &'static str,
    pub fn_name: &'static str,
    pub ssa_filename: &'static str,
    pub vaddr: u64,
    pub offset_in_root: usize,
    pub len: u64,
    pub static_stack_bytes: usize,
    pub raw_text_blake3: &'static str,
    pub sw_import_id_hex: &'static str,
    pub canonical_ssa_blake3: &'static str,
}

pub const R5_COMPOSED_CHILDREN: [R5ComposedChildSpec; 4] = [
    R5ComposedChildSpec {
        callee_idx: 0,
        impl_id: "impl_nvme_boot_init",
        fn_name: "os_nvme_boot_init_exec",
        ssa_filename: "os_nvme_boot_init.nssa",
        vaddr: R5_COMPOSED_NVME_BOOT_INIT_VADDR,
        offset_in_root: 2_976,
        len: R5_COMPOSED_NVME_BOOT_INIT_LEN,
        static_stack_bytes: 136,
        raw_text_blake3: "f0e58b3e5688fe1de6573fbf4222a96d429a7edb681194676c08bdda8f3cd572",
        sw_import_id_hex: "b5dfa1b9aec3695efa2fe4786dca79f7faa5b693584b175351a27d6b51cd8b0c",
        canonical_ssa_blake3: "c38f73dd8f598f2c0038cb7082b2c78b00fad2dfcda3d1f51e0610c009a810af",
    },
    R5ComposedChildSpec {
        callee_idx: 1,
        impl_id: "impl_cap_arena",
        fn_name: "os_cap_arena_exec",
        ssa_filename: "os_cap_arena.nssa",
        vaddr: R5_COMPOSED_CAP_ARENA_VADDR,
        offset_in_root: 3_552,
        len: R5_COMPOSED_CAP_ARENA_LEN,
        static_stack_bytes: 632,
        raw_text_blake3: "5415765cbef831462e7d3838cf6491b97d1e65db219ab9689ade11c188ef336c",
        sw_import_id_hex: "301aefa79e6999db425878ded15d017d0e5e6e79db74700de4f49f848891334e",
        canonical_ssa_blake3: "056cf61cec5852e2796f523ec3e7994741e2410ff6a7a54545669b0330ed0ad7",
    },
    R5ComposedChildSpec {
        callee_idx: 2,
        impl_id: "impl_gpu_compositor_auth",
        fn_name: "os_gpu_compositor_auth_exec",
        ssa_filename: "os_gpu_compositor_auth.nssa",
        vaddr: R5_COMPOSED_GPU_AUTH_VADDR,
        offset_in_root: 6_288,
        len: R5_COMPOSED_GPU_AUTH_LEN,
        static_stack_bytes: 952,
        raw_text_blake3: "0831b5144b36eae8ee10bac57e1e9eba047f8f021ef5f6dc49d79e2b8ecd178b",
        sw_import_id_hex: "33c4b15eb15968a6c4cafaa47241f4898e85c85564a5cbc451e6b60da0a6f7ce",
        canonical_ssa_blake3: "00f6971f7a3b3c4087558a4eceda6f634b3f970f49b5c0d0f874ea3cda340791",
    },
    R5ComposedChildSpec {
        callee_idx: 3,
        impl_id: "impl_nvme_queue_v2",
        fn_name: "os_nvme_queue_v2_exec",
        ssa_filename: "os_nvme_queue_v2.nssa",
        vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR,
        offset_in_root: 10_368,
        len: R5_COMPOSED_NVME_QUEUE_V2_LEN,
        static_stack_bytes: 904,
        raw_text_blake3: "5926483ae0bb027588ae80daafd28f728f7ff942577d7fd68441c0e20caad053",
        sw_import_id_hex: "3f367437de8a26b389a69c5f8a210a9663f8140f876eb731b4cb451683016c87",
        canonical_ssa_blake3: "ecaddc94e8dd7c755b5c2ecad5b1a890234c5a97c9d30f540f890aa7a924efa6",
    },
];

/// Authenticated `--r5-hw` predecessor static PVH ELF64 BLAKE3 (`61,440 B` total RX, `3,433 B`
/// proven `os_nvme_queue_exec`, `58,007 B` unverified RX).
pub const R5_HW_PREDECESSOR_IMAGE_BLAKE3: &str =
    "a8af80cd6bb824f78cf5fabb7c1c031972db068698029b6a7d5bf37880000243";

/// Authenticated predecessor `PredecessorBaseline::baseline_blake3` over the `58,007 B` `--r5-hw`
/// baseline for `"r5-hw-composed-authorized-nvme"`.
pub const R5_HW_PREDECESSOR_BASELINE_BLAKE3: &str =
    "defd5cccf1b079d305039f6afbf843344024e95c188293b69376e53b132d03d3";

/// Authenticated predecessor `PredecessorBaseline::baseline_blake3` over the `58,007 B` `--r5-hw`
/// baseline for Step 3 parametric profile `"r5-hw-authorized-nvme-submit"`.
pub const R5_HW_PARAMETRIC_PREDECESSOR_BASELINE_BLAKE3: &str =
    "f69cbc4097bac0ee9775d05e59d8bf19fa4bd7ac6585048a171cf7dcb5ee866b";

/// Total executable kernel RX window (`0x0020_1000..0x0020_5000`, 4 × 4 KiB = `16,384 B`).
pub const R5_COMPOSED_KERNEL_RX_WINDOW_BYTES: u64 = 16_384;

/// Maximum permitted dynamic linked-root byte length (`10,368 + 4,096 = 14,464 B`).
pub const R5_COMPOSED_PARAMETRIC_ROOT_MAX_LINKED_LEN: u64 =
    (COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES) as u64;

/// Fail-closed error code when `r5-hw-authorized-nvme-submit` is invoked without `--candidate-nvme-ssa`.
pub const E_PROFILE_MISSING_CANDIDATE_SSA: &str = "E_PROFILE_MISSING_CANDIDATE_SSA";

/// Fail-closed error code when zero-hint trailing-`0xCC` extraction or inter-function gap validation fails.
pub const E_PROFILE_PARAMETRIC_LAYOUT_INVALID: &str = "E_PROFILE_PARAMETRIC_LAYOUT_INVALID";

fn decode_const_hex_32(hex: &str) -> [u8; 32] {
    let bytes = hex_to_bytes(hex).expect("compiled-in 64-hex BLAKE3 digest must decode");
    bytes
        .try_into()
        .expect("compiled-in BLAKE3 digest must be exactly 32 bytes")
}

/// Decoupled 3-layer behavioral identity derived via `noble_ssa::identity`
/// (`noble-spec/v1`, `noble-contract/v1`, `noble-abi/v1`) — strictly free of candidate SSA or
/// machine-byte hashes at Layers 1–3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedBehavioralIdentity {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub spec_canonical_json: String,
    pub contract_canonical_json: String,
    pub abi_canonical_json: String,
}

fn derive_r5_nvme_behavioral_identity_with(
    capabilities: Vec<String>,
    target: &str,
    max_stack_bytes: u64,
) -> DerivedBehavioralIdentity {
    // Layer 1: Pure behavioral spec AST matching `tools/noble-spec-dossier/freeze-r5-nvme-dossier-v2.mjs`
    // bit-for-bit (exact 4 proved wrapping u64 `NvmeFrozenCase` theorems of `NobleNvmeConnectedE2E`,
    // ZERO candidate SSA hash, ZERO target/ABI/stack fields).
    let pure_spec_ast = serde_json::json!({
        "entry_symbol": "os_nvme_queue_exec",
        "arithmetic_width_bits": 64,
        "counter_difference_semantics": "unsigned_wrapping_u64_sub",
        "queue_size": 16,
        "sq_entry_bytes": 64,
        "cq_entry_bytes": 16,
        "proved_cases": ["submit_full", "submit_accept", "poll_error_cqe", "poll_stale_cqe"],
        "out_of_scope_unproved_cases": ["bad_qsize", "bad_cmd", "bad_op", "poll_ok_sf_zero"],
        "cases": {
            "submit_full": {
                "precond": "Qsize16 && op == 1 && ValidSubmit && u64_sub(submitted, completed) >= 16",
                "return_i64": -97,
                "memory_effect": "unchanged",
            },
            "submit_accept": {
                "precond": "Qsize16 && op == 1 && ValidSubmit && u64_sub(submitted, completed) < 16",
                "return_i64": 0,
                "sq_slot": "sq_tail & 15",
                "cid_rule": "submitted & 0xFFFF",
                "sq_tail_update": "(sq_tail + 1) & 15",
                "submitted_update": "u64_add(submitted, 1)",
                "io_outputs": { "cid_off": 40, "new_tail_off": 48 },
            },
            "poll_error_cqe": {
                "precond": "Qsize16 && op == 2 && (cqe_status & 1) == cq_phase && (cqe_status & 0xFFFE) != 0",
                "return_i64": -96,
                "cq_head_update": "(cq_head + 1) & 15",
                "cq_phase_update": "cq_phase ^ (((cq_head + 1) & 15) == 0 ? 1 : 0)",
                "completed_update": "u64_add(completed, 1)",
                "io_outputs": { "cid_off": 32, "new_head_off": 40, "new_phase_off": 48 },
            },
            "poll_stale_cqe": {
                "precond": "Qsize16 && op == 2 && (cqe_status & 1) != cq_phase",
                "return_i64": 1,
                "memory_effect": "unchanged",
            },
        },
    });
    let spec_layer = compute_spec_id(&pure_spec_ast, "noble-nvme-queue-behavioral-sem/v2")
        .expect("compiled-in NVMe v2 behavioral spec must canonicalize");

    // Layer 2: Portable behavioral contract (ZERO candidate SSA hash, ZERO target/stack leakage).
    let contract_layer = compute_contract_id(&ContractInput {
        spec_id: spec_layer.spec_id.clone(),
        types: serde_json::json!({
            "entry_symbol": "os_nvme_queue_exec",
            "params": [
                { "index": 0, "name": "nvme", "kind": "buf.u8", "min_bytes": 4096, "access": "writable_ram" },
                { "index": 1, "name": "io", "kind": "buf.u8", "min_bytes": 64, "access": "writable_ram" },
                { "index": 2, "name": "op", "kind": "i64" },
                { "index": 3, "name": "arg", "kind": "i64" },
            ],
            "ret": "i64",
        }),
        ownership: serde_json::json!({
            "disjoint_buffers": [["nvme", "io"]],
            "frame_preserved_outside": ["nvme[0..4096)", "io[0..64)"],
            "memory_effect": "ram_only",
        }),
        capabilities,
        sparse_grades: serde_json::json!({
            "termination": "total_bounded_step",
            "mmio_direct": "forbidden",
        }),
        oom_success_region: serde_json::json!("no_dynamic_allocation"),
    })
    .expect("compiled-in NVMe portable contract must canonicalize");

    // Layer 3: Target ABI & stack ceiling bound strictly here (NOT in spec_id or contract_id).
    let abi_layer = compute_abi_id(&AbiInput {
        contract_id: contract_layer.contract_id.clone(),
        target: target.to_string(),
        calling_conv: "sysv_amd64_storeworld_4arg".to_string(),
        max_stack_bytes,
        allowed_clobbers: vec![
            "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags",
        ]
        .into_iter()
        .map(str::to_string)
        .collect(),
    })
    .expect("compiled-in NVMe target ABI must canonicalize");

    DerivedBehavioralIdentity {
        spec_id: decode_const_hex_32(&spec_layer.spec_id),
        contract_id: decode_const_hex_32(&contract_layer.contract_id),
        abi_id: decode_const_hex_32(&abi_layer.abi_id),
        spec_canonical_json: spec_layer.canonical_json,
        contract_canonical_json: contract_layer.canonical_json,
        abi_canonical_json: abi_layer.canonical_json,
    }
}

/// Derive the canonical 4-layer behavioral `(spec_id, contract_id, abi_id)` for
/// `os_nvme_queue_exec` aligned bit-for-bit with the independently frozen Dual-Spec Dossier v2
/// `tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json`.
pub fn derive_r5_nvme_behavioral_identity() -> DerivedBehavioralIdentity {
    derive_r5_nvme_behavioral_identity_with(
        vec![
            "nvme.queue.ram_state".to_string(),
            "nvme.queue.io_mailbox".to_string(),
        ],
        "x86_64-sysv-pvh",
        R5_NVME_STATIC_STACK_BOUND_BYTES as u64,
    )
}

fn derive_r5_gpu_pre_dossier_identity_with(
    capabilities: Vec<String>,
    target: &str,
    max_stack_bytes: u64,
) -> DerivedBehavioralIdentity {
    // Frozen 4-layer behavioral GPU identity matching `tools/noble-spec-dossier/dossiers/r5-gpu-compositor.v1.json`
    // bit-for-bit (all 6 proved `GpuFrozenCase` cases of `NobleGpuConnectedE2E`). Strictly free of
    // candidate SSA hash (`R5_GPU_CANONICAL_SSA_BLAKE3`) and target/stack leakage at Layers 1–2.
    let pure_spec_ast = serde_json::json!({
        "arithmetic_width_bits": 64,
        "cases": {
            "composite_accept": {
                "fb_pixel_fill": "for r in 0..sh_u8, c in 0..sw_u8: u32 at disp + 1088 + ((((sy+r)<<4)+(sx+c))<<2) & 0x3FC <- new_rgba",
                "frame_seq_update": "u64_add(frame_seq, 1) at disp + 40",
                "precond": "op == 2 && slot < 8 && s_active == 1 && s_owner == caller_sip",
                "return_i64": "u64_mul(sw_u8, sh_u8)",
                "surface_rgba_update": "new_rgba = a1 & 0xFFFFFFFF at disp + 64 + 64 * slot + 48",
            },
            "composite_denied": {
                "memory_effect": "unchanged",
                "precond": "op == 2 && !(slot < 8 && s_active == 1 && s_owner == caller_sip)",
                "return_i64": -30,
            },
            "create_accept": {
                "header_updates": {
                    "fb_height": 16,
                    "fb_width": 16,
                    "surface_count": "u64_add(sc0, s_active == 0 ? 1 : 0)",
                },
                "precond": "op == 1 && slot < 8 && valid_rect_16x16(x, y, w, h) && (s_active == 0 || s_owner == req_owner)",
                "return_i64": 0,
                "surface_slot_update": "disp + 64 + 64 * slot <- (1, req_owner, x, y, w, h, rgba & 0xFFFFFFFF, z)",
            },
            "create_denied": {
                "memory_effect": "unchanged",
                "precond": "op == 1 && slot < 8 && valid_rect_16x16(x, y, w, h) && s_active != 0 && s_owner != req_owner",
                "return_i64": -30,
            },
            "create_oob": {
                "memory_effect": "unchanged",
                "precond": "op == 1 && !(slot < 8 && valid_rect_16x16(x, y, w, h))",
                "return_i64": -90,
            },
            "invalid_op": {
                "memory_effect": "unchanged",
                "precond": "op != 1 && op != 2 && op != 3 && op != 4",
                "return_i64": -2,
            },
        },
        "entry_symbol": "os_gpu_compositor_exec",
        "fb_dim": 16,
        "fb_tile_bytes": 1024,
        "fb_tile_offset": 1088,
        "max_surfaces": 8,
        "out_of_scope_unproved_cases": ["submit_gpu_job", "migrate_surface_snapshot"],
        "proved_cases": [
            "create_oob",
            "create_denied",
            "create_accept",
            "composite_denied",
            "composite_accept",
            "invalid_op",
        ],
        "surface_entry_bytes": 64,
    });
    let spec_layer = compute_spec_id(&pure_spec_ast, "noble-gpu-compositor-behavioral-sem/v1")
        .expect("compiled-in GPU behavioral spec must canonicalize");

    let contract_layer = compute_contract_id(&ContractInput {
        spec_id: spec_layer.spec_id.clone(),
        types: serde_json::json!({
            "entry_symbol": "os_gpu_compositor_exec",
            "params": [
                { "index": 0, "name": "disp", "kind": "buf.u8", "min_bytes": 4096, "access": "writable_ram" },
                { "index": 1, "name": "io", "kind": "buf.u8", "min_bytes": 64, "access": "writable_ram" },
                { "index": 2, "name": "op", "kind": "i64" },
                { "index": 3, "name": "arg", "kind": "i64" },
            ],
            "ret": "i64",
        }),
        ownership: serde_json::json!({
            "disjoint_buffers": [["disp", "io"]],
            "frame_preserved_outside": ["disp[0..4096)", "io[0..64)"],
            "memory_effect": "ram_only",
        }),
        capabilities,
        sparse_grades: serde_json::json!({
            "termination": "total_bounded_step",
            "mmio_direct": "forbidden",
        }),
        oom_success_region: serde_json::json!("no_dynamic_allocation"),
    })
    .expect("compiled-in GPU pre-dossier portable contract must canonicalize");

    let abi_layer = compute_abi_id(&AbiInput {
        contract_id: contract_layer.contract_id.clone(),
        target: target.to_string(),
        calling_conv: "sysv_amd64_storeworld_4arg".to_string(),
        max_stack_bytes,
        allowed_clobbers: vec![
            "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags",
        ]
        .into_iter()
        .map(str::to_string)
        .collect(),
    })
    .expect("compiled-in GPU pre-dossier target ABI must canonicalize");

    DerivedBehavioralIdentity {
        spec_id: decode_const_hex_32(&spec_layer.spec_id),
        contract_id: decode_const_hex_32(&contract_layer.contract_id),
        abi_id: decode_const_hex_32(&abi_layer.abi_id),
        spec_canonical_json: spec_layer.canonical_json,
        contract_canonical_json: contract_layer.canonical_json,
        abi_canonical_json: abi_layer.canonical_json,
    }
}

/// Derive the candidate-agnostic pre-dossier 4-layer identity for `os_gpu_compositor_exec`.
///
/// Honest disclosure: the full GPU behavioral Dual-Spec Dossier is deferred until GPU connected
/// `evalStoreWorldProg` proof work begins; `ReleaseProfile::R5HwFull` remains honestly denied
/// with [`E_PROFILE_MISSING_CONNECTED_OBLIGATION`].
pub fn derive_r5_gpu_pre_dossier_identity() -> DerivedBehavioralIdentity {
    derive_r5_gpu_pre_dossier_identity_with(
        vec![
            "gpu.compositor.disp_state".to_string(),
            "gpu.compositor.io_mailbox".to_string(),
        ],
        "x86_64-sysv-pvh",
        R5_GPU_STATIC_STACK_BOUND_BYTES as u64,
    )
}

fn derive_r5_composed_auth_nvme_behavioral_identity_with(
    capabilities: Vec<String>,
    target: &str,
    max_stack_bytes: u64,
) -> DerivedBehavioralIdentity {
    // Layer 1: Pure behavioral spec AST matching `tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json`
    // bit-for-bit (all 12 rows of the composed authorized NVMe decision table; ZERO candidate SSA
    // hash, ZERO target/ABI/stack fields).
    let pure_spec_ast = serde_json::json!({
        "arithmetic_width_bits": 64,
        "blk_scheme_id": 5,
        "counter_difference_semantics": "unsigned_wrapping_u64_sub",
        "cqe_status_width_bits": 16,
        "decision_table": [
            {
                "bridge_pre_root_write_footprint": "none",
                "cap_check_ok": false,
                "case": "bad_event",
                "device_notified": "none",
                "guard": "event != 3 (outside nvme_event_3_dispatch_only scope)",
                "queue_accepted": false,
                "queue_child_invoked": false,
                "rc": -2,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "sub_op==2 ? poll_cqe_16b_slot(cq_head&15) : none",
                "cap_check_ok": false,
                "case": "unbooted",
                "device_notified": "none",
                "guard": "event == 3 && !booted",
                "queue_accepted": false,
                "queue_child_invoked": false,
                "rc": -30,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "none",
                "cap_check_ok": false,
                "case": "invalid_sub_op",
                "device_notified": "none",
                "guard": "event == 3 && booted && sub_op not in {1, 2}",
                "queue_accepted": false,
                "queue_child_invoked": false,
                "rc": -2,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "sub_op==2 ? poll_cqe_16b_slot(cq_head&15) : none",
                "cap_check_ok": false,
                "case": "stale_or_revoked_cap",
                "device_notified": "none",
                "guard": "!(cap_live && !cap_revoked && cap_slot_valid && req_epoch == cap_epoch && cap_scheme == 5)",
                "queue_accepted": false,
                "queue_child_invoked": false,
                "rc": -30,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "none",
                "cap_check_ok": false,
                "case": "submit_flush_requires_write",
                "device_notified": "none",
                "guard": "sub_op == 1 && opcode == 0 && (cap_rights & 2) != 2",
                "queue_accepted": false,
                "queue_child_invoked": false,
                "rc": -30,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "sub_op==2 ? poll_cqe_16b_slot(cq_head&15) : none",
                "cap_check_ok": false,
                "case": "insufficient_rights",
                "device_notified": "none",
                "guard": "(cap_rights & req_right) != req_right && !(sub_op == 1 && opcode == 0)",
                "queue_accepted": false,
                "queue_child_invoked": false,
                "rc": -30,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "none",
                "cap_check_ok": true,
                "case": "submit_bad_cmd",
                "device_notified": "none",
                "guard": "sub_op == 1 && cap_check_ok && !(opcode in {0,1,2} && nsid == 1 && prp1 % 4096 == 0 && 1 <= nlb <= 8 && slba <= max_lba && nlb <= max_lba - slba)",
                "queue_accepted": false,
                "queue_child_invoked": true,
                "rc": -95,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "none",
                "cap_check_ok": true,
                "case": "submit_full",
                "device_notified": "none",
                "guard": "sub_op == 1 && cap_check_ok && valid_cmd && u64_sub(submitted, completed) >= 16",
                "queue_accepted": false,
                "queue_child_invoked": true,
                "rc": -97,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "none",
                "cap_check_ok": true,
                "case": "submit_accept",
                "device_notified": "sq1_tail_doorbell",
                "guard": "sub_op == 1 && cap_check_ok && valid_cmd && u64_sub(submitted, completed) < 16",
                "queue_accepted": true,
                "queue_child_invoked": true,
                "rc": 0,
                "root_nvme_write_footprint": "sqe_64b_slot(sq_tail&15)_and_sq_header",
            },
            {
                "bridge_pre_root_write_footprint": "poll_cqe_16b_slot(cq_head&15)",
                "cap_check_ok": true,
                "case": "poll_stale_cqe",
                "device_notified": "none",
                "guard": "sub_op == 2 && cap_check_ok && (cqe_status & 1) != cq_phase",
                "queue_accepted": false,
                "queue_child_invoked": true,
                "rc": 1,
                "root_nvme_write_footprint": "none",
            },
            {
                "bridge_pre_root_write_footprint": "poll_cqe_16b_slot(cq_head&15)",
                "cap_check_ok": true,
                "case": "poll_error_cqe",
                "device_notified": "cq1_head_doorbell",
                "guard": "sub_op == 2 && cap_check_ok && (cqe_status & 1) == cq_phase && ((cqe_status >> 1) & 0x7fff) != 0",
                "queue_accepted": true,
                "queue_child_invoked": true,
                "rc": -96,
                "root_nvme_write_footprint": "cq_header_only",
            },
            {
                "bridge_pre_root_write_footprint": "poll_cqe_16b_slot(cq_head&15)",
                "cap_check_ok": true,
                "case": "poll_ok_sf_zero",
                "device_notified": "cq1_head_doorbell",
                "guard": "sub_op == 2 && cap_check_ok && (cqe_status & 1) == cq_phase && ((cqe_status >> 1) & 0x7fff) == 0",
                "queue_accepted": true,
                "queue_child_invoked": true,
                "rc": 0,
                "root_nvme_write_footprint": "cq_header_only",
            },
        ],
        "dispatch_scope": "nvme_event_3_dispatch_only",
        "distinct_observations": [
            "cap_check_ok",
            "queue_child_invoked",
            "queue_accepted",
            "device_notified",
            "bridge_pre_root_write_footprint",
            "root_nvme_write_footprint",
        ],
        "frame_conditions": {
            "denial_preserves_nvme_subarena_from_root_entry": true,
            "poll_cqe_bridge_ingress_scoped_to_16b_slot_before_root_entry": true,
            "poll_cqe_ingress_slot_formula": "nvme_state + 1088 + 16 * (cq_head & 15), len=16",
            "unauthorized_path_forbids_sq1_and_cq1_doorbell": true,
        },
        "input_domain_invariants": {
            "cq_phase_range": "0_or_1",
            "cqe_status_type": "uint16_only_0_to_65535",
            "opcode_type": "uint8_integer_only_0_to_255",
            "sq_tail_and_cq_head_range": "0_to_15",
        },
        "nvme_event_id": 3,
        "out_of_scope_events_note": "event=0 (boot) and event=1 (cap_arena mint/attenuate/revoke) are governed by their separate contracts; any non-3 event supplied to this NVMe dispatch contract resolves to bad_event (-2).",
        "queue_depth_limit": 16,
        "right_policy": {
            "poll_sub_op_2": 1,
            "submit_opcode_0_flush": 2,
            "submit_opcode_1_write": 2,
            "submit_opcode_2_read": 1,
            "submit_other_opcode_default_right": 1,
        },
        "root_entry_symbol": "os_step_root_nvme_auth_exec",
        "state_transitions": {
            "all_other_outcomes": "state_unchanged_from_root_entry",
            "poll_consumed": {
                "completed_increment": 1,
                "completed_next": "u64_add(completed, 1)",
                "cq_head_increment": 1,
                "cq_head_next": "(cq_head + 1) & 15",
                "cq_phase_next": "cq_phase ^ (cq_head_next == 0 ? 1 : 0)",
                "outcomes": ["poll_error_cqe", "poll_ok_sf_zero"],
                "sq_tail_next": "sq_tail",
                "submitted_next": "submitted",
            },
            "submit_accept": {
                "completed_next": "completed",
                "cq_head_next": "cq_head",
                "cq_phase_next": "cq_phase",
                "sq_tail_increment": 1,
                "sq_tail_next": "(sq_tail + 1) & 15",
                "sqe_cdw0": "(((submitted & 0xffff) << 16) | opcode) & 0xffffffff",
                "sqe_cdw12": "nlb - 1",
                "sqe_nsid": "nsid",
                "sqe_prp1": "prp1",
                "sqe_slba": "slba",
                "sqe_slot": "sq_tail & 15",
                "submitted_increment": 1,
                "submitted_next": "u64_add(submitted, 1)",
            },
        },
        "submit_cmd_constraints": {
            "lba_bounds": "slba <= max_lba && nlb <= max_lba - slba",
            "nlb_max": 8,
            "nlb_min": 1,
            "prp1_alignment_bytes": 4096,
            "required_nsid": 1,
            "valid_opcodes": [0, 1, 2],
        },
        "write_layout": {
            "cqe_base_offset": 1088,
            "cqe_len_bytes": 16,
            "cqe_offset_formula": "1088 + 16 * (cq_head & 15), len=16",
            "cqe_ring_slots": 16,
            "cqe_stride_bytes": 16,
            "sqe_base_offset": 64,
            "sqe_len_bytes": 64,
            "sqe_offset_formula": "64 + 64 * (sq_tail & 15), len=64",
            "sqe_ring_slots": 16,
            "sqe_stride_bytes": 64,
        },
    });
    let spec_layer = compute_spec_id(&pure_spec_ast, "noble-composed-auth-nvme-behavioral-sem/v1")
        .expect("compiled-in composed authorized NVMe behavioral spec must canonicalize");

    // Layer 2: Portable behavioral contract (ZERO candidate SSA hash, ZERO target/stack leakage).
    let contract_layer = compute_contract_id(&ContractInput {
        spec_id: spec_layer.spec_id.clone(),
        types: serde_json::json!({
            "entry_symbol": "os_step_root_nvme_auth_exec",
            "params": [
                { "access": "writable_ram_partitioned", "index": 0, "kind": "buf.u8", "min_bytes": 16384, "name": "world" },
                { "access": "writable_ram_mailbox", "index": 1, "kind": "buf.u8", "min_bytes": 128, "name": "io" },
                { "index": 2, "kind": "i64", "name": "event" },
                { "index": 3, "kind": "i64", "name": "arg" },
            ],
            "ret": "i64",
        }),
        ownership: serde_json::json!({
            "disjoint_buffers": [["world", "io"]],
            "frame_preserved_outside": ["world[0..16384)", "io[0..128)"],
            "memory_effect": "ram_only_root_plus_checked_bridge_mmio_and_16b_poll_cqe_ingress",
            "protected_subarenas": {
                "cap_arena": { "base": "world", "len": 2048, "offset": 0, "owner": "os_cap_arena_exec" },
                "gpu_disp": { "base": "world", "len": 4096, "offset": 4096, "owner": "os_gpu_compositor_auth_exec" },
                "nvme_state": { "base": "world", "len": 4096, "offset": 8192, "owner": "os_nvme_queue_exec_and_boot_init" },
            },
        }),
        capabilities,
        sparse_grades: serde_json::json!({
            "bridge_direct_subsystem_edges": "zero",
            "direct_mmio_in_root": "forbidden",
            "termination": "total_bounded_step",
        }),
        oom_success_region: serde_json::json!("no_dynamic_allocation"),
    })
    .expect("compiled-in composed authorized NVMe contract must canonicalize");

    // Layer 3: Target ABI & stack ceiling bound strictly here (NOT in spec_id or contract_id).
    let abi_layer = compute_abi_id(&AbiInput {
        contract_id: contract_layer.contract_id.clone(),
        target: target.to_string(),
        calling_conv: "sysv_amd64_storeworld_4arg_composed_root".to_string(),
        max_stack_bytes,
        allowed_clobbers: vec![
            "r10", "r11", "r8", "r9", "rax", "rcx", "rdi", "rdx", "rflags", "rsi",
        ]
        .into_iter()
        .map(str::to_string)
        .collect(),
    })
    .expect("compiled-in composed authorized NVMe target ABI must canonicalize");

    DerivedBehavioralIdentity {
        spec_id: decode_const_hex_32(&spec_layer.spec_id),
        contract_id: decode_const_hex_32(&contract_layer.contract_id),
        abi_id: decode_const_hex_32(&abi_layer.abi_id),
        spec_canonical_json: spec_layer.canonical_json,
        contract_canonical_json: contract_layer.canonical_json,
        abi_canonical_json: abi_layer.canonical_json,
    }
}

/// Derive the canonical 4-layer behavioral `(spec_id, contract_id, abi_id)` for
/// `os_step_root_nvme_auth_exec` aligned bit-for-bit with the human-approved frozen dossier
/// `tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json`.
pub fn derive_r5_composed_auth_nvme_behavioral_identity() -> DerivedBehavioralIdentity {
    derive_r5_composed_auth_nvme_behavioral_identity_with(
        vec![
            "os.cap_arena.check_op2_permit_producer".to_string(),
            "os.nvme.boot_init.event0_only".to_string(),
            "os.nvme.queue.permit_consumer_arg3".to_string(),
        ],
        "x86_64-sysv-pvh",
        R5_COMPOSED_ROOT_ABI_MAX_STACK_BYTES,
    )
}

/// Compiled-in product release profiles enforced by `noble-pcc verify-release-profile`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReleaseProfile {
    /// Connected NVMe R5-HW static PVH profile: Verus boot & page-table audit + connected
    /// `os_nvme_queue_exec` (`0x0020_d000`, `3,433 B`) + frozen `58,007 B` uncovered RX ceiling.
    /// Live admission replays `BoundObligation::for_store_world_connected_nvme` checking
    /// `consumer_sw_pcc_sound_connected_e2e`.
    R5HwNvmeConnected,
    /// Full R5-HW static PVH profile: requires BOTH connected NVMe AND connected GPU
    /// (`os_gpu_compositor_exec`, `0x0020_e000`, `4,070 B`) — honestly denies with
    /// `E_PROFILE_MISSING_CONNECTED_OBLIGATION` until GPU also has a connected proof!
    R5HwFull,
    /// Discriminating fail-closed negative-control profile: pairs the exact `R5HwNvmeConnected`
    /// requirement with ONLY generic `StoreWorld` byte-refinement evidence (`for_store_world_ssa`)
    /// on the identical 3,433 NVMe bytes — MUST ALWAYS DENY with
    /// `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE`!
    R5HwNvmeGenericBytesOnly,
    /// Step 2 Wave 3 shipping composed authorized NVMe PVH profile (`--r5-hw-composed`):
    /// binds ALL 5 independent witnesses (Verus static PVH boot/PT audit, hardened composed NVMe
    /// bridge audit, permit-aware 5-node `CertifiedRootGraph` + `ExactImportCatalog`, triple-kernel
    /// Lean 4.35 `NobleComposedNvmeAuthE2E` + 4 live children, and dual-gate monotonic RX ratchet
    /// reducing `58,007 B -> 6,623 B <= 8,192 B`) on ONE immutable `LoaderImage<StaticPvh>`.
    R5HwComposedAuthorizedNvme,
    /// Step 3 candidate-parametric composed authorized NVMe PVH profile
    /// (`r5-hw-authorized-nvme-submit`): enables `CandidatePinPolicy::BehavioralContractOnly`
    /// STRICTLY for this profile, backed by Option A pure reflective Lean 4.35 certification
    /// (`NobleNvmeQueueReflectiveSem.composed_nvme_auth_e2e_parametric_certified_budget1536`),
    /// zero-hint trailing-`0xCC` extraction, dynamic `StaticPvhBootLayout`, dynamic stack budget
    /// (`cand_child_stack <= 1,376 B`, `root_peak_stack <= 1,536 B`), untouched pinned dossier
    /// (`c2ab0f53...`) + detached approval (`6a36014a...`), and all 5 witnesses on ONE immutable
    /// `LoaderImage<StaticPvh>`.
    R5HwAuthorizedNvmeSubmit,
}

impl ReleaseProfile {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "r5-hw-nvme-connected" => Ok(Self::R5HwNvmeConnected),
            "r5-hw-full" => Ok(Self::R5HwFull),
            "r5-hw-nvme-generic-bytes-only" => Ok(Self::R5HwNvmeGenericBytesOnly),
            "r5-hw-composed-authorized-nvme" => Ok(Self::R5HwComposedAuthorizedNvme),
            "r5-hw-authorized-nvme-submit" => Ok(Self::R5HwAuthorizedNvmeSubmit),
            other => Err(PccElfError::new(
                "E_USAGE",
                format!(
                    "unsupported --profile `{other}` (expected `r5-hw-nvme-connected`, `r5-hw-full`, `r5-hw-nvme-generic-bytes-only`, `r5-hw-composed-authorized-nvme`, or `r5-hw-authorized-nvme-submit`)"
                ),
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::R5HwNvmeConnected => "r5-hw-nvme-connected",
            Self::R5HwFull => "r5-hw-full",
            Self::R5HwNvmeGenericBytesOnly => "r5-hw-nvme-generic-bytes-only",
            Self::R5HwComposedAuthorizedNvme => "r5-hw-composed-authorized-nvme",
            Self::R5HwAuthorizedNvmeSubmit => "r5-hw-authorized-nvme-submit",
        }
    }

    /// Return the compiled-in, non-empty profile specification with fixed R5 boot geometry,
    /// required kernel entries (all strictly [`CandidatePinPolicy::PinnedCandidate`]), true
    /// 4-layer behavioral `(spec_id, contract_id, abi_id)`, and frozen absolute uncovered RX
    /// byte ceiling.
    pub fn compiled_spec(self) -> CompiledReleaseProfile {
        let nvme_id = derive_r5_nvme_behavioral_identity();
        let nvme_entry = ProfileEntry {
            entry_symbol: "os_nvme_queue_exec".to_string(),
            entry_vaddr: R5_NVME_VADDR,
            expected_len: R5_NVME_LEN,
            expected_spec_id: nvme_id.spec_id,
            expected_contract_id: nvme_id.contract_id,
            expected_abi_id: nvme_id.abi_id,
            candidate_pin: CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3: decode_const_hex_32(R5_NVME_CANONICAL_SSA_BLAKE3),
                expected_artifact_blake3: decode_const_hex_32(R5_NVME_ARTIFACT_BLAKE3),
            },
            required_source_observation_model: "noble-storeworld-ssa".to_string(),
            required_target_observation_model: "x86_64-sysv-pvh".to_string(),
            required_composition_theorem: "consumer_sw_pcc_sound_connected_e2e".to_string(),
            required_assumptions: vec![
                "single-core-if=0".to_string(),
                "nvme-controller-phase-compliance".to_string(),
                "wx-4kib-pvh-loader".to_string(),
            ],
            connected_proof_available: true,
            missing_obligation_reason: None,
        };

        match self {
            Self::R5HwNvmeConnected | Self::R5HwNvmeGenericBytesOnly => CompiledReleaseProfile {
                profile: self,
                boot_entry_vaddr: R5_BOOT_ENTRY,
                pml4_vaddr: R5_PML4_VADDR,
                guard_vaddr: R5_GUARD_VADDR,
                max_unverified_rx_bytes: R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES,
                entries: vec![nvme_entry],
            },
            Self::R5HwFull => {
                // Frozen 4-layer GPU behavioral identity matching
                // `tools/noble-spec-dossier/dossiers/r5-gpu-compositor.v1.json` bit-for-bit
                // (`spec_id = c71ae0ed...`, `contract_id = befe3872...`, `abi_id = 8f5ec2a3...`).
                let gpu_id = derive_r5_gpu_pre_dossier_identity();
                let gpu_entry = ProfileEntry {
                    entry_symbol: "os_gpu_compositor_exec".to_string(),
                    entry_vaddr: R5_GPU_VADDR,
                    expected_len: R5_GPU_LEN,
                    expected_spec_id: gpu_id.spec_id,
                    expected_contract_id: gpu_id.contract_id,
                    expected_abi_id: gpu_id.abi_id,
                    candidate_pin: CandidatePinPolicy::PinnedCandidate {
                        expected_canonical_ssa_blake3: decode_const_hex_32(
                            R5_GPU_CANONICAL_SSA_BLAKE3,
                        ),
                        expected_artifact_blake3: decode_const_hex_32(R5_GPU_ARTIFACT_BLAKE3),
                    },
                    required_source_observation_model: "noble-storeworld-ssa".to_string(),
                    required_target_observation_model: "x86_64-sysv-pvh".to_string(),
                    required_composition_theorem: CONNECTED_GPU_E2E_THEOREM.to_string(),
                    required_assumptions: vec![
                        "single-core-if=0".to_string(),
                        "ring0-authenticated-caller-cap".to_string(),
                        "wx-4kib-pvh-loader".to_string(),
                    ],
                    connected_proof_available: true,
                    missing_obligation_reason: None,
                };
                CompiledReleaseProfile {
                    profile: self,
                    boot_entry_vaddr: R5_BOOT_ENTRY,
                    pml4_vaddr: R5_PML4_VADDR,
                    guard_vaddr: R5_GUARD_VADDR,
                    max_unverified_rx_bytes: R5_HW_FULL_MAX_UNVERIFIED_RX_BYTES,
                    entries: vec![nvme_entry, gpu_entry],
                }
            }
            Self::R5HwComposedAuthorizedNvme => {
                let composed_id = derive_r5_composed_auth_nvme_behavioral_identity();
                let root_entry = ProfileEntry {
                    entry_symbol: "os_step_root_nvme_auth_exec".to_string(),
                    entry_vaddr: R5_COMPOSED_ROOT_VADDR,
                    expected_len: R5_COMPOSED_ROOT_LINKED_LEN,
                    expected_spec_id: composed_id.spec_id,
                    expected_contract_id: composed_id.contract_id,
                    expected_abi_id: composed_id.abi_id,
                    candidate_pin: CandidatePinPolicy::PinnedCandidate {
                        expected_canonical_ssa_blake3: decode_const_hex_32(
                            R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3,
                        ),
                        expected_artifact_blake3: decode_const_hex_32(
                            R5_COMPOSED_ROOT_ARTIFACT_BLAKE3,
                        ),
                    },
                    required_source_observation_model: "noble-storeworld-ssa".to_string(),
                    required_target_observation_model: "x86_64-sysv-pvh".to_string(),
                    required_composition_theorem: COMPOSED_NVME_AUTH_E2E_THEOREM.to_string(),
                    required_assumptions: COMPOSED_NVME_AUTH_E2E_ASSUMPTIONS
                        .iter()
                        .map(|s| (*s).to_string())
                        .collect(),
                    connected_proof_available: true,
                    missing_obligation_reason: None,
                };
                CompiledReleaseProfile {
                    profile: self,
                    boot_entry_vaddr: R5_COMPOSED_BOOT_ENTRY,
                    pml4_vaddr: R5_COMPOSED_PML4_VADDR,
                    guard_vaddr: R5_COMPOSED_GUARD_VADDR,
                    max_unverified_rx_bytes: R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES,
                    entries: vec![root_entry],
                }
            }
            Self::R5HwAuthorizedNvmeSubmit => {
                let composed_id = derive_r5_composed_auth_nvme_behavioral_identity();
                let root_entry = ProfileEntry {
                    entry_symbol: "os_step_root_nvme_auth_exec".to_string(),
                    entry_vaddr: R5_COMPOSED_ROOT_VADDR,
                    expected_len: R5_COMPOSED_PARAMETRIC_ROOT_MAX_LINKED_LEN,
                    expected_spec_id: composed_id.spec_id,
                    expected_contract_id: composed_id.contract_id,
                    expected_abi_id: composed_id.abi_id,
                    candidate_pin: CandidatePinPolicy::BehavioralContractOnly,
                    required_source_observation_model: "noble-storeworld-ssa".to_string(),
                    required_target_observation_model: "x86_64-sysv-pvh".to_string(),
                    required_composition_theorem: COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM.to_string(),
                    required_assumptions: COMPOSED_NVME_AUTH_PARAMETRIC_ASSUMPTIONS
                        .iter()
                        .map(|s| (*s).to_string())
                        .collect(),
                    connected_proof_available: true,
                    missing_obligation_reason: None,
                };
                CompiledReleaseProfile {
                    profile: self,
                    boot_entry_vaddr: R5_COMPOSED_BOOT_ENTRY,
                    pml4_vaddr: R5_COMPOSED_PML4_VADDR,
                    guard_vaddr: R5_COMPOSED_GUARD_VADDR,
                    max_unverified_rx_bytes: R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES,
                    entries: vec![root_entry],
                }
            }
        }
    }
}

/// Compiled-in static PVH release profile specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledReleaseProfile {
    pub profile: ReleaseProfile,
    pub boot_entry_vaddr: u64,
    pub pml4_vaddr: u64,
    pub guard_vaddr: u64,
    pub max_unverified_rx_bytes: u64,
    pub entries: Vec<ProfileEntry>,
}

/// CLI/library arguments for `noble-pcc verify-release-profile`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyReleaseProfileArgs {
    pub profile: ReleaseProfile,
    pub elf_path: PathBuf,
    pub require_live_replay: bool,
    pub ssa_path: Option<PathBuf>,
    pub candidate_nvme_ssa_path: Option<PathBuf>,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub olean_dir: Option<PathBuf>,
    pub timeout_ms: u64,
    pub generation: u64,
    pub trust: LeanTrustOptions,
}

/// Verus-verified initial embedded page-table & boot facts reported by `verify-release-profile`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileBootAuditSummary {
    pub boot_entry_vaddr: u64,
    pub xen_phys32_entry: u32,
    pub pml4_vaddr: u64,
    pub guard_vaddr: u64,
    pub pt_load_count: u16,
    pub table_pages_visited: u16,
    pub present_2m_leaves: u16,
    pub present_4k_leaves: u16,
    pub exec_leaf_count: u16,
    pub writable_leaf_count: u16,
    pub initial_embedded_mappings_only: bool,
}

/// Per-slot verification summary inside [`ReleaseProfileReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileEntrySummary {
    pub entry_symbol: String,
    pub entry_vaddr: u64,
    pub file_offset: u64,
    pub len: u64,
    pub range_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub canonical_ssa_blake3: String,
    pub source_observation_model: String,
    pub target_observation_model: String,
    pub composition_theorem: String,
    pub live_replayed: bool,
    pub release_receipt_blake3: Option<String>,
}

/// Summary of the permit-aware 5-node [`CertifiedRootGraph`] emitted inside
/// [`ReleaseProfileReport`] for Step 2 composed release profiles.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileRootGraphSummary {
    pub graph_blake3: String,
    pub linkset_blake3: String,
    pub policy_blake3: String,
    pub root_impl_id: String,
    pub root_entry_vaddr: u64,
    pub node_count: usize,
    pub edge_count: usize,
    pub verified_three_way_sites: usize,
    pub required_services_verified: usize,
    pub proven_body_union_bytes: u64,
    pub root_padding_bytes: u64,
    pub root_peak_stack_bytes: u64,
    pub admitted: bool,
}

/// Summary of the hardened composed NVMe hardware-bridge audit ([`ComposedNvmeBridgeReceipt`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileComposedBridgeSummary {
    pub receipt_blake3: String,
    pub elf_e_entry: u64,
    pub derived_mode64_entry_vaddr: u64,
    pub derived_cr3_pml4_vaddr: u64,
    pub derived_idt_vector_count: usize,
    pub boot_mmio_mapper_audited: bool,
    pub boot_region_unreachable_from_runtime: bool,
    pub runtime_loop_entry_vaddr: u64,
    pub os_step_vaddr: u64,
    pub decoded_bridge_insns: usize,
    pub boot_insns: usize,
    pub runtime_insns: usize,
    pub idt_handler_insns: usize,
    pub verified_helper_count: usize,
    pub verified_submit_tx_count: usize,
    pub verified_poll_tx_count: usize,
    pub bridge_to_root_edges: usize,
    pub bridge_to_nonroot_subsystem_edges: usize,
    pub total_exec_mapped_bytes: u64,
    pub proven_body_bytes: u64,
    pub unverified_rx_bytes: u64,
}

/// Summary of the dual-gate monotonic RX ratchet verdict ([`RatchetVerdict`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileRatchetSummary {
    pub verdict_blake3: String,
    pub profile_id: String,
    pub predecessor_baseline_blake3: String,
    pub predecessor_image_blake3: String,
    pub predecessor_unverified_rx_bytes: u64,
    pub candidate_unverified_rx_bytes: u64,
    pub frozen_ceiling: u64,
    pub delta_vs_predecessor: i64,
    pub strict_reduction_satisfied: bool,
    pub bridge_to_nonroot_subsystem_edges: usize,
}

/// Per-child certified leaf summary emitted inside [`ReleaseProfileReport`] for composed profiles.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileChildEntrySummary {
    pub impl_id: String,
    pub fn_name: String,
    pub sw_import_id: String,
    pub entry_vaddr: u64,
    pub offset_in_root: usize,
    pub len: u64,
    pub raw_text_blake3: String,
    pub canonical_ssa_blake3: String,
    pub static_stack_bound_bytes: usize,
    pub live_replayed: bool,
    pub release_receipt_blake3: Option<String>,
}

/// Explicitly disclosed hardware/VMM assumption entry carried from [`ComposedNvmeBridgeReceipt`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileHardwareAssumption {
    pub id: String,
    pub category: String,
    pub statement: String,
}

/// Canonical JSON report emitted by `noble-pcc verify-release-profile`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileReport {
    pub schema: String,
    pub profile: String,
    pub status: String,
    pub passed: bool,
    pub admitted: bool,
    pub live_replayed: bool,
    pub authority_mode: String,
    pub image_blake3: String,
    pub image_generation: u64,
    pub admitted_os_image_digest: Option<String>,
    pub boot_audit: ReleaseProfileBootAuditSummary,
    pub total_exec_rx_bytes: u64,
    pub covered_rx_bytes: u64,
    pub unverified_rx_bytes: u64,
    pub max_unverified_rx_bytes: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trailing_0xcc_padding_bytes: Option<u64>,
    pub entries: Vec<ReleaseProfileEntrySummary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dossier_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dossier_approval_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release_receipt: Option<serde_json::Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub certified_root_graph: Option<ReleaseProfileRootGraphSummary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub composed_bridge_audit: Option<ReleaseProfileComposedBridgeSummary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ratchet_verdict: Option<ReleaseProfileRatchetSummary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub child_entries: Option<Vec<ReleaseProfileChildEntrySummary>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hardware_assumptions: Option<Vec<ReleaseProfileHardwareAssumption>>,
}

/// Execute `noble-pcc verify-release-profile`:
/// 1. Validates the static PVH ELF via [`LoaderImage<StaticPvh>::from_bytes`],
/// 2. Runs the Verus-verified fixed-profile R5 boot & initial embedded page-table auditor
///    (`audit_r5_boot_bound()`),
/// 3. Extracts every compiled-in [`ProfileEntry`] range and checks pinned artifact digests,
/// 4. Denies fail-closed with [`E_PROFILE_MISSING_CONNECTED_OBLIGATION`] if ANY required profile
///    entry lacks a connected source-to-bytes proof (e.g. `R5HwFull` missing GPU connected proof),
/// 5. Enforces exact deduplicated loader-view uncovered RX bytes `<= max_unverified_rx_bytes`,
/// 6. When `require_live_replay` is set, replays every entry live through `ReleaseChecker::certify`,
///    constructs sealed `ReplayedKernelClaim` + `AdmittedEntry` + `AdmittedOsImage`, and sets
///    `admitted = true`; otherwise honestly reports `admitted = false, live_replayed = false`!
pub fn run_verify_release_profile(
    args: &VerifyReleaseProfileArgs,
) -> Result<ReleaseProfileReport, PccElfError> {
    let spec = args.profile.compiled_spec();
    run_verify_release_profile_with_spec(args, &spec)
}

pub(crate) fn run_verify_release_profile_with_spec(
    args: &VerifyReleaseProfileArgs,
    spec: &CompiledReleaseProfile,
) -> Result<ReleaseProfileReport, PccElfError> {
    if args.profile == ReleaseProfile::R5HwComposedAuthorizedNvme {
        return run_verify_composed_nvme_profile_inner(args, spec, None, None);
    }
    if args.profile == ReleaseProfile::R5HwAuthorizedNvmeSubmit {
        return run_verify_composed_nvme_parametric_profile_inner(args, spec, None, None);
    }

    let VerifyReleaseProfileArgs {
        profile,
        elf_path,
        require_live_replay,
        ssa_path,
        candidate_nvme_ssa_path: _,
        proof_dir,
        lean_bin,
        olean_dir,
        timeout_ms,
        generation,
        trust,
    } = args;

    if spec.entries.is_empty() {
        return Err(PccElfError::new(
            crate::loader_image::E_PROFILE_EMPTY_SPEC,
            format!(
                "profile `{}` specification must contain at least one required entry",
                profile.as_str()
            ),
        ));
    }

    // Astra Amendment #1: unconditionally refuse `CandidatePinPolicy::BehavioralContractOnly`
    // before ANY extraction, replay, or reporting (in both static and `--require-live-replay`
    // modes). Zero `..` wildcards permitted.
    for entry in &spec.entries {
        let ProfileEntry {
            entry_symbol,
            entry_vaddr,
            expected_len,
            expected_spec_id: _,
            expected_contract_id: _,
            expected_abi_id: _,
            candidate_pin,
            required_source_observation_model: _,
            required_target_observation_model: _,
            required_composition_theorem: _,
            required_assumptions: _,
            connected_proof_available: _,
            missing_obligation_reason: _,
        } = entry;
        match candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3: _,
                expected_artifact_blake3: _,
            } => {}
            CandidatePinPolicy::BehavioralContractOnly => {
                return Err(PccElfError::new(
                    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                    format!(
                        "profile `{}` denied: entry `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B) uses CandidatePinPolicy::BehavioralContractOnly, which is unsupported until Step 3 candidate-parametric obligations land",
                        profile.as_str()
                    ),
                ));
            }
        }
    }

    let bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_IO",
            format!("failed reading ELF `{}`: {e}", elf_path.display()),
        )
    })?;

    let img = LoaderImage::<StaticPvh>::from_bytes(bytes, *generation)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let boot_audit = img
        .audit_r5_boot_bound()
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let facts = boot_audit.facts();

    if facts.boot_entry_vaddr != spec.boot_entry_vaddr
        || u64::from(facts.xen_phys32_entry) != spec.boot_entry_vaddr
        || facts.pml4_vaddr != spec.pml4_vaddr
        || facts.guard_vaddr != spec.guard_vaddr
        || !facts.initial_embedded_mappings_only
    {
        return Err(PccElfError::new(
            crate::loader_image::E_PROFILE_BOOT_POLICY_MISMATCH,
            format!(
                "R5 boot audit facts disagree with compiled profile `{}`",
                profile.as_str()
            ),
        ));
    }

    let mut extracted_ranges = Vec::with_capacity(spec.entries.len());
    for entry in &spec.entries {
        let rx = img
            .rx_range(entry.entry_vaddr, entry.expected_len)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        extracted_ranges.push(rx);
    }

    // Fail closed immediately if ANY required profile entry lacks a connected proof obligation
    // (e.g., `R5HwFull` missing connected GPU `os_gpu_compositor_exec` proof).
    for entry in &spec.entries {
        if !entry.connected_proof_available {
            let detail = entry
                .missing_obligation_reason
                .as_deref()
                .unwrap_or("connected evalStoreWorldProg proof obligation is missing");
            return Err(PccElfError::new(
                E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                format!(
                    "profile `{}` denied: required entry `{}` (0x{:x}, {} B) lacks a connected proof obligation — {detail}",
                    profile.as_str(),
                    entry.entry_symbol,
                    entry.entry_vaddr,
                    entry.expected_len
                ),
            ));
        }
    }

    for (entry, rx) in spec.entries.iter().zip(extracted_ranges.iter()) {
        let expected_art = match entry.candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3: _,
                expected_artifact_blake3,
            } => expected_artifact_blake3,
            CandidatePinPolicy::BehavioralContractOnly => {
                return Err(PccElfError::new(
                    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                    format!(
                        "profile `{}` entry `{}` uses unsupported CandidatePinPolicy::BehavioralContractOnly",
                        profile.as_str(),
                        entry.entry_symbol
                    ),
                ));
            }
        };
        if rx.range_blake3() != expected_art {
            return Err(PccElfError::new(
                E_LOADER_RANGE_BLAKE3_MISMATCH,
                format!(
                    "profile `{}` entry `{}` [0x{:x}..+0x{:x}) BLAKE3 `{}` disagrees with compiled profile digest `{}`",
                    profile.as_str(),
                    entry.entry_symbol,
                    rx.vaddr(),
                    rx.len(),
                    bytes_to_hex(&rx.range_blake3()),
                    bytes_to_hex(&expected_art)
                ),
            ));
        }
    }

    let coverage = img
        .compute_rx_coverage(&extracted_ranges)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    if coverage.unverified_rx_bytes > spec.max_unverified_rx_bytes {
        return Err(PccElfError::new(
            E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED,
            format!(
                "profile `{}` uncovered RX bytes ({}) exceed frozen ceiling ({}); total_exec_rx_bytes={}, covered_rx_bytes={}",
                profile.as_str(),
                coverage.unverified_rx_bytes,
                spec.max_unverified_rx_bytes,
                coverage.total_exec_rx_bytes,
                coverage.admitted_rx_union_bytes
            ),
        ));
    }

    let boot_summary = ReleaseProfileBootAuditSummary {
        boot_entry_vaddr: facts.boot_entry_vaddr,
        xen_phys32_entry: facts.xen_phys32_entry,
        pml4_vaddr: facts.pml4_vaddr,
        guard_vaddr: facts.guard_vaddr,
        pt_load_count: facts.pt_load_count,
        table_pages_visited: facts.table_pages_visited,
        present_2m_leaves: facts.present_2m_leaves,
        present_4k_leaves: facts.present_4k_leaves,
        exec_leaf_count: facts.exec_leaf_count,
        writable_leaf_count: facts.writable_leaf_count,
        initial_embedded_mappings_only: facts.initial_embedded_mappings_only,
    };

    if *require_live_replay {
        let verified_tc = resolve_and_verify_lean_toolchain(lean_bin, trust)?;
        let pinned_tc = match PinnedToolchain::classify(&verified_tc.lean_bin, trust)? {
            CustodyMode::PinnedRelease(tc) => tc,
            CustodyMode::DevUnpinned {
                reason,
                lean_bin: _,
                lean_binary_sha256: _,
            } => {
                return Err(PccElfError::new(
                    "E_RELEASE_UNPINNED_TOOLCHAIN",
                    format!(
                        "--require-live-replay demands pinned Lean 4.35 dual-kernel custody: {reason}"
                    ),
                ));
            }
        };
        let canonical_proof_dir = canonicalize_store_world_proof_dir(proof_dir)?;
        let checker = ReleaseChecker::new(pinned_tc, *timeout_ms, olean_dir.clone());
        let builtins = CalleeRegistry::with_builtin_proved_kernels();

        let mut admitted_entries: Vec<AdmittedEntry> = Vec::with_capacity(spec.entries.len());
        let mut entry_summaries = Vec::with_capacity(spec.entries.len());
        for (entry, rx) in spec.entries.iter().zip(extracted_ranges.iter()) {
            let ProfileEntry {
                entry_symbol,
                entry_vaddr,
                expected_len: _,
                expected_spec_id,
                expected_contract_id,
                expected_abi_id,
                candidate_pin,
                required_source_observation_model: _,
                required_target_observation_model: _,
                required_composition_theorem,
                required_assumptions: _,
                connected_proof_available: _,
                missing_obligation_reason: _,
            } = entry;
            let expected_canonical_ssa_blake3 = match candidate_pin {
                CandidatePinPolicy::PinnedCandidate {
                    expected_canonical_ssa_blake3,
                    expected_artifact_blake3: _,
                } => *expected_canonical_ssa_blake3,
                CandidatePinPolicy::BehavioralContractOnly => {
                    return Err(PccElfError::new(
                        E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                        format!(
                            "profile `{}` entry `{entry_symbol}` uses unsupported CandidatePinPolicy::BehavioralContractOnly",
                            profile.as_str()
                        ),
                    ));
                }
            };

            let ssa_file = match entry_symbol.as_str() {
                "os_gpu_compositor_exec" => PathBuf::from(DEFAULT_R5_GPU_SSA_PATH),
                _ => ssa_path
                    .clone()
                    .unwrap_or_else(|| PathBuf::from(DEFAULT_R5_NVME_SSA_PATH)),
            };
            let ssa_src = fs::read_to_string(&ssa_file).map_err(|e| {
                PccElfError::new(
                    "E_IO",
                    format!("failed reading SSA `{}` for live replay: {e}", ssa_file.display()),
                )
            })?;
            let parsed = parse_store_world_ssa(&ssa_src, &builtins).map_err(|e| {
                PccElfError::new(
                    "E_PCC_SW_PARSE",
                    format!("failed parsing SSA `{}`: {e}", ssa_file.display()),
                )
            })?;
            let expected_ssa_hex = bytes_to_hex(&expected_canonical_ssa_blake3);
            if parsed.ssa_blake3() != expected_ssa_hex {
                return Err(PccElfError::new(
                    "E_PCC_SSA_HASH_MISMATCH",
                    format!(
                        "SSA `{}` canonical_ssa_blake3 `{}` disagrees with compiled profile `{expected_ssa_hex}`",
                        ssa_file.display(),
                        parsed.ssa_blake3()
                    ),
                ));
            }
            let slice = img
                .rx_slice(rx)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            let empty_bindings = BTreeMap::new();
            let obligation = match (*profile, entry_symbol.as_str()) {
                (
                    ReleaseProfile::R5HwNvmeConnected | ReleaseProfile::R5HwFull,
                    "os_nvme_queue_exec",
                ) => BoundObligation::for_store_world_connected_nvme(
                    StoreWorldConnectedNvmeObligationInput {
                        parsed: &parsed,
                        fn_name: entry_symbol,
                        extracted_bytes: slice,
                        static_stack_bound_bytes: R5_NVME_STATIC_STACK_BOUND_BYTES,
                        proof_dir: &canonical_proof_dir,
                    },
                )?,
                (ReleaseProfile::R5HwFull, "os_gpu_compositor_exec") => {
                    BoundObligation::for_gpu_connected_e2e(GpuConnectedE2EObligationInput {
                        parsed: &parsed,
                        fn_name: entry_symbol,
                        extracted_bytes: slice,
                        static_stack_bound_bytes: R5_GPU_STATIC_STACK_BOUND_BYTES,
                        proof_dir: &canonical_proof_dir,
                    })?
                }
                (ReleaseProfile::R5HwNvmeGenericBytesOnly, "os_nvme_queue_exec") => {
                    BoundObligation::for_store_world_ssa(StoreWorldSsaObligationInput {
                        parsed: &parsed,
                        fn_name: entry_symbol,
                        caller_len: slice.len(),
                        linked_image_bytes: slice,
                        verified_callees: &[],
                        direct_sw_bindings: &empty_bindings,
                        sw_store: None,
                        admitted_sw_oleans: &[],
                        export_lifted: false,
                        static_stack_bound_bytes: R5_NVME_STATIC_STACK_BOUND_BYTES,
                        proof_dir: &canonical_proof_dir,
                    })?
                }
                _ => {
                    return Err(PccElfError::new(
                        E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                        format!(
                            "no connected release obligation binder for profile `{}` entry `{entry_symbol}`",
                            profile.as_str(),
                        ),
                    ));
                }
            };
            let evidence = checker.certify(obligation)?;
            let receipt = ReleaseReceipt::from_evidence(&evidence);
            // Sealed authority gate (Astra Audit #4 Blocker #1):
            // `ReplayedKernelClaim::from_release_evidence` verifies `composition_theorem` is
            // ACTUALLY proved in `evidence.verified_theorem_names()` (failing closed with
            // `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE` on generic byte-refinement evidence!)
            // and derives theorem identity, artifact digest, observation models, and assumptions
            // STRICTLY from checked `evidence` — NEVER from caller/profile metadata!
            let replayed_claim = ReplayedKernelClaim::from_release_evidence(
                &evidence,
                ConnectedEvidenceIdentity {
                    entry_symbol: entry_symbol.clone(),
                    slot_vaddr: Some(*entry_vaddr),
                    spec_id: *expected_spec_id,
                    contract_id: *expected_contract_id,
                    abi_id: *expected_abi_id,
                    canonical_ssa_blake3: expected_canonical_ssa_blake3,
                    composition_theorem: required_composition_theorem.clone(),
                },
            )
            .map_err(|e| PccElfError::new(e.code, e.message))?;
            let admitted = img
                .admit_entry(entry, &replayed_claim)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            entry_summaries.push(ReleaseProfileEntrySummary {
                entry_symbol: admitted.entry_symbol().to_string(),
                entry_vaddr: admitted.entry_vaddr(),
                file_offset: admitted.rx_range().file_offset(),
                len: admitted.rx_range().len(),
                range_blake3: bytes_to_hex(&admitted.rx_range().range_blake3()),
                spec_id: bytes_to_hex(&admitted.spec_id()),
                contract_id: bytes_to_hex(&admitted.contract_id()),
                abi_id: bytes_to_hex(&admitted.abi_id()),
                canonical_ssa_blake3: bytes_to_hex(&admitted.canonical_ssa_blake3()),
                source_observation_model: admitted.source_observation_model().to_string(),
                target_observation_model: admitted.target_observation_model().to_string(),
                composition_theorem: admitted.composition_theorem_name().to_string(),
                live_replayed: true,
                release_receipt_blake3: Some(receipt.receipt_blake3().to_string()),
            });
            admitted_entries.push(admitted);
        }

        let admitted_os = AdmittedOsImage::admit_static_pvh(
            &img,
            &StaticPvhProfileContract {
                profile_name: profile.as_str(),
                expected_boot_entry_vaddr: spec.boot_entry_vaddr,
                expected_pml4_vaddr: spec.pml4_vaddr,
                expected_guard_vaddr: spec.guard_vaddr,
                max_unverified_rx_bytes: spec.max_unverified_rx_bytes,
                required_entries: &spec.entries,
            },
            boot_audit,
            admitted_entries,
        )
        .map_err(|e| PccElfError::new(e.code, e.message))?;

        return Ok(ReleaseProfileReport {
            schema: PCC_RELEASE_PROFILE_REPORT_SCHEMA.to_string(),
            profile: profile.as_str().to_string(),
            status: "admitted".to_string(),
            passed: true,
            admitted: true,
            live_replayed: true,
            authority_mode: "live-replayed-admitted-os-image".to_string(),
            image_blake3: bytes_to_hex(&admitted_os.image_blake3()),
            image_generation: admitted_os.image_generation(),
            admitted_os_image_digest: Some(bytes_to_hex(&admitted_os.admitted_image_digest())),
            boot_audit: boot_summary,
            total_exec_rx_bytes: admitted_os.total_exec_rx_bytes(),
            covered_rx_bytes: admitted_os.admitted_rx_union_bytes(),
            unverified_rx_bytes: admitted_os.unverified_rx_bytes(),
            max_unverified_rx_bytes: admitted_os.max_unverified_rx_bytes(),
            trailing_0xcc_padding_bytes: None,
            entries: entry_summaries,
            dossier_blake3: None,
            dossier_approval_blake3: None,
            release_receipt: None,
            certified_root_graph: None,
            composed_bridge_audit: None,
            ratchet_verdict: None,
            child_entries: None,
            hardware_assumptions: None,
        });
    }

    if *profile == ReleaseProfile::R5HwNvmeGenericBytesOnly {
        return Err(PccElfError::new(
            E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
            "profile `r5-hw-nvme-generic-bytes-only` binds only generic StoreWorld byte-refinement (`sw_store_world_pcc_sound`), which does NOT prove required connected theorem `consumer_sw_pcc_sound_connected_e2e` for `os_nvme_queue_exec`",
        ));
    }

    let mut entry_summaries: Vec<ReleaseProfileEntrySummary> =
        Vec::with_capacity(spec.entries.len());
    for (entry, rx) in spec.entries.iter().zip(extracted_ranges.iter()) {
        let ProfileEntry {
            entry_symbol,
            entry_vaddr: _,
            expected_len: _,
            expected_spec_id,
            expected_contract_id,
            expected_abi_id,
            candidate_pin,
            required_source_observation_model,
            required_target_observation_model,
            required_composition_theorem,
            required_assumptions: _,
            connected_proof_available: _,
            missing_obligation_reason: _,
        } = entry;
        let expected_canonical_ssa_blake3 = match candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3,
                expected_artifact_blake3: _,
            } => *expected_canonical_ssa_blake3,
            CandidatePinPolicy::BehavioralContractOnly => {
                return Err(PccElfError::new(
                    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                    format!(
                        "profile `{}` entry `{entry_symbol}` uses unsupported CandidatePinPolicy::BehavioralContractOnly",
                        profile.as_str()
                    ),
                ));
            }
        };
        entry_summaries.push(ReleaseProfileEntrySummary {
            entry_symbol: entry_symbol.clone(),
            entry_vaddr: rx.vaddr(),
            file_offset: rx.file_offset(),
            len: rx.len(),
            range_blake3: bytes_to_hex(&rx.range_blake3()),
            spec_id: bytes_to_hex(expected_spec_id),
            contract_id: bytes_to_hex(expected_contract_id),
            abi_id: bytes_to_hex(expected_abi_id),
            canonical_ssa_blake3: bytes_to_hex(&expected_canonical_ssa_blake3),
            source_observation_model: required_source_observation_model.clone(),
            target_observation_model: required_target_observation_model.clone(),
            composition_theorem: required_composition_theorem.clone(),
            live_replayed: false,
            release_receipt_blake3: None,
        });
    }

    Ok(ReleaseProfileReport {
        schema: PCC_RELEASE_PROFILE_REPORT_SCHEMA.to_string(),
        profile: profile.as_str().to_string(),
        status: "verified_static_unreplayed".to_string(),
        passed: true,
        admitted: false,
        live_replayed: false,
        authority_mode: "static-profile-check-unreplayed".to_string(),
        image_blake3: bytes_to_hex(&img.image_blake3()),
        image_generation: img.image_generation(),
        admitted_os_image_digest: None,
        boot_audit: boot_summary,
        total_exec_rx_bytes: coverage.total_exec_rx_bytes,
        covered_rx_bytes: coverage.admitted_rx_union_bytes,
        unverified_rx_bytes: coverage.unverified_rx_bytes,
        max_unverified_rx_bytes: spec.max_unverified_rx_bytes,
        trailing_0xcc_padding_bytes: None,
        entries: entry_summaries,
        dossier_blake3: None,
        dossier_approval_blake3: None,
        release_receipt: None,
        certified_root_graph: None,
        composed_bridge_audit: None,
        ratchet_verdict: None,
        child_entries: None,
        hardware_assumptions: None,
    })
}

/// Authenticated `--r5-hw` (`58,007 B` unverified RX) predecessor baseline and ratchet policy
/// for `ReleaseProfile::R5HwComposedAuthorizedNvme`.
fn compiled_r5_hw_predecessor_baseline_for_profile(profile: ReleaseProfile) -> PredecessorBaseline {
    let profile_id = profile.as_str().to_string();
    let predecessor_image_blake3 = decode_const_hex_32(R5_HW_PREDECESSOR_IMAGE_BLAKE3);
    let witness_payload = format!(
        "profile=r5-hw-nvme-connected|image={R5_HW_PREDECESSOR_IMAGE_BLAKE3}|nvme_artifact={R5_NVME_ARTIFACT_BLAKE3}|total_rx={R5_HW_TOTAL_RX_BYTES}|proven={R5_NVME_LEN}|unverified={R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES}"
    );
    let predecessor_witness_blake3 = decode_const_hex_32(&blake3_domain(
        "noble-r5-hw-nvme-connected-predecessor-witness/v1",
        witness_payload.as_bytes(),
    ));
    let baseline_blake3 = PredecessorBaseline::compute_digest(
        &profile_id,
        &predecessor_image_blake3,
        &predecessor_witness_blake3,
        R5_HW_TOTAL_RX_BYTES,
        R5_NVME_LEN,
        R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES,
        0,
    );
    PredecessorBaseline {
        profile_id,
        predecessor_image_blake3,
        predecessor_witness_blake3,
        total_exec_mapped_bytes: R5_HW_TOTAL_RX_BYTES,
        proven_body_bytes: R5_NVME_LEN,
        unverified_rx_bytes: R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES,
        bridge_to_nonroot_subsystem_edges: 0,
        baseline_blake3,
    }
}

pub fn compiled_r5_hw_predecessor_baseline() -> PredecessorBaseline {
    compiled_r5_hw_predecessor_baseline_for_profile(ReleaseProfile::R5HwComposedAuthorizedNvme)
}

struct ComposedRoleAndAstBundle {
    catalog: ExactImportCatalog,
    child_progs: Vec<StoreWorldSsaProgram>,
    child_import_ids: Vec<SwImportId>,
    cand_nvme_stack_bytes: usize,
    root_peak_stack_bytes: usize,
    root_prog: StoreWorldSsaProgram,
    parsed_root_sites: Vec<ParsedCallSwSite>,
}

#[cfg(test)]
fn load_and_check_r5_composed_ssa_and_roles(
    root_ssa_path: &Path,
) -> Result<ComposedRoleAndAstBundle, PccElfError> {
    load_and_check_r5_composed_ssa_and_roles_unified(root_ssa_path, None)
}

#[cfg(test)]
fn load_and_check_r5_composed_parametric_ssa_and_roles(
    root_ssa_path: &Path,
    cand_nvme_ssa_path: &Path,
) -> Result<ComposedRoleAndAstBundle, PccElfError> {
    load_and_check_r5_composed_ssa_and_roles_unified(root_ssa_path, Some(cand_nvme_ssa_path))
}

fn load_and_check_r5_composed_ssa_and_roles_unified(
    root_ssa_path: &Path,
    cand_nvme_ssa_path: Option<&Path>,
) -> Result<ComposedRoleAndAstBundle, PccElfError> {
    let is_parametric = cand_nvme_ssa_path.is_some();
    let ssa_dir = root_ssa_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let builtins = CalleeRegistry::with_builtin_proved_kernels();
    let empty_catalog = ExactImportCatalog::new();

    let cap_spec = ProtectedRegionSpec {
        region_id: "cap_arena".to_string(),
        authority_id: "cap_arena_authority".to_string(),
        byte_len: 2048,
        writable: true,
    };
    let gpu_spec = ProtectedRegionSpec {
        region_id: "gpu_disp".to_string(),
        authority_id: "gpu_compositor_authority".to_string(),
        byte_len: 4096,
        writable: true,
    };
    let nvme_spec = ProtectedRegionSpec {
        region_id: "nvme_state".to_string(),
        authority_id: "nvme_queue_authority".to_string(),
        byte_len: 4096,
        writable: true,
    };

    let pinned_children = if is_parametric {
        &R5_COMPOSED_CHILDREN[..3]
    } else {
        &R5_COMPOSED_CHILDREN[..]
    };
    let mut child_progs: Vec<StoreWorldSsaProgram> = Vec::with_capacity(4);
    for child in pinned_children {
        let child_path = ssa_dir.join(child.ssa_filename);
        let child_src = fs::read_to_string(&child_path).map_err(|e| {
            PccElfError::new(
                "E_IO",
                format!(
                    "failed reading composed child SSA `{}`: {e}",
                    child_path.display()
                ),
            )
        })?;
        let prog = parse_store_world_ssa(&child_src, &builtins).map_err(|e| {
            PccElfError::new(
                "E_PCC_SW_PARSE",
                format!(
                    "failed parsing composed child SSA `{}`: {e}",
                    child_path.display()
                ),
            )
        })?;
        if prog.fn_name() != child.fn_name {
            return Err(PccElfError::new(
                "E_PCC_SW_PARSE",
                format!(
                    "child SSA `{}` fn_name `{}` != expected `{}`",
                    child_path.display(),
                    prog.fn_name(),
                    child.fn_name
                ),
            ));
        }
        if prog.ssa_blake3() != child.canonical_ssa_blake3 {
            return Err(PccElfError::new(
                "E_PCC_SSA_HASH_MISMATCH",
                format!(
                    "child SSA `{}` canonical_ssa_blake3 `{}` disagrees with compiled profile `{}`",
                    child_path.display(),
                    prog.ssa_blake3(),
                    child.canonical_ssa_blake3
                ),
            ));
        }
        child_progs.push(prog);
    }

    let (cand_nvme_stack_bytes, root_peak_stack_bytes) = if let Some(cand_path) = cand_nvme_ssa_path {
        let cand_src = fs::read_to_string(cand_path).map_err(|e| {
            PccElfError::new(
                "E_IO",
                format!(
                    "failed reading candidate NVMe SSA `{}`: {e}",
                    cand_path.display()
                ),
            )
        })?;
        let cand_prog = parse_store_world_ssa(&cand_src, &builtins).map_err(|e| {
            PccElfError::new(
                "E_PCC_SW_PARSE",
                format!(
                    "failed parsing candidate NVMe SSA `{}`: {e}",
                    cand_path.display()
                ),
            )
        })?;
        if cand_prog.arity() != 4 {
            return Err(PccElfError::new(
                "E_PCC_SW_PARSE",
                format!(
                    "candidate NVMe SSA `{}` arity {} != required 4",
                    cand_prog.fn_name(),
                    cand_prog.arity()
                ),
            ));
        }
        if !cand_prog.callees().is_empty()
            || !cand_prog.sw_callees().is_empty()
            || !cand_prog.sw_imports().is_empty()
        {
            return Err(PccElfError::new(
                "E_OS_INVALID_ROLE_RULE",
                format!(
                    "candidate NVMe SSA `{}` must be a call-free Primitive leaf",
                    cand_prog.fn_name()
                ),
            ));
        }
        let cand_pre = cand_prog.entry_pre();
        if cand_pre.writable_const.len() != 2
            || !cand_pre.writable_const.contains(&(0, 4096))
            || !cand_pre.writable_const.contains(&(1, 128))
            || !cand_pre.readable_const.is_empty()
            || !cand_pre.readable_slices.is_empty()
            || !cand_pre.writable_tables.is_empty()
            || !cand_pre.arg_bounds.is_empty()
            || !cand_pre.has_world_token
        {
            return Err(PccElfError::new(
                "E_OS_INVALID_ROLE_RULE",
                format!(
                    "candidate NVMe SSA `{}` entry preconditions must match frozen childPre_3 (`@pre writable_const 0 4096`, `@pre writable_const 1 128`, hasWorldToken=true)",
                    cand_prog.fn_name()
                ),
            ));
        }
        let cand_stack = cand_prog.static_stack_bound_bytes();
        if cand_stack == 0
            || cand_stack % 8 != 0
            || cand_stack > COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES
        {
            return Err(PccElfError::new(
                "E_RELEASE_STACK_BOUND_INVALID",
                format!(
                    "candidate NVMe SSA `{}` static stack bound {cand_stack} B exceeds parametric budget {} B",
                    cand_prog.fn_name(),
                    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES
                ),
            ));
        }
        let root_peak = COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES
            + COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES.max(cand_stack);
        if root_peak > COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES {
            return Err(PccElfError::new(
                "E_RELEASE_STACK_BOUND_INVALID",
                format!(
                    "computed composed root peak stack {root_peak} B exceeds ABI budget {} B",
                    COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES
                ),
            ));
        }
        child_progs.push(cand_prog);
        (cand_stack, root_peak)
    } else {
        (
            R5_COMPOSED_CHILDREN[3].static_stack_bytes,
            R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES,
        )
    };

    // Check ALL 4 child leaves against `os_roles::check_os_node` (`NodeRole::Primitive`).
    let child_rules: [ProfileNodeRule; 4] = [
        ProfileNodeRule {
            node_name: "os_nvme_boot_init_exec".to_string(),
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
                    len_bytes: 128,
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
        },
        ProfileNodeRule {
            node_name: "os_cap_arena_exec".to_string(),
            role: NodeRole::Primitive {
                authority_id: "cap_arena_authority".to_string(),
                exclusive_state_region: cap_spec.clone(),
                allows_mmio_volatile: false,
                allowed_imports: Vec::new(),
                exported_permit_kind: Some(PermitKind::CapabilityGrant),
            },
            param_roles: vec![
                ParamRole::ProtectedRegion(cap_spec.clone()),
                ParamRole::ScratchBuffer {
                    len_bytes: 64,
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
        },
        ProfileNodeRule {
            node_name: "os_gpu_compositor_auth_exec".to_string(),
            role: NodeRole::Primitive {
                authority_id: "gpu_compositor_authority".to_string(),
                exclusive_state_region: gpu_spec.clone(),
                allows_mmio_volatile: false,
                allowed_imports: Vec::new(),
                exported_permit_kind: None,
            },
            param_roles: vec![
                ParamRole::ProtectedRegion(gpu_spec.clone()),
                ParamRole::ScratchBuffer {
                    len_bytes: 64,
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
        },
        ProfileNodeRule {
            node_name: child_progs[3].fn_name().to_string(),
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
                    len_bytes: 128,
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
        },
    ];
    for (idx, (prog, rule)) in child_progs.iter().zip(child_rules.iter()).enumerate() {
        let checked = check_os_node(prog, rule, &empty_catalog).map_err(|e| {
            PccElfError::new(
                e.code(),
                format!(
                    "parametric composed child[{idx}] `{}` failed os_roles::check_os_node: {}",
                    prog.fn_name(),
                    e.message()
                ),
            )
        })?;
        if checked.role_kind() != CheckedNodeRoleKind::Primitive {
            return Err(PccElfError::new(
                "E_OS_INVALID_ROLE_RULE",
                format!(
                    "parametric composed child `{}` checked role is not Primitive",
                    prog.fn_name()
                ),
            ));
        }
    }

    // Derive v2 `SwImportId`s under the exact frozen permit policy.
    let cap_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.cap_arena.check_op2_permit_producer".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(cap_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 64 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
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
        owned_effects: OwnedEffectSet {
            owned_regions: vec![cap_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: vec![PermitKind::CapabilityGrant],
            consumed_permits: Vec::new(),
            required_authorities: vec!["cap_arena_authority".to_string()],
        },
    };
    let gpu_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.gpu.compositor.auth".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(gpu_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 64 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![gpu_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: Vec::new(),
            required_authorities: vec!["gpu_compositor_authority".to_string()],
        },
    };
    let boot_init_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.nvme.boot_init.event0_only".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(nvme_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 128 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![nvme_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: Vec::new(),
            required_authorities: vec!["nvme_queue_authority".to_string()],
        },
    };

    let mut role_policy = SwImportRolePolicy::strict();
    let boot_import_id = role_policy
        .bind_program(&child_progs[0], boot_init_binding)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let cap_import_id = role_policy
        .bind_program(&child_progs[1], cap_binding)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let gpu_import_id = role_policy
        .bind_program(&child_progs[2], gpu_binding)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    let nvme_v2_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.nvme.queue.permit_consumer_arg3".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(nvme_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 128 },
            ParamContractKind::Scalar,
            ParamContractKind::AffinePermit {
                kind: PermitKind::CapabilityGrant,
            },
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: Some(PermitConsumptionSpec {
            permit_arg_idx: 3,
            required_kind: PermitKind::CapabilityGrant,
            required_authority_id: "cap_arena_authority".to_string(),
            required_authority_import_id: Some(cap_import_id),
            bound_request_arg_indices: vec![1],
        }),
        owned_effects: OwnedEffectSet {
            owned_regions: vec![nvme_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: vec![PermitKind::CapabilityGrant],
            required_authorities: vec!["cap_arena_authority".to_string()],
        },
    };
    let cand_nvme_import_id = role_policy
        .bind_program(&child_progs[3], nvme_v2_binding)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    let child_import_ids = vec![boot_import_id, cap_import_id, gpu_import_id, cand_nvme_import_id];
    let mut catalog = ExactImportCatalog::new();
    let mut import_to_impl_id: BTreeMap<SwImportId, String> = BTreeMap::new();
    for idx in 0..4 {
        let spec = &R5_COMPOSED_CHILDREN[idx];
        let derived_id = child_import_ids[idx];
        if (!is_parametric || idx < 3) && derived_id.to_hex() != spec.sw_import_id_hex {
            return Err(PccElfError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!(
                    "derived SwImportId `{}` for pinned child `{}` disagrees with compiled profile `{}`",
                    derived_id.to_hex(),
                    spec.fn_name,
                    spec.sw_import_id_hex
                ),
            ));
        }
        let p_b3 = compute_portable_store_world_prog_blake3(&child_progs[idx])
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        let binding = role_policy
            .binding_for_portable_prog(&p_b3)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_OS_INVALID_ROLE_RULE",
                    format!(
                        "missing SwImportRoleBinding for `{}`",
                        child_progs[idx].fn_name()
                    ),
                )
            })?;
        let (recheck_id, contract, effects) =
            derive_sw_import_id_with_role_binding(&child_progs[idx], binding)?;
        if recheck_id != derived_id {
            return Err(PccElfError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!(
                    "SwImportId re-derivation mismatch for `{}`",
                    child_progs[idx].fn_name()
                ),
            ));
        }
        let reg_id = catalog
            .register(child_progs[idx].fn_name(), &child_progs[idx], contract, effects)
            .map_err(|e| PccElfError::new(e.code(), e.message().to_string()))?;
        if reg_id != derived_id {
            return Err(PccElfError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!(
                    "ExactImportCatalog registration mismatch for `{}`",
                    child_progs[idx].fn_name()
                ),
            ));
        }
        import_to_impl_id.insert(derived_id, spec.impl_id.to_string());
    }

    let root_src_effective = if is_parametric {
        let root_template_src = fs::read_to_string(root_ssa_path).map_err(|e| {
            PccElfError::new(
                "E_IO",
                format!(
                    "failed reading composed root SSA template `{}`: {e}",
                    root_ssa_path.display()
                ),
            )
        })?;
        let root_template_b3 = blake3::hash(root_template_src.as_bytes()).to_hex().to_string();
        if root_template_b3 != PINNED_R5_COMPOSED_ROOT_TEMPLATE_BLAKE3 {
            return Err(PccElfError::new(
                E_PROFILE_ROOT_TEMPLATE_MISMATCH,
                format!(
                    "composed root SSA template `{}` BLAKE3 `{root_template_b3}` disagrees with pinned Step 2/3 template `{PINNED_R5_COMPOSED_ROOT_TEMPLATE_BLAKE3}`",
                    root_ssa_path.display()
                ),
            ));
        }
        let default_child3_call = format!(
            "call_sw @os_nvme_queue_v2_exec#{} (",
            R5_COMPOSED_CHILDREN[3].sw_import_id_hex
        );
        let default_child3_call_compact = format!(
            "call_sw @os_nvme_queue_v2_exec#{}(",
            R5_COMPOSED_CHILDREN[3].sw_import_id_hex
        );
        let cand_hex = cand_nvme_import_id.to_hex();
        if root_template_src.matches(&default_child3_call_compact).count() == 1 {
            let replacement = format!("call_sw @os_nvme_queue_v2_exec#{cand_hex}(");
            root_template_src.replacen(&default_child3_call_compact, &replacement, 1)
        } else if root_template_src.matches(&default_child3_call).count() == 1 {
            let replacement = format!("call_sw @os_nvme_queue_v2_exec#{cand_hex} (");
            root_template_src.replacen(&default_child3_call, &replacement, 1)
        } else {
            return Err(PccElfError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!(
                    "composed root SSA template `{}` must contain exactly one Child 3 call_sw site `{default_child3_call_compact}`",
                    root_ssa_path.display()
                ),
            ));
        }
    } else {
        fs::read_to_string(root_ssa_path).map_err(|e| {
            PccElfError::new(
                "E_IO",
                format!(
                    "failed reading composed root SSA `{}`: {e}",
                    root_ssa_path.display()
                ),
            )
        })?
    };

    let root_prog =
        parse_store_world_ssa_with_exact_imports(&root_src_effective, &builtins, &catalog)
            .map_err(|e| {
                PccElfError::new(
                    "E_PCC_SW_PARSE",
                    format!(
                        "failed parsing composed root SSA `{}`: {e}",
                        root_ssa_path.display()
                    ),
                )
            })?;
    let root_rule = ProfileNodeRule {
        node_name: "os_step_root_nvme_auth_exec".to_string(),
        role: NodeRole::Root {
            entry_event_dispatch: EventDispatchSpec {
                event_arg_idx: 2,
                required_event_ids: vec![0, 1, 2, 3],
            },
            allowed_imports: vec![
                cap_import_id,
                gpu_import_id,
                boot_import_id,
                cand_nvme_import_id,
            ],
            required_services: vec![
                cap_import_id,
                gpu_import_id,
                boot_import_id,
                cand_nvme_import_id,
            ],
        },
        param_roles: vec![
            ParamRole::WorldArena {
                len_bytes: 16384,
                subregions: vec![
                    ArenaSubregion {
                        start_offset: 0,
                        len_bytes: 2048,
                        kind: ArenaSubregionKind::Protected(cap_spec),
                    },
                    ArenaSubregion {
                        start_offset: 2048,
                        len_bytes: 2048,
                        kind: ArenaSubregionKind::Scratch { writable: true },
                    },
                    ArenaSubregion {
                        start_offset: 4096,
                        len_bytes: 4096,
                        kind: ArenaSubregionKind::Protected(gpu_spec),
                    },
                    ArenaSubregion {
                        start_offset: 8192,
                        len_bytes: 4096,
                        kind: ArenaSubregionKind::Protected(nvme_spec),
                    },
                ],
            },
            ParamRole::ScratchBuffer {
                len_bytes: 128,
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
    let checked_root = check_os_node(&root_prog, &root_rule, &catalog).map_err(|e| {
        PccElfError::new(
            e.code(),
            format!(
                "parametric composed root `{}` failed os_roles::check_os_node: {}",
                root_prog.fn_name(),
                e.message()
            ),
        )
    })?;
    if checked_root.role_kind() != CheckedNodeRoleKind::Root
        || checked_root.consumed_permits().len() != 1
        || checked_root.consumed_permits()[0].kind() != &PermitKind::CapabilityGrant
    {
        return Err(PccElfError::new(
            "E_OS_MISSING_REQUIRED_SINK",
            "parametric composed root did not establish required Root role with 1 CapabilityGrant permit sink",
        ));
    }

    let parsed_root_sites = ParsedCallSwSite::extract_from_store_world_ast_v2(
        &root_prog,
        &catalog,
        &import_to_impl_id,
        &BTreeMap::new(),
    )
    .map_err(|e| PccElfError::new(e.code, e.message))?;
    if parsed_root_sites.len() != 14 {
        return Err(PccElfError::new(
            "E_GRAPH_THREE_WAY_SITE_MISMATCH",
            format!(
                "parametric composed root expected exactly 14 v2 call_sw sites, got {}",
                parsed_root_sites.len()
            ),
        ));
    }

    Ok(ComposedRoleAndAstBundle {
        catalog,
        child_progs,
        child_import_ids,
        cand_nvme_stack_bytes,
        root_peak_stack_bytes,
        root_prog,
        parsed_root_sites,
    })
}

fn build_consumer_composed_nvme_bridge_spec(
    root_linked_vaddr: u64,
    root_linked_len: u64,
    root_caller_len: u64,
    child_vaddr_lens: &[(u64, u64)],
) -> ComposedNvmeBridgeSpec {
    let admitted_nonroot_ranges: Vec<BridgeVaddrRange> = child_vaddr_lens
        .iter()
        .map(|&(va, len)| BridgeVaddrRange::new(va, len))
        .collect();
    let mut proven_body_ranges = Vec::with_capacity(1 + child_vaddr_lens.len());
    proven_body_ranges.push(BridgeVaddrRange::new(root_linked_vaddr, root_caller_len));
    for &(va, len) in child_vaddr_lens {
        proven_body_ranges.push(BridgeVaddrRange::new(va, len));
    }
    ComposedNvmeBridgeSpec {
        bridge_rx_range: BridgeVaddrRange::new(R5_COMPOSED_BOOT_ENTRY, R5_COMPOSED_BRIDGE_LEN),
        os_step_vaddr: root_linked_vaddr,
        root_rx_range: BridgeVaddrRange::new(root_linked_vaddr, root_linked_len),
        admitted_nonroot_ranges,
        proven_body_ranges,
        allow_int3_trap_padding: true,
        pml4_vaddr: R5_COMPOSED_PML4_VADDR,
        page_tables_range: BridgeVaddrRange::new(
            R5_COMPOSED_PML4_VADDR,
            R5_COMPOSED_PAGE_TABLES_LEN,
        ),
        gdt_idt_range: BridgeVaddrRange::new(R5_COMPOSED_GDT_IDT_VADDR, R5_COMPOSED_GDT_IDT_LEN),
        mmio_pt_pool_range: BridgeVaddrRange::new(
            R5_COMPOSED_MMIO_PT_POOL_VADDR,
            R5_COMPOSED_MMIO_PT_POOL_LEN,
        ),
        stack_guard_range: BridgeVaddrRange::new(R5_COMPOSED_GUARD_VADDR, PAGE_SIZE),
        stack_range: BridgeVaddrRange::new(R5_COMPOSED_STACK_VADDR, R5_COMPOSED_STACK_LEN),
        os_world_vaddr: R5_COMPOSED_OS_WORLD_VADDR,
        io_buf_vaddr: R5_COMPOSED_IO_BUF_VADDR,
        io_buf_len: R5_COMPOSED_IO_BUF_LEN,
        bridge_state_range: BridgeVaddrRange::new(
            R5_COMPOSED_BRIDGE_STATE_VADDR,
            R5_COMPOSED_BRIDGE_STATE_LEN,
        ),
        runtime_dma_ranges: vec![BridgeVaddrRange::new(
            R5_COMPOSED_DMA_BUF_VADDR,
            R5_COMPOSED_DMA_BUF_LEN,
        )],
        nvme_iosq_vaddr: R5_COMPOSED_NVME_IOSQ_VADDR,
        nvme_iocq_vaddr: R5_COMPOSED_NVME_IOCQ_VADDR,
        nvme_admin_queues_range: BridgeVaddrRange::new(
            R5_COMPOSED_NVME_ADMIN_QUEUES_VADDR,
            R5_COMPOSED_NVME_ADMIN_QUEUES_LEN,
        ),
        runtime_loop_entry_vaddr: R5_COMPOSED_RUNTIME_LOOP_ENTRY_VADDR,
        state_off_nvme_bar0: R5_COMPOSED_STATE_OFF_NVME_BAR0,
        state_off_nvme_db_stride: R5_COMPOSED_STATE_OFF_NVME_DB_STRIDE,
    }
}

fn summarize_composed_bridge(
    receipt: &ComposedNvmeBridgeReceipt,
) -> (
    ReleaseProfileComposedBridgeSummary,
    Vec<ReleaseProfileHardwareAssumption>,
) {
    let summary = ReleaseProfileComposedBridgeSummary {
        receipt_blake3: bytes_to_hex(&receipt.receipt_blake3()),
        elf_e_entry: receipt.elf_e_entry(),
        derived_mode64_entry_vaddr: receipt.derived_mode64_entry_vaddr(),
        derived_cr3_pml4_vaddr: receipt.derived_cr3_pml4_vaddr(),
        derived_idt_vector_count: receipt.derived_idt_vector_count(),
        boot_mmio_mapper_audited: receipt.boot_mmio_mapper_audited(),
        boot_region_unreachable_from_runtime: receipt.boot_region_unreachable_from_runtime(),
        runtime_loop_entry_vaddr: receipt.runtime_loop_entry_vaddr(),
        os_step_vaddr: receipt.os_step_vaddr(),
        decoded_bridge_insns: receipt.decoded_bridge_insns(),
        boot_insns: receipt.boot_insns(),
        runtime_insns: receipt.runtime_insns(),
        idt_handler_insns: receipt.idt_handler_insns(),
        verified_helper_count: receipt.verified_helper_count(),
        verified_submit_tx_count: receipt.verified_submit_tx_count(),
        verified_poll_tx_count: receipt.verified_poll_tx_count(),
        bridge_to_root_edges: receipt.bridge_to_root_edges(),
        bridge_to_nonroot_subsystem_edges: receipt.bridge_to_nonroot_subsystem_edges(),
        total_exec_mapped_bytes: receipt.total_exec_mapped_bytes(),
        proven_body_bytes: receipt.proven_body_bytes(),
        unverified_rx_bytes: receipt.unverified_rx_bytes(),
    };
    let assumptions = receipt
        .hardware_assumptions()
        .iter()
        .map(|a| ReleaseProfileHardwareAssumption {
            id: a.id.clone(),
            category: a.category.clone(),
            statement: a.statement.clone(),
        })
        .collect();
    (summary, assumptions)
}

fn summarize_ratchet_verdict(
    verdict: &RatchetVerdict,
    predecessor: &PredecessorBaseline,
) -> ReleaseProfileRatchetSummary {
    ReleaseProfileRatchetSummary {
        verdict_blake3: bytes_to_hex(&verdict.verdict_blake3()),
        profile_id: verdict.profile_id().to_string(),
        predecessor_baseline_blake3: bytes_to_hex(&verdict.predecessor_baseline_blake3()),
        predecessor_image_blake3: bytes_to_hex(&predecessor.predecessor_image_blake3),
        predecessor_unverified_rx_bytes: verdict.predecessor_unverified_rx_bytes(),
        candidate_unverified_rx_bytes: verdict.unverified_rx_bytes(),
        frozen_ceiling: verdict.frozen_ceiling(),
        delta_vs_predecessor: verdict.delta_vs_predecessor(),
        strict_reduction_satisfied: verdict.strict_reduction_satisfied(),
        bridge_to_nonroot_subsystem_edges: verdict.bridge_to_nonroot_subsystem_edges(),
    }
}

fn summarize_certified_root_graph(graph: &CertifiedRootGraph) -> ReleaseProfileRootGraphSummary {
    ReleaseProfileRootGraphSummary {
        graph_blake3: bytes_to_hex(&graph.graph_blake3()),
        linkset_blake3: graph.linkset_blake3().to_string(),
        policy_blake3: graph.policy_blake3().to_string(),
        root_impl_id: graph.root_impl_id().to_string(),
        root_entry_vaddr: graph.root_entry_vaddr(),
        node_count: graph.node_count(),
        edge_count: graph.edge_count(),
        verified_three_way_sites: graph.verified_three_way_sites(),
        required_services_verified: graph.required_services_verified(),
        proven_body_union_bytes: graph.proven_body_union_bytes(),
        root_padding_bytes: graph.root_padding_bytes(),
        root_peak_stack_bytes: graph.root_peak_stack_bytes(),
        admitted: graph.admit_receipt().admitted,
    }
}

#[cfg(test)]
pub(crate) struct ComposedRatchetTestOverride {
    pub(crate) predecessor: PredecessorBaseline,
    pub(crate) policy: RatchetPolicy,
}

#[cfg(not(test))]
struct ComposedRatchetTestOverride {
    predecessor: PredecessorBaseline,
    policy: RatchetPolicy,
}

#[cfg(test)]
pub(crate) fn run_verify_composed_nvme_profile_with_ratchet_override(
    args: &VerifyReleaseProfileArgs,
    spec: &CompiledReleaseProfile,
    override_ratchet: ComposedRatchetTestOverride,
) -> Result<ReleaseProfileReport, PccElfError> {
    run_verify_composed_nvme_profile_inner(args, spec, Some(override_ratchet), None)
}

#[cfg(test)]
pub(crate) fn run_verify_composed_nvme_profile_with_approval_path_for_test(
    args: &VerifyReleaseProfileArgs,
    spec: &CompiledReleaseProfile,
    approval_path: &Path,
) -> Result<ReleaseProfileReport, PccElfError> {
    run_verify_composed_nvme_profile_inner(args, spec, None, Some(approval_path))
}

fn resolve_step2_dossier_approval_path(proof_dir: &Path, root_ssa_file: &Path) -> PathBuf {
    for anchor in [proof_dir, root_ssa_file] {
        for ancestor in anchor.ancestors() {
            if ancestor.as_os_str().is_empty() {
                continue;
            }
            let cand = ancestor.join(STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH);
            if cand.is_file() {
                return cand;
            }
        }
    }
    PathBuf::from(STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH)
}

/// Full Step 2 Wave 3 5-witness release-profile verifier for
/// `ReleaseProfile::R5HwComposedAuthorizedNvme` (`"r5-hw-composed-authorized-nvme"`).
///
/// Consumes ALL 5 witnesses + verified detached human approval record + authenticated `58,007 B`
/// `--r5-hw` predecessor ratchet + frozen `8,192 B` absolute ceiling on ONE immutable
/// `LoaderImage<StaticPvh>` & generation.
fn revalidate_v2_release_receipt_against_policy(
    v2_rec: &ReleaseReceipt,
    ev: &crate::release::check::ReleaseEvidence,
    policy: &ReleasePolicy,
    expected_closure: ApprovedSourceClosure,
    label: &str,
) -> Result<(), PccElfError> {
    let rec_json = serde_json::to_string(v2_rec).map_err(|e| {
        PccElfError::new(
            "E_RELEASE_RECEIPT_INVALID",
            format!("failed serializing {label} v2 ReleaseReceipt: {e}"),
        )
    })?;
    let untrusted: UntrustedReceipt = serde_json::from_str(&rec_json).map_err(|e| {
        PccElfError::new(
            "E_RELEASE_RECEIPT_INVALID",
            format!("failed parsing {label} v2 ReleaseReceipt: {e}"),
        )
    })?;
    let reval = untrusted.revalidate_against(policy, *ev.artifact_blake3(), *ev.claim_id())?;
    if reval.subject_kind() != ev.subject().kind_tag()
        || reval.source_closure_blake3() != expected_closure.pinned_source_closure_blake3()
    {
        return Err(PccElfError::new(
            "E_RELEASE_RECEIPT_INVALID",
            format!("{label} v2 ReleaseReceipt subject/closure mismatch after revalidation"),
        ));
    }
    Ok(())
}

fn run_verify_composed_nvme_profile_inner(
    args: &VerifyReleaseProfileArgs,
    spec: &CompiledReleaseProfile,
    ratchet_override: Option<ComposedRatchetTestOverride>,
    approval_path_override: Option<&Path>,
) -> Result<ReleaseProfileReport, PccElfError> {
    run_verify_composed_nvme_profile_unified(args, spec, ratchet_override, approval_path_override, false)
}

fn run_verify_composed_nvme_parametric_profile_inner(
    args: &VerifyReleaseProfileArgs,
    spec: &CompiledReleaseProfile,
    ratchet_override: Option<ComposedRatchetTestOverride>,
    approval_path_override: Option<&Path>,
) -> Result<ReleaseProfileReport, PccElfError> {
    run_verify_composed_nvme_profile_unified(args, spec, ratchet_override, approval_path_override, true)
}

fn run_verify_composed_nvme_profile_unified(
    args: &VerifyReleaseProfileArgs,
    spec: &CompiledReleaseProfile,
    ratchet_override: Option<ComposedRatchetTestOverride>,
    approval_path_override: Option<&Path>,
    is_parametric: bool,
) -> Result<ReleaseProfileReport, PccElfError> {
    let VerifyReleaseProfileArgs {
        profile,
        elf_path,
        require_live_replay,
        ssa_path,
        candidate_nvme_ssa_path,
        proof_dir,
        lean_bin,
        olean_dir,
        timeout_ms,
        generation,
        trust,
    } = args;

    let cand_nvme_ssa_file = if is_parametric {
        if *profile != ReleaseProfile::R5HwAuthorizedNvmeSubmit {
            return Err(PccElfError::new(
                E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                format!(
                    "parametric verifier only serves `r5-hw-authorized-nvme-submit`, got `{}`",
                    profile.as_str()
                ),
            ));
        }
        let Some(f) = candidate_nvme_ssa_path.as_deref() else {
            return Err(PccElfError::new(
                E_PROFILE_MISSING_CANDIDATE_SSA,
                "profile `r5-hw-authorized-nvme-submit` requires `--candidate-nvme-ssa <PATH>`",
            ));
        };
        Some(f)
    } else {
        None
    };

    if spec.entries.len() != 1 {
        return Err(PccElfError::new(
            crate::loader_image::E_PROFILE_EMPTY_SPEC,
            format!(
                "profile `{}` requires exactly 1 root entry, got {}",
                profile.as_str(),
                spec.entries.len()
            ),
        ));
    }
    let root_entry = &spec.entries[0];
    let ProfileEntry {
        entry_symbol,
        entry_vaddr,
        expected_len,
        expected_spec_id,
        expected_contract_id,
        expected_abi_id,
        candidate_pin,
        required_source_observation_model,
        required_target_observation_model,
        required_composition_theorem,
        required_assumptions: _,
        connected_proof_available,
        missing_obligation_reason,
    } = root_entry;

    let fixed_root_pins = if is_parametric {
        if *candidate_pin != CandidatePinPolicy::BehavioralContractOnly {
            return Err(PccElfError::new(
                crate::loader_image::E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                format!(
                    "profile `{}` root entry must use CandidatePinPolicy::BehavioralContractOnly",
                    profile.as_str()
                ),
            ));
        }
        None
    } else {
        match candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3,
                expected_artifact_blake3,
            } => Some((*expected_canonical_ssa_blake3, *expected_artifact_blake3)),
            CandidatePinPolicy::BehavioralContractOnly => {
                return Err(PccElfError::new(
                    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                    format!(
                        "profile `{}` entry `{entry_symbol}` uses unsupported CandidatePinPolicy::BehavioralContractOnly",
                        profile.as_str()
                    ),
                ));
            }
        }
    };
    if !*connected_proof_available {
        let reason = missing_obligation_reason
            .as_deref()
            .unwrap_or("connected composed NVMe proof obligation is missing");
        return Err(PccElfError::new(
            E_PROFILE_MISSING_CONNECTED_OBLIGATION,
            format!("profile `{}` denied: {reason}", profile.as_str()),
        ));
    }

    // Read ELF ONCE into ONE immutable LoaderImage<StaticPvh> (single generation, zero TOCTOU!).
    let elf_bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_IO",
            format!("failed reading ELF `{}`: {e}", elf_path.display()),
        )
    })?;
    let img = LoaderImage::<StaticPvh>::from_bytes(elf_bytes, *generation)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    let (linked_len, trailing_0xcc_opt, boot_layout) = if is_parametric {
        let kernel_window_rx = img
            .rx_range(*entry_vaddr, R5_COMPOSED_KERNEL_RX_WINDOW_BYTES)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        let kernel_window_slice = img
            .rx_slice(&kernel_window_rx)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        let cand_len = extract_parametric_child3_len_zero_hint(kernel_window_slice)?;
        let cand_len_u64 = cand_len as u64;
        let dyn_linked_len = COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET as u64 + cand_len_u64;
        let trailing_pad = R5_COMPOSED_KERNEL_RX_WINDOW_BYTES.saturating_sub(dyn_linked_len);
        let mut dynamic_boot_layout = R5_COMPOSED_BOOT_LAYOUT;
        dynamic_boot_layout.exec_intervals[5] = ExecInterval {
            start_vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR,
            end_vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR + cand_len_u64,
        };
        if !is_valid_static_pvh_boot_layout(&dynamic_boot_layout) {
            return Err(PccElfError::new(
                E_LOADER_R5_BOOT_AUDIT,
                format!(
                    "dynamic StaticPvhBootLayout with Child 3 len {cand_len} B failed is_valid_static_pvh_boot_layout"
                ),
            ));
        }
        (dyn_linked_len, Some(trailing_pad), dynamic_boot_layout)
    } else {
        (*expected_len, None, R5_COMPOSED_BOOT_LAYOUT)
    };

    // Witness 1: Verus static PVH boot & initial embedded 4-level page-table audit.
    let boot_audit = img
        .audit_static_pvh_boot_bound(&boot_layout)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let facts = boot_audit.facts();
    if facts.boot_entry_vaddr != spec.boot_entry_vaddr
        || u64::from(facts.xen_phys32_entry) != spec.boot_entry_vaddr
        || facts.pml4_vaddr != spec.pml4_vaddr
        || facts.guard_vaddr != spec.guard_vaddr
        || !facts.initial_embedded_mappings_only
    {
        return Err(PccElfError::new(
            crate::loader_image::E_PROFILE_BOOT_POLICY_MISMATCH,
            format!(
                "Verus static PVH boot facts disagree with compiled profile `{}`",
                profile.as_str()
            ),
        ));
    }

    // Extract & verify exact placed ELF RX byte ranges from the SAME immutable `img`.
    let root_linked_rx = img
        .rx_range(*entry_vaddr, linked_len)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    if let Some((_, expected_root_artifact_blake3)) = fixed_root_pins {
        if root_linked_rx.range_blake3() != expected_root_artifact_blake3 {
            return Err(PccElfError::new(
                E_LOADER_RANGE_BLAKE3_MISMATCH,
                format!(
                    "profile `{}` root `{entry_symbol}` [0x{:x}..+0x{:x}) BLAKE3 `{}` disagrees with compiled profile `{}`",
                    profile.as_str(),
                    root_linked_rx.vaddr(),
                    root_linked_rx.len(),
                    bytes_to_hex(&root_linked_rx.range_blake3()),
                    bytes_to_hex(&expected_root_artifact_blake3)
                ),
            ));
        }
    }
    let root_caller_rx = img
        .rx_range(*entry_vaddr, R5_COMPOSED_ROOT_CALLER_LEN)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    let mut child_rx_ranges = Vec::with_capacity(4);
    let mut child_vaddr_lens = Vec::with_capacity(4);
    let pinned_children = if is_parametric {
        &R5_COMPOSED_CHILDREN[..3]
    } else {
        &R5_COMPOSED_CHILDREN[..]
    };
    for child in pinned_children {
        let rx = img
            .rx_range(child.vaddr, child.len)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        let expected_b3 = decode_const_hex_32(child.raw_text_blake3);
        if rx.range_blake3() != expected_b3 {
            return Err(PccElfError::new(
                E_LOADER_RANGE_BLAKE3_MISMATCH,
                format!(
                    "profile `{}` child `{}` [0x{:x}..+0x{:x}) BLAKE3 `{}` disagrees with compiled profile `{}`",
                    profile.as_str(),
                    child.fn_name,
                    rx.vaddr(),
                    rx.len(),
                    bytes_to_hex(&rx.range_blake3()),
                    child.raw_text_blake3
                ),
            ));
        }
        child_vaddr_lens.push((child.vaddr, child.len));
        child_rx_ranges.push(rx);
    }
    if is_parametric {
        let cand_len_u64 = linked_len - COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET as u64;
        let child3_rx = img
            .rx_range(R5_COMPOSED_NVME_QUEUE_V2_VADDR, cand_len_u64)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        child_vaddr_lens.push((R5_COMPOSED_NVME_QUEUE_V2_VADDR, cand_len_u64));
        child_rx_ranges.push(child3_rx);
    }

    let linked_slice = img
        .rx_slice(&root_linked_rx)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    if !is_parametric {
        let mut covered_in_root = vec![false; linked_slice.len()];
        for b in &mut covered_in_root[..R5_COMPOSED_ROOT_CALLER_LEN as usize] {
            *b = true;
        }
        for child in &R5_COMPOSED_CHILDREN {
            let start = child.offset_in_root;
            let end = start + child.len as usize;
            for b in &mut covered_in_root[start..end] {
                *b = true;
            }
        }
        let mut pad_count = 0u64;
        for (off, (&byte, &is_body)) in linked_slice.iter().zip(covered_in_root.iter()).enumerate() {
            if !is_body {
                if byte != 0xCC {
                    return Err(PccElfError::new(
                        E_LOADER_RANGE_BLAKE3_MISMATCH,
                        format!(
                            "non-0xCC inter-function gap byte 0x{byte:02x} at root offset +{off}"
                        ),
                    ));
                }
                pad_count += 1;
            }
        }
        if pad_count != R5_COMPOSED_ROOT_PADDING_BYTES {
            return Err(PccElfError::new(
                E_LOADER_RANGE_BLAKE3_MISMATCH,
                format!(
                    "root padding bytes ({pad_count}) disagrees with expected ({R5_COMPOSED_ROOT_PADDING_BYTES})"
                ),
            ));
        }
    }

    // Compute exact non-padding RX coverage (`caller_body ∪ 4 child bodies`).
    let mut non_padding_ranges = Vec::with_capacity(5);
    non_padding_ranges.push(root_caller_rx);
    non_padding_ranges.extend(child_rx_ranges.iter().copied());
    let rx_coverage = img
        .compute_rx_coverage(&non_padding_ranges)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    // Witness 2: Hardened composed NVMe hardware-bridge audit on the SAME immutable `img`!
    let bridge_spec = build_consumer_composed_nvme_bridge_spec(
        *entry_vaddr,
        linked_len,
        R5_COMPOSED_ROOT_CALLER_LEN,
        &child_vaddr_lens,
    );
    let bridge_receipt = audit_composed_nvme_bridge_for_image(&img, &bridge_spec)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    if bridge_receipt.image_blake3() != img.image_blake3()
        || bridge_receipt.image_generation() != img.image_generation()
        || bridge_receipt.proven_body_bytes() != rx_coverage.admitted_rx_union_bytes
        || bridge_receipt.total_exec_mapped_bytes() != rx_coverage.total_exec_rx_bytes
        || bridge_receipt.unverified_rx_bytes() != rx_coverage.unverified_rx_bytes
    {
        return Err(PccElfError::new(
            crate::loader_image::E_PROFILE_COMPOSED_WITNESS_MISMATCH,
            "ComposedNvmeBridgeReceipt accounting or generation disagrees with LoaderImage non-padding RX coverage",
        ));
    }

    // Witness 5: Dual-gate monotonic RX ratchet on the SAME generation!
    let (predecessor, ratchet_policy) = match ratchet_override {
        Some(ov) => (ov.predecessor, ov.policy),
        None => {
            let (pred, expected_pred_hex) = if is_parametric {
                (
                    compiled_r5_hw_parametric_predecessor_baseline(),
                    R5_HW_PARAMETRIC_PREDECESSOR_BASELINE_BLAKE3,
                )
            } else {
                (
                    compiled_r5_hw_predecessor_baseline(),
                    R5_HW_PREDECESSOR_BASELINE_BLAKE3,
                )
            };
            let expected_pred_b3 = decode_const_hex_32(expected_pred_hex);
            if pred.baseline_blake3 != expected_pred_b3 {
                return Err(PccElfError::new(
                    crate::bridge_audit::E_RATCHET_UNAUTHENTICATED_PREDECESSOR,
                    format!(
                        "compiled predecessor baseline digest `{}` disagrees with pinned `{expected_pred_hex}`",
                        bytes_to_hex(&pred.baseline_blake3)
                    ),
                ));
            }
            (
                pred,
                RatchetPolicy {
                    profile_id: profile.as_str().to_string(),
                    frozen_ceiling: spec.max_unverified_rx_bytes,
                    require_strict_reduction: true,
                    expected_predecessor_baseline_blake3: expected_pred_b3,
                },
            )
        }
    };
    let ratchet_verdict =
        evaluate_composed_nvme_ratchets(&bridge_receipt, &predecessor, &ratchet_policy)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
    if ratchet_verdict.image_generation() != img.image_generation() {
        return Err(PccElfError::new(
            crate::loader_image::E_LOADER_IMAGE_MISMATCH,
            format!(
                "RatchetVerdict generation ({}) disagrees with LoaderImage generation ({})",
                ratchet_verdict.image_generation(),
                img.image_generation()
            ),
        ));
    }

    let root_ssa_file = ssa_path
        .clone()
        .unwrap_or_else(|| PathBuf::from(DEFAULT_R5_COMPOSED_ROOT_SSA_PATH));
    let approval_path = approval_path_override
        .map(Path::to_path_buf)
        .unwrap_or_else(|| resolve_step2_dossier_approval_path(proof_dir, &root_ssa_file));
    let dossier_approval =
        VerifiedDossierApproval::verify_step2_composed_nvme_approval_path(&approval_path)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
    let dossier_approval_blake3_hex = bytes_to_hex(&dossier_approval.approval_blake3());
    let role_bundle =
        load_and_check_r5_composed_ssa_and_roles_unified(&root_ssa_file, cand_nvme_ssa_file)?;
    if let Some((expected_root_ssa_blake3, _)) = fixed_root_pins {
        let expected_root_ssa_hex = bytes_to_hex(&expected_root_ssa_blake3);
        if role_bundle.root_prog.ssa_blake3() != expected_root_ssa_hex {
            return Err(PccElfError::new(
                "E_PCC_SSA_HASH_MISMATCH",
                format!(
                    "composed root SSA `{}` canonical_ssa_blake3 `{}` disagrees with compiled profile `{expected_root_ssa_hex}`",
                    root_ssa_file.display(),
                    role_bundle.root_prog.ssa_blake3()
                ),
            ));
        }
    }

    let child_stacks: [usize; 4] = [
        R5_COMPOSED_CHILDREN[0].static_stack_bytes,
        R5_COMPOSED_CHILDREN[1].static_stack_bytes,
        R5_COMPOSED_CHILDREN[2].static_stack_bytes,
        role_bundle.cand_nvme_stack_bytes,
    ];

    let boot_summary = ReleaseProfileBootAuditSummary {
        boot_entry_vaddr: facts.boot_entry_vaddr,
        xen_phys32_entry: facts.xen_phys32_entry,
        pml4_vaddr: facts.pml4_vaddr,
        guard_vaddr: facts.guard_vaddr,
        pt_load_count: facts.pt_load_count,
        table_pages_visited: facts.table_pages_visited,
        present_2m_leaves: facts.present_2m_leaves,
        present_4k_leaves: facts.present_4k_leaves,
        exec_leaf_count: facts.exec_leaf_count,
        writable_leaf_count: facts.writable_leaf_count,
        initial_embedded_mappings_only: facts.initial_embedded_mappings_only,
    };
    let (bridge_summary, hw_assumptions) = summarize_composed_bridge(&bridge_receipt);
    let ratchet_summary = summarize_ratchet_verdict(&ratchet_verdict, &predecessor);

    if !*require_live_replay {
        let child_summaries: Vec<ReleaseProfileChildEntrySummary> = (0..4)
            .map(|idx| {
                let c = &R5_COMPOSED_CHILDREN[idx];
                ReleaseProfileChildEntrySummary {
                    impl_id: c.impl_id.to_string(),
                    fn_name: role_bundle.child_progs[idx].fn_name().to_string(),
                    sw_import_id: role_bundle.child_import_ids[idx].to_hex(),
                    entry_vaddr: child_rx_ranges[idx].vaddr(),
                    offset_in_root: c.offset_in_root,
                    len: child_rx_ranges[idx].len(),
                    raw_text_blake3: bytes_to_hex(&child_rx_ranges[idx].range_blake3()),
                    canonical_ssa_blake3: role_bundle.child_progs[idx].ssa_blake3().to_string(),
                    static_stack_bound_bytes: child_stacks[idx],
                    live_replayed: false,
                    release_receipt_blake3: None,
                }
            })
            .collect();
        let entry_summary = ReleaseProfileEntrySummary {
            entry_symbol: entry_symbol.clone(),
            entry_vaddr: root_linked_rx.vaddr(),
            file_offset: root_linked_rx.file_offset(),
            len: root_linked_rx.len(),
            range_blake3: bytes_to_hex(&root_linked_rx.range_blake3()),
            spec_id: bytes_to_hex(expected_spec_id),
            contract_id: bytes_to_hex(expected_contract_id),
            abi_id: bytes_to_hex(expected_abi_id),
            canonical_ssa_blake3: role_bundle.root_prog.ssa_blake3().to_string(),
            source_observation_model: required_source_observation_model.clone(),
            target_observation_model: required_target_observation_model.clone(),
            composition_theorem: required_composition_theorem.clone(),
            live_replayed: false,
            release_receipt_blake3: None,
        };
        return Ok(ReleaseProfileReport {
            schema: PCC_RELEASE_PROFILE_REPORT_SCHEMA.to_string(),
            profile: profile.as_str().to_string(),
            status: "verified_static_unreplayed".to_string(),
            passed: true,
            admitted: false,
            live_replayed: false,
            authority_mode: "static-profile-check-unreplayed".to_string(),
            image_blake3: bytes_to_hex(&img.image_blake3()),
            image_generation: img.image_generation(),
            admitted_os_image_digest: None,
            boot_audit: boot_summary,
            total_exec_rx_bytes: rx_coverage.total_exec_rx_bytes,
            covered_rx_bytes: rx_coverage.admitted_rx_union_bytes,
            unverified_rx_bytes: rx_coverage.unverified_rx_bytes,
            max_unverified_rx_bytes: spec.max_unverified_rx_bytes,
            trailing_0xcc_padding_bytes: trailing_0xcc_opt,
            entries: vec![entry_summary],
            dossier_blake3: Some(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3.to_string()),
            dossier_approval_blake3: Some(dossier_approval_blake3_hex),
            release_receipt: None,
            certified_root_graph: None,
            composed_bridge_audit: Some(bridge_summary),
            ratchet_verdict: Some(ratchet_summary),
            child_entries: Some(child_summaries),
            hardware_assumptions: Some(hw_assumptions),
        });
    }

    // Witness 4: Live triple-kernel Lean 4.35 certification for ALL 4 child leaves AND composed root!
    let verified_tc = resolve_and_verify_lean_toolchain(lean_bin, trust)?;
    let pinned_tc = match PinnedToolchain::classify(&verified_tc.lean_bin, trust)? {
        CustodyMode::PinnedRelease(tc) => tc,
        CustodyMode::DevUnpinned {
            reason,
            lean_bin: _,
            lean_binary_sha256: _,
        } => {
            return Err(PccElfError::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                format!(
                    "--require-live-replay demands pinned Lean 4.35 triple-kernel custody: {reason}"
                ),
            ));
        }
    };
    let canonical_proof_dir = canonicalize_store_world_proof_dir(proof_dir)?;
    let checker = ReleaseChecker::new(pinned_tc, *timeout_ms, olean_dir.clone());

    let child_slices: [&[u8]; 4] = [
        img.rx_slice(&child_rx_ranges[0])
            .map_err(|e| PccElfError::new(e.code, e.message))?,
        img.rx_slice(&child_rx_ranges[1])
            .map_err(|e| PccElfError::new(e.code, e.message))?,
        img.rx_slice(&child_rx_ranges[2])
            .map_err(|e| PccElfError::new(e.code, e.message))?,
        img.rx_slice(&child_rx_ranges[3])
            .map_err(|e| PccElfError::new(e.code, e.message))?,
    ];
    let cand_import_id_hex = role_bundle.child_import_ids[3].to_hex();
    let empty_bindings = BTreeMap::new();
    let mut obligations: Vec<BoundObligation<'_>> = Vec::with_capacity(5);
    let root_closure = if is_parametric {
        obligations.push(BoundObligation::for_composed_nvme_auth_parametric(
            ComposedNvmeAuthParametricObligationInput {
                cand_root_prog: &role_bundle.root_prog,
                cand_nvme_prog: &role_bundle.child_progs[3],
                cand_nvme_import_id_hex: &cand_import_id_hex,
                fn_name: entry_symbol,
                linked_root_bytes: linked_slice,
                pinned_child_bytes: [child_slices[0], child_slices[1], child_slices[2]],
                cand_nvme_bytes: child_slices[3],
                cand_nvme_stack_bytes: role_bundle.cand_nvme_stack_bytes,
                root_peak_stack_bytes: role_bundle.root_peak_stack_bytes,
                proof_dir: &canonical_proof_dir,
            },
        )?);
        ApprovedSourceClosure::ComposedNvmeAuthParametric
    } else {
        ApprovedSourceClosure::ComposedNvmeAuthE2E
    };
    for idx in 0..4 {
        obligations.push(BoundObligation::for_store_world_ssa(
            StoreWorldSsaObligationInput {
                parsed: &role_bundle.child_progs[idx],
                fn_name: role_bundle.child_progs[idx].fn_name(),
                caller_len: child_slices[idx].len(),
                linked_image_bytes: child_slices[idx],
                verified_callees: &[],
                direct_sw_bindings: &empty_bindings,
                sw_store: None,
                admitted_sw_oleans: &[],
                export_lifted: false,
                static_stack_bound_bytes: child_stacks[idx],
                proof_dir: &canonical_proof_dir,
            },
        )?);
    }
    if !is_parametric {
        obligations.push(BoundObligation::for_composed_nvme_auth_e2e(
            ComposedNvmeAuthE2EObligationInput {
                parsed: &role_bundle.root_prog,
                fn_name: entry_symbol,
                linked_root_bytes: linked_slice,
                child_bytes: child_slices,
                static_stack_bound_bytes: R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES,
                proof_dir: &canonical_proof_dir,
            },
        )?);
    }

    let mut evidences = checker.certify_batch_sharing_cold_base(
        root_closure,
        &canonical_proof_dir,
        obligations,
    )?;
    if evidences.len() != 5 {
        return Err(PccElfError::new(
            "E_RELEASE_GATE_FAILED",
            format!("expected 5 certified evidences (composed root + 4 children), got {}", evidences.len()),
        ));
    }
    let root_evidence = if is_parametric {
        evidences.remove(0)
    } else {
        evidences.pop().ok_or_else(|| {
            PccElfError::new("E_RELEASE_GATE_FAILED", "missing composed root evidence")
        })?
    };
    let child_evidences = evidences;

    let release_policy = ReleasePolicy::pinned_435();
    let mut child_v2_receipts: Vec<ReleaseReceipt> = Vec::with_capacity(4);
    for (idx, ev) in child_evidences.iter().enumerate() {
        let v2_rec = ReleaseReceipt::from_evidence(ev);
        revalidate_v2_release_receipt_against_policy(
            &v2_rec,
            ev,
            &release_policy,
            ApprovedSourceClosure::StoreWorld,
            &format!("child[{idx}]"),
        )?;
        child_v2_receipts.push(v2_rec);
    }
    let root_v2_receipt = ReleaseReceipt::from_evidence(&root_evidence);
    revalidate_v2_release_receipt_against_policy(
        &root_v2_receipt,
        &root_evidence,
        &release_policy,
        root_closure,
        "root",
    )?;

    // Witness 3 (Full Live Graph): mint ALL 5 live `NodeReceiptAttestation`s directly from
    // `ReleaseEvidence` + `ReleaseReceipt` with dynamic Child 3 / root stack bounds & lengths!
    let mut child_raw_b3: Vec<String> = Vec::with_capacity(4);
    let mut child_text_b3: Vec<String> = Vec::with_capacity(4);
    let mut child_attestations: Vec<NodeReceiptAttestation> = Vec::with_capacity(4);
    let mut child_summaries: Vec<ReleaseProfileChildEntrySummary> = Vec::with_capacity(4);

    for idx in 0..4 {
        let c = &R5_COMPOSED_CHILDREN[idx];
        let ev = &child_evidences[idx];
        let v2_rec = &child_v2_receipts[idx];
        let bytes = child_slices[idx];
        let raw_b3 = bytes_to_hex(&child_rx_ranges[idx].range_blake3());
        let text_b3 = hash_pcc_text_bytes(bytes);

        let att = NodeReceiptAttestation::from_live_release_evidence(
            LiveReleaseEvidenceAttestationInput {
                impl_id: c.impl_id,
                evidence: ev,
                receipt: v2_rec,
                artifact_bytes: bytes,
                caller_len: bytes.len(),
                proved_stack_bound: child_stacks[idx] as u64,
                embedded_callees: Vec::new(),
                call_sites: Vec::new(),
            },
        )
        .map_err(|e| PccElfError::new(e.code, e.message))?;

        child_summaries.push(ReleaseProfileChildEntrySummary {
            impl_id: c.impl_id.to_string(),
            fn_name: role_bundle.child_progs[idx].fn_name().to_string(),
            sw_import_id: role_bundle.child_import_ids[idx].to_hex(),
            entry_vaddr: child_rx_ranges[idx].vaddr(),
            offset_in_root: c.offset_in_root,
            len: child_rx_ranges[idx].len(),
            raw_text_blake3: raw_b3.clone(),
            canonical_ssa_blake3: role_bundle.child_progs[idx].ssa_blake3().to_string(),
            static_stack_bound_bytes: child_stacks[idx],
            live_replayed: true,
            release_receipt_blake3: Some(v2_rec.receipt_blake3().to_string()),
        });
        child_raw_b3.push(raw_b3);
        child_text_b3.push(text_b3);
        child_attestations.push(att);
    }

    let root_embedded_callees: Vec<VerifiedEmbeddedCallee> = (0..4)
        .map(|idx| {
            let c = &R5_COMPOSED_CHILDREN[idx];
            let child_len = child_rx_ranges[idx].len();
            VerifiedEmbeddedCallee {
                fn_name: role_bundle.child_progs[idx].fn_name().to_string(),
                code_blake3: child_raw_b3[idx].clone(),
                text_blake3: child_text_b3[idx].clone(),
                ssa_blake3: role_bundle.child_progs[idx].ssa_blake3().to_string(),
                contract_blake3: None,
                text_offset: Some(c.offset_in_root as u64),
                text_size_bytes: Some(child_len as usize),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: child_len,
                }],
            }
        })
        .collect();

    let mut impl_id_to_child_idx: BTreeMap<&str, usize> = BTreeMap::new();
    for (idx, c) in R5_COMPOSED_CHILDREN.iter().enumerate() {
        impl_id_to_child_idx.insert(c.impl_id, idx);
    }
    let mut root_call_sites_info: Vec<VerifiedCallSiteInfo> =
        Vec::with_capacity(role_bundle.parsed_root_sites.len());
    for site in &role_bundle.parsed_root_sites {
        let &cidx = impl_id_to_child_idx
            .get(site.callee_impl_id.as_str())
            .ok_or_else(|| {
                PccElfError::new(
                    "E_GRAPH_THREE_WAY_SITE_MISMATCH",
                    format!(
                        "unexpected parsed call_sw callee impl_id `{}` at site {}",
                        site.callee_impl_id, site.site_id
                    ),
                )
            })?;
        root_call_sites_info.push(VerifiedCallSiteInfo {
            site_id: format!("site_{}", site.site_id),
            callee_index: cidx,
            callee_fn: role_bundle.child_progs[cidx].fn_name().to_string(),
            callee_code_blake3: child_raw_b3[cidx].clone(),
            callee_ssa_blake3: role_bundle.child_progs[cidx].ssa_blake3().to_string(),
            callee_contract_blake3: None,
        });
    }

    const ROOT_IMPL_ID: &str = "impl_os_step_root_nvme_auth";
    let root_att = NodeReceiptAttestation::from_live_release_evidence(
        LiveReleaseEvidenceAttestationInput {
            impl_id: ROOT_IMPL_ID,
            evidence: &root_evidence,
            receipt: &root_v2_receipt,
            artifact_bytes: linked_slice,
            caller_len: R5_COMPOSED_ROOT_CALLER_LEN as usize,
            proved_stack_bound: role_bundle.root_peak_stack_bytes as u64,
            embedded_callees: root_embedded_callees,
            call_sites: root_call_sites_info,
        },
    )
    .map_err(|e| PccElfError::new(e.code, e.message))?;

    let clobbers = derive_sysv_x86_64_clobbers(&BTreeSet::new());
    let mk_leaf_node = |cidx: usize, arena_bytes: u64| LinkNode {
        impl_id: R5_COMPOSED_CHILDREN[cidx].impl_id.to_string(),
        spec_id: None,
        contract_id: child_attestations[cidx].contract_id().to_string(),
        abi_id: child_attestations[cidx].abi_id().to_string(),
        artifact_blake3: Some(child_attestations[cidx].artifact_blake3().to_string()),
        receipt_blake3: Some(child_attestations[cidx].receipt_blake3().to_string()),
        target_fabric: TargetFabric::X86_64,
        tier: VerifyTier::T1NativeBytes,
        isa_required: Vec::new(),
        checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
        max_stack_bytes: child_stacks[cidx] as u64,
        live_stack_bytes: child_stacks[cidx] as u64,
        clobbers: clobbers.clone(),
        step_grade: None,
        caps: Vec::new(),
        oom_success_region: OomSuccessRegion::Scalar(0),
        repr_id: None,
        repr_descriptor: None,
        rx_pages: Vec::new(),
        rx_bytes: child_rx_ranges[cidx].len(),
        arena_bytes,
        rank: 0,
        callee_assumptions: Vec::new(),
    };

    let sorted_order: [(usize, u64); 4] = [
        (1, 2048), // 0: impl_cap_arena
        (2, 4096), // 1: impl_gpu_compositor_auth
        (0, 4096), // 2: impl_nvme_boot_init
        (3, 4096), // 3: impl_nvme_queue_v2 (candidate)
    ];
    let mut impl_to_node_idx: BTreeMap<&str, usize> = BTreeMap::new();
    let mut nodes: Vec<LinkNode> = Vec::with_capacity(5);
    let mut attestations: Vec<NodeReceiptAttestation> = Vec::with_capacity(5);
    let mut bindings: Vec<RootGraphNodeBinding> = Vec::with_capacity(5);

    for (node_idx, &(cidx, arena_bytes)) in sorted_order.iter().enumerate() {
        let c = &R5_COMPOSED_CHILDREN[cidx];
        impl_to_node_idx.insert(c.impl_id, node_idx);
        nodes.push(mk_leaf_node(cidx, arena_bytes));
        attestations.push(child_attestations[cidx].clone());
        let sw_entry = role_bundle
            .catalog
            .resolve_exact(&role_bundle.child_import_ids[cidx])
            .map_err(|e| PccElfError::new(e.code(), e.message().to_string()))?
            .clone();
        bindings.push(RootGraphNodeBinding {
            impl_id: c.impl_id.to_string(),
            sw_import_entry: Some(sw_entry),
            rx_range: child_rx_ranges[cidx],
            entry_vaddr: c.vaddr,
            caller_code_len: None,
            parsed_call_sw_sites: Vec::new(),
        });
    }

    let mut root_assumptions: Vec<CallSiteAssumption> =
        Vec::with_capacity(role_bundle.parsed_root_sites.len());
    let mut edges: Vec<LinkEdge> = Vec::with_capacity(role_bundle.parsed_root_sites.len());
    for site in &role_bundle.parsed_root_sites {
        let &callee_node_idx = impl_to_node_idx
            .get(site.callee_impl_id.as_str())
            .ok_or_else(|| {
                PccElfError::new(
                    "E_GRAPH_THREE_WAY_SITE_MISMATCH",
                    format!("unknown callee impl_id `{}`", site.callee_impl_id),
                )
            })?;
        let &cidx = impl_id_to_child_idx
            .get(site.callee_impl_id.as_str())
            .ok_or_else(|| {
                PccElfError::new(
                    "E_GRAPH_THREE_WAY_SITE_MISMATCH",
                    format!("unknown callee child idx `{}`", site.callee_impl_id),
                )
            })?;
        root_assumptions.push(CallSiteAssumption {
            site_id: site.site_id,
            expected_contract_id: child_attestations[cidx].contract_id().to_string(),
            expected_spec_id: None,
            assumed_abi_id: None,
            target_fabric: TargetFabric::X86_64,
            max_stack_bytes: child_stacks[cidx] as u64,
            allowed_clobbers: clobbers.clone(),
            step_grade: None,
            caps: Vec::new(),
            oom_success_region: OomSuccessRegion::Scalar(0),
            expected_repr_id: None,
            caller_live_stack: R5_COMPOSED_ROOT_LIVE_STACK_BYTES,
            call_overhead: 8,
        });
        edges.push(LinkEdge {
            caller_idx: 4,
            site_id: site.site_id,
            callee_idx: callee_node_idx,
            state_token: None,
            subsumption_blake3: None,
        });
    }

    nodes.push(LinkNode {
        impl_id: ROOT_IMPL_ID.to_string(),
        spec_id: None,
        contract_id: root_att.contract_id().to_string(),
        abi_id: root_att.abi_id().to_string(),
        artifact_blake3: Some(root_att.artifact_blake3().to_string()),
        receipt_blake3: Some(root_att.receipt_blake3().to_string()),
        target_fabric: TargetFabric::X86_64,
        tier: VerifyTier::T1NativeBytes,
        isa_required: Vec::new(),
        checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
        max_stack_bytes: role_bundle.root_peak_stack_bytes as u64,
        live_stack_bytes: R5_COMPOSED_ROOT_LIVE_STACK_BYTES,
        clobbers,
        step_grade: None,
        caps: Vec::new(),
        oom_success_region: OomSuccessRegion::Scalar(0),
        repr_id: None,
        repr_descriptor: None,
        rx_pages: Vec::new(),
        rx_bytes: linked_len,
        arena_bytes: 16384,
        rank: 1,
        callee_assumptions: root_assumptions,
    });
    attestations.push(root_att);
    bindings.push(RootGraphNodeBinding {
        impl_id: ROOT_IMPL_ID.to_string(),
        sw_import_entry: None,
        rx_range: root_linked_rx,
        entry_vaddr: *entry_vaddr,
        caller_code_len: Some(R5_COMPOSED_ROOT_CALLER_LEN),
        parsed_call_sw_sites: role_bundle.parsed_root_sites.clone(),
    });

    let mut manifest = LinksetManifest {
        schema: LINKSET_SCHEMA.to_string(),
        root_idx: 4,
        nodes,
        edges,
        rx_page_budget: 16,
        rx_page_size: Some(DEFAULT_RX_PAGE_SIZE),
        rx_byte_budget: Some(65_536),
        heap_budget: 65_536,
        max_instances: 16,
        root_max_stack_bytes: Some(R5_COMPOSED_ROOT_ABI_MAX_STACK_BYTES),
        state_token_aliases: Vec::new(),
        linkset_blake3: None,
    };
    manifest.linkset_blake3 = Some(compute_linkset_blake3(&manifest));

    let find_site = |impl_id: &str| -> Result<u64, PccElfError> {
        role_bundle
            .parsed_root_sites
            .iter()
            .find(|s| s.callee_impl_id == impl_id)
            .map(|s| s.site_id)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE",
                    format!("parametric composed root has no parsed call_sw site calling `{impl_id}`"),
                )
            })
    };
    let graph_policy = RootGraphReleasePolicy {
        declared_root_impl_ids: vec![ROOT_IMPL_ID.to_string()],
        required_services: vec![
            RequiredServiceEdge {
                service_name: "nvme_boot_init".to_string(),
                required_event_id: "EV_BOOT_INIT".to_string(),
                root_event_site_id: find_site("impl_nvme_boot_init")?,
                service_impl_id: "impl_nvme_boot_init".to_string(),
                expected_contract_id: child_attestations[0].contract_id().to_string(),
            },
            RequiredServiceEdge {
                service_name: "cap_arena".to_string(),
                required_event_id: "EV_CAP_CHECK".to_string(),
                root_event_site_id: find_site("impl_cap_arena")?,
                service_impl_id: "impl_cap_arena".to_string(),
                expected_contract_id: child_attestations[1].contract_id().to_string(),
            },
            RequiredServiceEdge {
                service_name: "gpu_compositor_auth".to_string(),
                required_event_id: "EV_GPU_OP".to_string(),
                root_event_site_id: find_site("impl_gpu_compositor_auth")?,
                service_impl_id: "impl_gpu_compositor_auth".to_string(),
                expected_contract_id: child_attestations[2].contract_id().to_string(),
            },
            RequiredServiceEdge {
                service_name: "nvme_queue_v2".to_string(),
                required_event_id: "EV_NVME_OP".to_string(),
                root_event_site_id: find_site("impl_nvme_queue_v2")?,
                service_impl_id: "impl_nvme_queue_v2".to_string(),
                expected_contract_id: child_attestations[3].contract_id().to_string(),
            },
        ],
        admit_policy: AdmitPolicy {
            allowed_tiers: vec![VerifyTier::T1NativeBytes],
            banned_checkers: vec!["legacy-broken-checker-v0".to_string()],
            revoked_impls: Vec::new(),
            isa_profile: Vec::new(),
        },
        approved_subsumptions: BTreeMap::new(),
        require_independent_kernel: true,
    };

    let certified_graph = CertifiedRootGraph::validate_with_import_catalog(
        &img,
        &manifest,
        &graph_policy,
        &attestations,
        &bindings,
        &role_bundle.catalog,
    )
    .map_err(|e| PccElfError::new(e.code, e.message))?;

    // Construct sealed `ReplayedKernelClaim` + `AdmittedEntry` strictly from live parametric
    // `root_evidence` (using private `admit_entry_parametric` + `admit_composed_nvme_parametric_pvh`).
    let root_ssa_b3 = decode_hex_32(role_bundle.root_prog.ssa_blake3(), "root_ssa_blake3")?;
    let replayed_claim = ReplayedKernelClaim::from_release_evidence(
        &root_evidence,
        ConnectedEvidenceIdentity {
            entry_symbol: entry_symbol.clone(),
            slot_vaddr: Some(*entry_vaddr),
            spec_id: *expected_spec_id,
            contract_id: *expected_contract_id,
            abi_id: *expected_abi_id,
            canonical_ssa_blake3: root_ssa_b3,
            composition_theorem: required_composition_theorem.clone(),
        },
    )
    .map_err(|e| PccElfError::new(e.code, e.message))?;
    let contract = ComposedNvmePvhContract {
        profile_name: profile.as_str(),
        expected_boot_entry_vaddr: spec.boot_entry_vaddr,
        expected_pml4_vaddr: spec.pml4_vaddr,
        expected_guard_vaddr: spec.guard_vaddr,
        expected_dossier_blake3: decode_const_hex_32(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3),
        dossier_approval: &dossier_approval,
        max_unverified_rx_bytes: spec.max_unverified_rx_bytes,
        root_entry,
        expected_child_count: 4,
    };
    let admitted_os = if is_parametric {
        let root_admitted = img
            .admit_entry_parametric(root_entry, &replayed_claim, &root_evidence, linked_len)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        AdmittedOsImage::admit_composed_nvme_parametric_pvh(ComposedNvmeParametricAdmissionInput {
            image: &img,
            contract: &contract,
            boot_audit,
            root_admitted,
            root_evidence: &root_evidence,
            certified_graph: &certified_graph,
            bridge_receipt: &bridge_receipt,
            ratchet_verdict: &ratchet_verdict,
        })
        .map_err(|e| PccElfError::new(e.code, e.message))?
    } else {
        let root_admitted = img
            .admit_entry(root_entry, &replayed_claim)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        AdmittedOsImage::admit_composed_nvme_pvh(
            &img,
            &contract,
            boot_audit,
            root_admitted,
            &certified_graph,
            &bridge_receipt,
            &ratchet_verdict,
        )
        .map_err(|e| PccElfError::new(e.code, e.message))?
    };

    let root_v2_receipt_json = serde_json::to_value(&root_v2_receipt).map_err(|e| {
        PccElfError::new(
            "E_RELEASE_RECEIPT_INVALID",
            format!("failed serializing parametric root v2 ReleaseReceipt JSON: {e}"),
        )
    })?;

    let root_entry_summary = ReleaseProfileEntrySummary {
        entry_symbol: admitted_os.admitted_entries()[0].entry_symbol().to_string(),
        entry_vaddr: admitted_os.admitted_entries()[0].entry_vaddr(),
        file_offset: admitted_os.admitted_entries()[0].rx_range().file_offset(),
        len: admitted_os.admitted_entries()[0].rx_range().len(),
        range_blake3: bytes_to_hex(&admitted_os.admitted_entries()[0].rx_range().range_blake3()),
        spec_id: bytes_to_hex(&admitted_os.admitted_entries()[0].spec_id()),
        contract_id: bytes_to_hex(&admitted_os.admitted_entries()[0].contract_id()),
        abi_id: bytes_to_hex(&admitted_os.admitted_entries()[0].abi_id()),
        canonical_ssa_blake3: bytes_to_hex(
            &admitted_os.admitted_entries()[0].canonical_ssa_blake3(),
        ),
        source_observation_model: admitted_os.admitted_entries()[0]
            .source_observation_model()
            .to_string(),
        target_observation_model: admitted_os.admitted_entries()[0]
            .target_observation_model()
            .to_string(),
        composition_theorem: admitted_os.admitted_entries()[0]
            .composition_theorem_name()
            .to_string(),
        live_replayed: true,
        release_receipt_blake3: Some(root_v2_receipt.receipt_blake3().to_string()),
    };

    Ok(ReleaseProfileReport {
        schema: PCC_RELEASE_PROFILE_REPORT_SCHEMA.to_string(),
        profile: profile.as_str().to_string(),
        status: "admitted".to_string(),
        passed: true,
        admitted: true,
        live_replayed: true,
        authority_mode: "live-replayed-admitted-os-image".to_string(),
        image_blake3: bytes_to_hex(&admitted_os.image_blake3()),
        image_generation: admitted_os.image_generation(),
        admitted_os_image_digest: Some(bytes_to_hex(&admitted_os.admitted_image_digest())),
        boot_audit: boot_summary,
        total_exec_rx_bytes: admitted_os.total_exec_rx_bytes(),
        covered_rx_bytes: admitted_os.admitted_rx_union_bytes(),
        unverified_rx_bytes: admitted_os.unverified_rx_bytes(),
        max_unverified_rx_bytes: admitted_os.max_unverified_rx_bytes(),
        trailing_0xcc_padding_bytes: trailing_0xcc_opt,
        entries: vec![root_entry_summary],
        dossier_blake3: Some(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3.to_string()),
        dossier_approval_blake3: Some(
            admitted_os
                .dossier_approval_blake3()
                .map(|b| bytes_to_hex(&b))
                .unwrap_or(dossier_approval_blake3_hex),
        ),
        release_receipt: Some(root_v2_receipt_json),
        certified_root_graph: Some(summarize_certified_root_graph(&certified_graph)),
        composed_bridge_audit: Some(bridge_summary),
        ratchet_verdict: Some(ratchet_summary),
        child_entries: Some(child_summaries),
        hardware_assumptions: Some(hw_assumptions),
    })
}

/// Authenticated `--r5-hw` (`58,007 B` unverified RX) predecessor baseline for Step 3 parametric
/// profile `ReleaseProfile::R5HwAuthorizedNvmeSubmit` (`"r5-hw-authorized-nvme-submit"`).
pub fn compiled_r5_hw_parametric_predecessor_baseline() -> PredecessorBaseline {
    compiled_r5_hw_predecessor_baseline_for_profile(ReleaseProfile::R5HwAuthorizedNvmeSubmit)
}

/// Zero-hint trailing-`0xCC` extraction of Child 3 from the immutable `16,384 B` kernel RX window
/// (`[0x0020_1000..0x0020_5000)`), verifying exact `0xCC` padding across ALL 4 inter-function gaps
/// (`2966..2976`, `3545..3552`, `6279..6288`, `10360..10368`) AND trailing `[10368+cand_len..16384)`.
pub(crate) fn extract_parametric_child3_len_zero_hint(
    kernel_window: &[u8],
) -> Result<usize, PccElfError> {
    if kernel_window.len() != R5_COMPOSED_KERNEL_RX_WINDOW_BYTES as usize {
        return Err(PccElfError::new(
            E_PROFILE_PARAMETRIC_LAYOUT_INVALID,
            format!(
                "kernel RX window len {} != expected {}",
                kernel_window.len(),
                R5_COMPOSED_KERNEL_RX_WINDOW_BYTES
            ),
        ));
    }

    // 1. Verify ALL 4 inter-function gaps are strictly `0xCC` (`34 B` total).
    const INTER_GAPS: [(usize, usize); 4] = [
        (2_966, 2_976),
        (3_545, 3_552),
        (6_279, 6_288),
        (10_360, 10_368),
    ];
    for (start, end) in INTER_GAPS {
        for (rel, &byte) in kernel_window[start..end].iter().enumerate() {
            if byte != 0xCC {
                return Err(PccElfError::new(
                    E_PROFILE_PARAMETRIC_LAYOUT_INVALID,
                    format!(
                        "non-0xCC inter-function gap byte 0x{byte:02x} at root offset +{}",
                        start + rel
                    ),
                ));
            }
        }
    }

    // 2. Strip trailing `0xCC` bytes from `[10368..16384)` to recover exact `cand_len`.
    let child3_slot = &kernel_window[COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET..];
    let Some(last_non_cc) = child3_slot.iter().rposition(|&b| b != 0xCC) else {
        return Err(PccElfError::new(
            E_PROFILE_PARAMETRIC_LAYOUT_INVALID,
            "Child 3 slot [0x00203880..0x00205000) is entirely 0xCC padding (empty candidate)",
        ));
    };
    let cand_len = last_non_cc + 1;
    if cand_len == 0 || cand_len > COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES {
        return Err(PccElfError::new(
            E_PROFILE_PARAMETRIC_LAYOUT_INVALID,
            format!(
                "extracted Child 3 length {cand_len} B outside allowed range 1..={} B",
                COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES
            ),
        ));
    }
    if child3_slot[0] == 0xCC {
        return Err(PccElfError::new(
            E_PROFILE_PARAMETRIC_LAYOUT_INVALID,
            "Child 3 entry at offset +10368 (0x00203880) starts with 0xCC padding (wrong Child 3 offset)",
        ));
    }
    if child3_slot[cand_len - 1] != 0xC3 {
        return Err(PccElfError::new(
            E_PROFILE_PARAMETRIC_LAYOUT_INVALID,
            format!(
                "extracted Child 3 last byte is 0x{:02x}, required 0xC3 (ret)",
                child3_slot[cand_len - 1]
            ),
        ));
    }
    for (rel, &byte) in child3_slot[cand_len..].iter().enumerate() {
        if byte != 0xCC {
            return Err(PccElfError::new(
                E_PROFILE_PARAMETRIC_LAYOUT_INVALID,
                format!(
                    "non-0xCC trailing byte 0x{byte:02x} at root offset +{}",
                    COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + cand_len + rel
                ),
            ));
        }
    }
    Ok(cand_len)
}







#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc_elf::{
        PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
        PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256,
    };
    use crate::pcc_store_world::{
        StoreWorldExtractionMode, VerifiedStoreWorldCalleeInfo, VerifyStoreWorldPccReceipt,
        PCC_STORE_WORLD_RECEIPT_SCHEMA, PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
    };
    use crate::release::check::Subject;
    use crate::release::custody::{LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_TRUST_MODEL};

    fn build_synthetic_static_pvh_elf(
        p_flags: u32,
        p_filesz: u64,
        p_memsz: u64,
        code: &[u8],
    ) -> Vec<u8> {
        let total_len = 0x2000usize;
        let mut buf = vec![0u8; total_len];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        buf[24..32].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&(ELF64_PHDR_SIZE as u16).to_le_bytes());
        buf[56..58].copy_from_slice(&1u16.to_le_bytes());

        let off = ELF64_EHDR_SIZE;
        buf[off..off + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        buf[off + 4..off + 8].copy_from_slice(&p_flags.to_le_bytes());
        buf[off + 8..off + 16].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[off + 16..off + 24].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[off + 24..off + 32].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[off + 32..off + 40].copy_from_slice(&p_filesz.to_le_bytes());
        buf[off + 40..off + 48].copy_from_slice(&p_memsz.to_le_bytes());
        buf[off + 48..off + 56].copy_from_slice(&0x1000u64.to_le_bytes());

        buf[0x1000..0x1000 + code.len()].copy_from_slice(code);
        buf
    }

    fn s2_make_temp_dir(label: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-{label}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    fn locate_or_build_untrusted_lower_bin_for_test() -> PathBuf {
        static LOWER_BIN: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
        LOWER_BIN
            .get_or_init(|| {
                if let Ok(explicit) = std::env::var("NOBLE_LOWER_BIN") {
                    let p = PathBuf::from(explicit);
                    if p.is_file() {
                        return p;
                    }
                }
                if let Ok(exe) = std::env::current_exe() {
                    if let Some(profile_dir) = exe.parent().and_then(Path::parent) {
                        for cand in [
                            profile_dir.join("noble-lower"),
                            profile_dir
                                .parent()
                                .unwrap_or(profile_dir)
                                .join("release")
                                .join("noble-lower"),
                        ] {
                            if cand.is_file() {
                                return cand;
                            }
                        }
                    }
                }
                let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
                let separate_target = std::env::temp_dir().join(format!(
                    "noble-pcc-s2-w3-test-lower-target-{}",
                    std::process::id()
                ));
                let cargo_bin = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
                let status = std::process::Command::new(&cargo_bin)
                    .current_dir(&repo_root)
                    .args([
                        "build",
                        "--locked",
                        "--package",
                        "noble-lower",
                        "--bin",
                        "noble-lower",
                        "--target-dir",
                    ])
                    .arg(&separate_target)
                    .status()
                    .expect("spawn cargo build --bin noble-lower");
                assert!(
                    status.success(),
                    "failed building untrusted noble-lower test fixture binary"
                );
                let built = separate_target.join("debug").join("noble-lower");
                assert!(
                    built.is_file(),
                    "missing built noble-lower at {}",
                    built.display()
                );
                built
            })
            .clone()
    }

    fn build_real_r5_hw_composed_elf_for_test(out_elf: &Path) {
        let lower_bin = locate_or_build_untrusted_lower_bin_for_test();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let out = std::process::Command::new(&lower_bin)
            .current_dir(&repo_root)
            .args(["build-pure-noble-os", "--r5-hw-composed", "--out"])
            .arg(out_elf)
            .output()
            .expect("spawn noble-lower build-pure-noble-os --r5-hw-composed");
        assert!(
            out.status.success(),
            "noble-lower build-pure-noble-os --r5-hw-composed failed: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            out_elf.is_file(),
            "expected built --r5-hw-composed ELF at {}",
            out_elf.display()
        );
    }


    #[test]
    fn p3_verify_static_pvh_entry_succeeds_and_fails_closed_on_tamper_bss_wx() {
        use crate::loader_image::{
            E_LOADER_NON_FILE_BACKED_RX, E_LOADER_PT_LOAD_GEOMETRY,
        };
        use noble_pcc_core::elf64_loader::PF_R;

        let dir = std::env::temp_dir().join(format!(
            "noble-p3-static-pvh-entry-{}",
            std::process::id()
        ));
        let _ = fs::create_dir_all(&dir);

        let code = [0x48u8, 0x31, 0xC0, 0xC3];
        let expected_b3 = blake3::hash(&code).to_hex().to_string();

        // 1. Valid static PVH ELF64 succeeds with exact range_blake3.
        let valid_path = dir.join("valid.elf");
        let valid_elf = build_synthetic_static_pvh_elf(PF_R | PF_X, 0x40, 0x40, &code);
        fs::write(&valid_path, &valid_elf).unwrap();

        let report = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: valid_path.clone(),
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: Some(expected_b3.clone()),
            generation: 7,
        })
        .expect("valid static PVH entry must verify");
        assert_eq!(report.schema, PCC_STATIC_PVH_ENTRY_SCHEMA);
        assert!(report.verified);
        assert_eq!(report.image_generation, 7);
        assert_eq!(report.vaddr, 0x10_0000);
        assert_eq!(report.file_offset, 0x1000);
        assert_eq!(report.len, 4);
        assert_eq!(report.range_blake3, expected_b3);
        assert!(report.file_backed);
        assert!(report.wx_enforced);

        // 2. 1-bit tamper -> E_LOADER_RANGE_BLAKE3_MISMATCH.
        let mut tampered_elf = valid_elf;
        tampered_elf[0x1000] ^= 0x01;
        let tampered_path = dir.join("tampered.elf");
        fs::write(&tampered_path, &tampered_elf).unwrap();
        let err_tamper = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: tampered_path,
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: Some(expected_b3),
            generation: 7,
        })
        .expect_err("1-bit tampered RX range MUST fail closed");
        assert_eq!(err_tamper.code, E_LOADER_RANGE_BLAKE3_MISMATCH);

        // 3. Non-file-backed p_memsz > p_filesz -> E_LOADER_NON_FILE_BACKED_RX.
        let bss_path = dir.join("bss.elf");
        let bss_elf = build_synthetic_static_pvh_elf(PF_R | PF_X, 0x40, 0x100, &code);
        fs::write(&bss_path, &bss_elf).unwrap();
        let err_bss = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: bss_path,
            vaddr: 0x10_0000,
            len: 0x41,
            expected_blake3: None,
            generation: 1,
        })
        .expect_err("non-file-backed RX range extending into BSS MUST fail closed");
        assert_eq!(err_bss.code, E_LOADER_NON_FILE_BACKED_RX);

        // 4. W+X segment -> E_LOADER_PT_LOAD_GEOMETRY.
        let wx_path = dir.join("wx.elf");
        let wx_elf = build_synthetic_static_pvh_elf(PF_R | PF_W | PF_X, 0x40, 0x40, &code);
        fs::write(&wx_path, &wx_elf).unwrap();
        let err_wx = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: wx_path,
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: None,
            generation: 1,
        })
        .expect_err("W+X segment MUST fail closed");
        assert_eq!(err_wx.code, E_LOADER_PT_LOAD_GEOMETRY);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn p3_evaluate_release_claim_bundle_separates_kinds_and_fails_closed() {
        use crate::claim_registry::{
            compute_claim_id, E_CLAIM_ASSUMPTION_MISMATCH, E_CLAIM_MISSING_BYTE_REFINEMENT,
            E_CLAIM_MISSING_COMPOSITION_THEOREM, E_CLAIM_MISSING_SOURCE_PROPERTY,
        };

        let query = ReleaseKernelQuery {
            spec_id: [0x11u8; 32],
            contract_id: [0x22u8; 32],
            canonical_ssa_blake3: [0x33u8; 32],
            artifact_blake3: [0x44u8; 32],
        };

        let mk_rec = |kind: ClaimKind,
                      prop: &str,
                      artifact: [u8; 32],
                      observation_model: &str,
                      composition_theorem: Option<&str>,
                      assumptions: Vec<String>,
                      deps: Vec<[u8; 32]>| {
            let mut rec = ClaimRecord {
                claim_id: [0u8; 32],
                kind,
                proposition: prop.to_string(),
                artifact_blake3: artifact,
                entry_symbol: "os_nvme_queue_exec".to_string(),
                spec_id: query.spec_id,
                contract_id: query.contract_id,
                abi_id: [0xAAu8; 32],
                canonical_ssa_blake3: query.canonical_ssa_blake3,
                observation_model: observation_model.to_string(),
                composition_theorem: composition_theorem.map(str::to_string),
                assumptions,
                checker_closure: "lean-4.35.0+nanoda_bin-8mib+leanchecker-paranoid-fresh"
                    .to_string(),
                dependencies: deps,
            };
            rec.claim_id = compute_claim_id(&rec);
            rec
        };

        // 1. ObservedRun-only fails closed.
        let mut obs_only = ClaimRegistry::new();
        obs_only
            .register_declarative(mk_rec(
                ClaimKind::ObservedRun,
                "zen5 fuzz 5000",
                query.artifact_blake3,
                "live-zen5-silicon-observed",
                None,
                vec!["if=0".to_string()],
                vec![],
            ))
            .unwrap();
        let err_obs = evaluate_release_claim_bundle(&obs_only, std::slice::from_ref(&query))
            .expect_err("ObservedRun-only MUST fail closed");
        assert_eq!(err_obs.code, E_CLAIM_MISSING_BYTE_REFINEMENT);

        // 2. ByteRefinement without SourceProperty fails closed.
        let mut br_only = ClaimRegistry::new();
        br_only
            .register_declarative(mk_rec(
                ClaimKind::ByteRefinement,
                "bytes refine SSA",
                query.artifact_blake3,
                "x86_64-sysv-pvh",
                Some("consumer_sw_pcc_sound_connected_e2e"),
                vec!["if=0".to_string()],
                vec![],
            ))
            .unwrap();
        let err_br = evaluate_release_claim_bundle(&br_only, std::slice::from_ref(&query))
            .expect_err("ByteRefinement without SourceProperty MUST fail closed");
        assert_eq!(err_br.code, E_CLAIM_MISSING_SOURCE_PROPERTY);

        // 3. Separated observation models WITHOUT composition_theorem fail closed.
        let mut missing_thm = ClaimRegistry::new();
        let sp_nt = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            vec!["if=0".to_string()],
            vec![],
        );
        let br_nt = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA without composition theorem",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            None,
            vec!["if=0".to_string()],
            vec![sp_nt.claim_id],
        );
        missing_thm.register_declarative(sp_nt).unwrap();
        missing_thm.register_declarative(br_nt).unwrap();
        let err_nt = evaluate_release_claim_bundle(&missing_thm, std::slice::from_ref(&query))
            .expect_err("missing composition_theorem MUST fail closed");
        assert_eq!(err_nt.code, E_CLAIM_MISSING_COMPOSITION_THEOREM);

        // 4. Mismatched assumptions fail closed.
        let mut mismatch = ClaimRegistry::new();
        let sp_bad = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            vec!["if=0".to_string(), "extra".to_string()],
            vec![],
        );
        let br_bad = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            vec!["if=0".to_string()],
            vec![sp_bad.claim_id],
        );
        mismatch.register_declarative(sp_bad).unwrap();
        mismatch.register_declarative(br_bad).unwrap();
        let err_mismatch = evaluate_release_claim_bundle(&mismatch, std::slice::from_ref(&query))
            .expect_err("mismatched assumptions MUST fail closed");
        assert_eq!(err_mismatch.code, E_CLAIM_ASSUMPTION_MISMATCH);

        // 5. Joined (SourceProperty["noble-storeworld-ssa"] + ByteRefinement["x86_64-sysv-pvh"]
        //    with composition_theorem) + ObservedRun succeeds with typed counts (zero AsciiDoc
        //    parsing!) and explicit DeclarativeDisplayOnly provenance.
        let mut reg = ClaimRegistry::new();
        let assumptions = vec!["if=0".to_string(), "w^x-4kib".to_string()];
        let sp = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp.claim_id],
        );
        let obs = mk_rec(
            ClaimKind::ObservedRun,
            "zen5 fuzz 5000",
            query.artifact_blake3,
            "live-zen5-silicon-observed",
            None,
            assumptions,
            vec![],
        );
        reg.register_declarative(sp).unwrap();
        reg.register_declarative(br).unwrap();
        reg.register_declarative(obs).unwrap();

        let rep1 = evaluate_release_claim_bundle(&reg, std::slice::from_ref(&query))
            .expect("joined pair with separated observation models must pass");
        let rep2 = evaluate_release_claim_bundle(&reg, std::slice::from_ref(&query))
            .expect("joined pair must pass deterministically");
        assert_eq!(rep1, rep2);
        assert_eq!(rep1.schema, PCC_CLAIM_BUNDLE_REPORT_SCHEMA);
        assert!(rep1.passed);
        assert_eq!(rep1.provenance, "declarative-display-only");
        assert_eq!(rep1.total_records, 3);
        assert_eq!(rep1.model_theorem_count, 0);
        assert_eq!(rep1.source_property_count, 1);
        assert_eq!(rep1.byte_refinement_count, 1);
        assert_eq!(rep1.image_composition_count, 0);
        assert_eq!(rep1.observed_run_count, 1);
        assert_eq!(rep1.joined_kernels.len(), 1);
        assert_eq!(
            rep1.joined_kernels[0].source_observation_model,
            "noble-storeworld-ssa"
        );
        assert_eq!(
            rep1.joined_kernels[0].target_observation_model,
            "x86_64-sysv-pvh"
        );
        assert_eq!(
            rep1.joined_kernels[0].composition_theorem,
            "consumer_sw_pcc_sound_connected_e2e"
        );
        assert_eq!(
            rep1.joined_kernels[0].provenance,
            "declarative-display-only"
        );
        assert!(rep1.vault_claim_table.contains("=== SourceProperty"));
        assert!(rep1.vault_claim_table.contains("=== ByteRefinement"));
        assert!(rep1.vault_claim_table.contains("=== ObservedRun"));
    }

    fn build_r5_profile_test_fixture(nvme_code: &[u8], gpu_code: &[u8]) -> Vec<u8> {
        use noble_pcc_core::elf64_loader::{ELF64_PHENTSIZE, PF_R};
        use noble_pcc_core::pvh_pt_audit::{
            PTE_NX, PTE_PRESENT, PTE_PS, PTE_WRITABLE, PT_NOTE, XEN_ELFNOTE_PHYS32_ENTRY,
        };

        let rx_file_off = 0x1000usize;
        let rx_size = (R5_RX_PAGE_COUNT as usize) * (PAGE_SIZE as usize);
        let rw_vaddr = R5_PML4_VADDR;
        let rw_file_off = rx_file_off + rx_size;
        let rw_filesz = 6 * (PAGE_SIZE as usize);
        let rw_memsz = 38 * (PAGE_SIZE as usize);
        let total_len = rw_file_off + rw_filesz;
        let note_off_in_rx = 0x0f00usize;
        let note_file_off = rx_file_off + note_off_in_rx;
        let note_vaddr = R5_BOOT_ENTRY + note_off_in_rx as u64;
        let pdpt_vaddr = 0x0021_0000u64;
        let pd_vaddr = 0x0021_1000u64;
        let pt_vaddr = 0x0021_2000u64;

        let mut elf = vec![0u8; total_len];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        elf[24..32].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&3u16.to_le_bytes());

        let ph0 = 64usize;
        elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
        elf[ph0 + 8..ph0 + 16].copy_from_slice(&(rx_file_off as u64).to_le_bytes());
        elf[ph0 + 16..ph0 + 24].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[ph0 + 24..ph0 + 32].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[ph0 + 32..ph0 + 40].copy_from_slice(&(rx_size as u64).to_le_bytes());
        elf[ph0 + 40..ph0 + 48].copy_from_slice(&(rx_size as u64).to_le_bytes());
        elf[ph0 + 48..ph0 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        let ph1 = ph0 + 56;
        elf[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
        elf[ph1 + 8..ph1 + 16].copy_from_slice(&(rw_file_off as u64).to_le_bytes());
        elf[ph1 + 16..ph1 + 24].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 24..ph1 + 32].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 32..ph1 + 40].copy_from_slice(&(rw_filesz as u64).to_le_bytes());
        elf[ph1 + 40..ph1 + 48].copy_from_slice(&(rw_memsz as u64).to_le_bytes());
        elf[ph1 + 48..ph1 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        let ph2 = ph1 + 56;
        elf[ph2..ph2 + 4].copy_from_slice(&PT_NOTE.to_le_bytes());
        elf[ph2 + 4..ph2 + 8].copy_from_slice(&PF_R.to_le_bytes());
        elf[ph2 + 8..ph2 + 16].copy_from_slice(&(note_file_off as u64).to_le_bytes());
        elf[ph2 + 16..ph2 + 24].copy_from_slice(&note_vaddr.to_le_bytes());
        elf[ph2 + 24..ph2 + 32].copy_from_slice(&note_vaddr.to_le_bytes());
        elf[ph2 + 32..ph2 + 40].copy_from_slice(&20u64.to_le_bytes());
        elf[ph2 + 40..ph2 + 48].copy_from_slice(&20u64.to_le_bytes());
        elf[ph2 + 48..ph2 + 56].copy_from_slice(&4u64.to_le_bytes());

        elf[note_file_off..note_file_off + 4].copy_from_slice(&4u32.to_le_bytes());
        elf[note_file_off + 4..note_file_off + 8].copy_from_slice(&4u32.to_le_bytes());
        elf[note_file_off + 8..note_file_off + 12]
            .copy_from_slice(&XEN_ELFNOTE_PHYS32_ENTRY.to_le_bytes());
        elf[note_file_off + 12..note_file_off + 16].copy_from_slice(b"Xen\0");
        elf[note_file_off + 16..note_file_off + 20]
            .copy_from_slice(&(R5_BOOT_ENTRY as u32).to_le_bytes());

        let nvme_foff = rx_file_off + (R5_NVME_VADDR - R5_BOOT_ENTRY) as usize;
        elf[nvme_foff..nvme_foff + nvme_code.len()].copy_from_slice(nvme_code);
        let gpu_foff = rx_file_off + (R5_GPU_VADDR - R5_BOOT_ENTRY) as usize;
        elf[gpu_foff..gpu_foff + gpu_code.len()].copy_from_slice(gpu_code);

        elf[rw_file_off..rw_file_off + 8]
            .copy_from_slice(&(pdpt_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pdpt_foff = rw_file_off + PAGE_SIZE as usize;
        elf[pdpt_foff..pdpt_foff + 8]
            .copy_from_slice(&(pd_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pd_foff = rw_file_off + 2 * PAGE_SIZE as usize;
        elf[pd_foff..pd_foff + 8]
            .copy_from_slice(&(PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX).to_le_bytes());
        elf[pd_foff + 8..pd_foff + 16]
            .copy_from_slice(&(pt_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pt_foff = rw_file_off + 3 * PAGE_SIZE as usize;
        for i in 0..15usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT).to_le_bytes());
        }
        for i in 15..48usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
        }
        for i in 49..53usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
        }
        elf
    }

    #[test]
    fn nx_w2_release_profile_r5_nvme_connected_and_r5_full_kill_criteria() {
        let dir = std::env::temp_dir().join(format!(
            "noble-nx-w2-release-profile-{}",
            std::process::id()
        ));
        let _ = fs::create_dir_all(&dir);

        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_r5_profile_test_fixture(&nvme_code, &gpu_code);
        let elf_path = dir.join("r5-fixture.elf");
        fs::write(&elf_path, &elf).unwrap();

        let make_args = |profile: ReleaseProfile| VerifyReleaseProfileArgs {
            profile,
            elf_path: elf_path.clone(),
            require_live_replay: false,
            ssa_path: None,
            candidate_nvme_ssa_path: None,
            proof_dir: PathBuf::from(crate::pcc_elf::DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            olean_dir: None,
            timeout_ms: crate::pcc_store_world::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
            generation: 1,
            trust: LeanTrustOptions::default(),
        };

        // 1. Production R5HwFull is now honestly GREEN: requires BOTH connected NVMe (`0x0020d000`)
        //    and connected GPU (`0x0020e000`, `4,070 B`) obligations! Mismatched bytes at
        //    `0x0020e000` MUST fail closed with `E_LOADER_RANGE_BLAKE3_MISMATCH`.
        let mut full_fixture_spec = ReleaseProfile::R5HwFull.compiled_spec();
        assert_eq!(full_fixture_spec.entries.len(), 2);
        assert!(full_fixture_spec.entries[0].connected_proof_available);
        assert!(full_fixture_spec.entries[1].connected_proof_available);
        assert_eq!(
            bytes_to_hex(&full_fixture_spec.entries[1].expected_spec_id),
            R5_GPU_FROZEN_SPEC_ID
        );
        assert_eq!(
            bytes_to_hex(&full_fixture_spec.entries[1].expected_contract_id),
            R5_GPU_FROZEN_CONTRACT_ID
        );
        assert_eq!(
            bytes_to_hex(&full_fixture_spec.entries[1].expected_abi_id),
            R5_GPU_FROZEN_ABI_ID
        );
        full_fixture_spec.entries[0].candidate_pin = CandidatePinPolicy::PinnedCandidate {
            expected_canonical_ssa_blake3: decode_const_hex_32(R5_NVME_CANONICAL_SSA_BLAKE3),
            expected_artifact_blake3: *blake3::hash(&nvme_code).as_bytes(),
        };
        // Tampered GPU pin mismatch -> E_LOADER_RANGE_BLAKE3_MISMATCH!
        let err_gpu_tamper = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwFull),
            &full_fixture_spec,
        )
        .expect_err("mismatched GPU bytes at 0x0020e000 MUST fail closed");
        assert_eq!(err_gpu_tamper.code, E_LOADER_RANGE_BLAKE3_MISMATCH);

        // Matching BOTH NVMe + GPU bytes passes R5HwFull with exact 53,937 B uncovered RX ceiling!
        full_fixture_spec.entries[1].candidate_pin = CandidatePinPolicy::PinnedCandidate {
            expected_canonical_ssa_blake3: decode_const_hex_32(R5_GPU_CANONICAL_SSA_BLAKE3),
            expected_artifact_blake3: *blake3::hash(&gpu_code).as_bytes(),
        };
        let ok_full = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwFull),
            &full_fixture_spec,
        )
        .expect("matching R5HwFull fixture must pass static check");
        assert!(ok_full.passed);
        assert_eq!(ok_full.entries.len(), 2);
        assert_eq!(ok_full.covered_rx_bytes, R5_NVME_LEN + R5_GPU_LEN);
        assert_eq!(
            ok_full.unverified_rx_bytes,
            R5_HW_FULL_MAX_UNVERIFIED_RX_BYTES
        );
        assert_eq!(ok_full.unverified_rx_bytes, 53_937);
        assert_eq!(ok_full.entries[1].spec_id, R5_GPU_FROZEN_SPEC_ID);
        assert_eq!(ok_full.entries[1].contract_id, R5_GPU_FROZEN_CONTRACT_ID);
        assert_eq!(ok_full.entries[1].abi_id, R5_GPU_FROZEN_ABI_ID);

        // Dedicated negative control: generic non-connected GPU StoreWorld evidence MUST still
        // fail closed with `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE`!
        let gpu_ssa_b3 = decode_const_hex_32(R5_GPU_CANONICAL_SSA_BLAKE3);
        let gpu_art_b3 = *blake3::hash(&gpu_code).as_bytes();
        let generic_gpu_ev = crate::release::check::ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            Subject::StoreWorld {
                fn_name: "os_gpu_compositor_exec".to_string(),
                ssa_blake3: gpu_ssa_b3,
                elf_text_blake3: gpu_art_b3,
                stmt_blake3: [0x11u8; 32],
            },
            vec![
                "sw_store_world_pcc_sound".to_string(),
                "sw_inclusive_resource_sound".to_string(),
                "sw_entry_pre_nonvacuous".to_string(),
            ],
            [0x22u8; 32],
            Some(R5_GPU_STATIC_STACK_BOUND_BYTES as u64),
        );
        let err_generic_gpu = crate::loader_image::ReplayedKernelClaim::from_release_evidence(
            &generic_gpu_ev,
            crate::loader_image::ConnectedEvidenceIdentity {
                entry_symbol: "os_gpu_compositor_exec".to_string(),
                slot_vaddr: Some(R5_GPU_VADDR),
                spec_id: full_fixture_spec.entries[1].expected_spec_id,
                contract_id: full_fixture_spec.entries[1].expected_contract_id,
                abi_id: full_fixture_spec.entries[1].expected_abi_id,
                canonical_ssa_blake3: gpu_ssa_b3,
                composition_theorem: CONNECTED_GPU_E2E_THEOREM.to_string(),
            },
        )
        .expect_err("generic non-connected GPU evidence MUST fail closed");
        assert_eq!(err_generic_gpu.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        // BehavioralContractOnly MUST remain strictly refused on R5HwFull!
        let mut full_beh_spec = full_fixture_spec.clone();
        full_beh_spec.entries[1].candidate_pin = CandidatePinPolicy::BehavioralContractOnly;
        let err_full_beh = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwFull),
            &full_beh_spec,
        )
        .expect_err("R5HwFull MUST refuse BehavioralContractOnly");
        assert_eq!(err_full_beh.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);

        // 2. Production R5HwNvmeConnected rejects mismatched bytes at 0x0020d000 with
        //    E_LOADER_RANGE_BLAKE3_MISMATCH!
        let err_bad_bytes =
            run_verify_release_profile(&make_args(ReleaseProfile::R5HwNvmeConnected))
                .expect_err("mismatched NVMe bytes MUST fail closed");
        assert_eq!(err_bad_bytes.code, E_LOADER_RANGE_BLAKE3_MISMATCH);

        // 3. Matching R5HwNvmeConnected spec passes with exact Verus boot facts and exact
        //    58,007 B uncovered RX bytes, honestly reporting admitted=false, live_replayed=false!
        let mut fixture_spec = ReleaseProfile::R5HwNvmeConnected.compiled_spec();
        fixture_spec.entries[0].candidate_pin = CandidatePinPolicy::PinnedCandidate {
            expected_canonical_ssa_blake3: decode_const_hex_32(R5_NVME_CANONICAL_SSA_BLAKE3),
            expected_artifact_blake3: *blake3::hash(&nvme_code).as_bytes(),
        };
        let ok = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwNvmeConnected),
            &fixture_spec,
        )
        .expect("matching R5HwNvmeConnected fixture must pass static check");
        assert!(ok.passed);
        assert!(!ok.admitted);
        assert!(!ok.live_replayed);
        assert_eq!(ok.authority_mode, "static-profile-check-unreplayed");
        assert_eq!(ok.boot_audit.boot_entry_vaddr, R5_BOOT_ENTRY);
        assert_eq!(ok.boot_audit.pml4_vaddr, R5_PML4_VADDR);
        assert_eq!(ok.boot_audit.guard_vaddr, R5_GUARD_VADDR);
        assert!(ok.boot_audit.initial_embedded_mappings_only);
        assert_eq!(ok.total_exec_rx_bytes, R5_HW_TOTAL_RX_BYTES);
        assert_eq!(ok.covered_rx_bytes, R5_NVME_LEN);
        assert_eq!(
            ok.unverified_rx_bytes,
            R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES
        );
        assert_eq!(
            ok.max_unverified_rx_bytes,
            R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES
        );
        assert_eq!(ok.entries[0].spec_id, R5_NVME_FROZEN_SPEC_ID);
        assert_eq!(ok.entries[0].contract_id, R5_NVME_FROZEN_CONTRACT_ID);
        assert_eq!(ok.entries[0].abi_id, R5_NVME_FROZEN_ABI_ID);

        // 4. Excess uncovered RX bytes (ceiling tightened by 1 byte) MUST deny!
        let mut tight_spec = fixture_spec.clone();
        tight_spec.max_unverified_rx_bytes -= 1;
        let err_ceil = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwNvmeConnected),
            &tight_spec,
        )
        .expect_err("excess uncovered RX bytes MUST fail closed");
        assert_eq!(err_ceil.code, E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED);

        // 5. Discriminating negative control on the EXACT SAME ELF & IDENTICAL 3,433 bytes:
        //    `R5HwNvmeGenericBytesOnly` MUST fail closed with `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE`!
        let err_generic = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwNvmeGenericBytesOnly),
            &fixture_spec,
        )
        .expect_err("generic byte-refinement-only profile MUST fail closed on identical bytes");
        assert_eq!(err_generic.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        // 6. Astra Amendment #1: `CandidatePinPolicy::BehavioralContractOnly` MUST fail closed
        //    with `E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED` in BOTH static and live modes!
        let mut behavioral_spec = fixture_spec;
        behavioral_spec.entries[0].candidate_pin = CandidatePinPolicy::BehavioralContractOnly;
        let err_beh_static = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwNvmeConnected),
            &behavioral_spec,
        )
        .expect_err("BehavioralContractOnly MUST fail closed in static mode");
        assert_eq!(err_beh_static.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);

        let mut live_args = make_args(ReleaseProfile::R5HwNvmeConnected);
        live_args.require_live_replay = true;
        let err_beh_live = run_verify_release_profile_with_spec(&live_args, &behavioral_spec)
            .expect_err("BehavioralContractOnly MUST fail closed in live-replay mode");
        assert_eq!(err_beh_live.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r5_four_layer_behavioral_identity_matches_frozen_dossier_and_invariance_vectors() {
        // 1. Independently derived NVMe 4-layer digests match the frozen dossier hex digests bit-for-bit.
        let nvme_base = derive_r5_nvme_behavioral_identity();
        assert_eq!(bytes_to_hex(&nvme_base.spec_id), R5_NVME_FROZEN_SPEC_ID);
        assert_eq!(
            bytes_to_hex(&nvme_base.contract_id),
            R5_NVME_FROZEN_CONTRACT_ID
        );
        assert_eq!(bytes_to_hex(&nvme_base.abi_id), R5_NVME_FROZEN_ABI_ID);

        // Zero candidate SSA hash and zero target/stack leakage in spec_id / contract_id canonical JSON!
        assert!(!nvme_base
            .spec_canonical_json
            .contains(R5_NVME_CANONICAL_SSA_BLAKE3));
        assert!(!nvme_base
            .contract_canonical_json
            .contains(R5_NVME_CANONICAL_SSA_BLAKE3));
        assert!(!nvme_base.contract_canonical_json.contains("x86_64"));
        assert!(!nvme_base.contract_canonical_json.contains("856"));
        assert!(nvme_base
            .abi_canonical_json
            .contains("\"max_stack_bytes\":856"));
        assert!(nvme_base
            .abi_canonical_json
            .contains("\"target\":\"x86_64-sysv-pvh\""));

        // 2. All compiled release profiles carry the exact frozen NVMe identities and stay strictly
        //    `CandidatePinPolicy::PinnedCandidate`.
        for profile in [
            ReleaseProfile::R5HwNvmeConnected,
            ReleaseProfile::R5HwNvmeGenericBytesOnly,
            ReleaseProfile::R5HwFull,
        ] {
            let compiled = profile.compiled_spec();
            let nvme_entry = &compiled.entries[0];
            assert_eq!(bytes_to_hex(&nvme_entry.expected_spec_id), R5_NVME_FROZEN_SPEC_ID);
            assert_eq!(
                bytes_to_hex(&nvme_entry.expected_contract_id),
                R5_NVME_FROZEN_CONTRACT_ID
            );
            assert_eq!(bytes_to_hex(&nvme_entry.expected_abi_id), R5_NVME_FROZEN_ABI_ID);
            for entry in &compiled.entries {
                assert!(
                    matches!(
                        entry.candidate_pin,
                        CandidatePinPolicy::PinnedCandidate {
                            expected_canonical_ssa_blake3: _,
                            expected_artifact_blake3: _,
                        }
                    ),
                    "production release profile `{}` entry `{}` MUST use PinnedCandidate",
                    profile.as_str(),
                    entry.entry_symbol
                );
            }
        }

        // 3. Vector A: Changing ONLY candidate SSA/artifact bytes leaves (spec_id, contract_id, abi_id)
        //    100% UNCHANGED!
        let mut alt_candidate_entry = ReleaseProfile::R5HwNvmeConnected.compiled_spec().entries[0].clone();
        alt_candidate_entry.candidate_pin = CandidatePinPolicy::PinnedCandidate {
            expected_canonical_ssa_blake3: [0xBEu8; 32],
            expected_artifact_blake3: [0xEFu8; 32],
        };
        let nvme_rederived = derive_r5_nvme_behavioral_identity();
        assert_eq!(alt_candidate_entry.expected_spec_id, nvme_rederived.spec_id);
        assert_eq!(
            alt_candidate_entry.expected_contract_id,
            nvme_rederived.contract_id
        );
        assert_eq!(alt_candidate_entry.expected_abi_id, nvme_rederived.abi_id);

        // 4. Vector B: Changing capabilities/rights changes `contract_id` AND `abi_id`, while
        //    leaving Layer 1 `spec_id` 100% UNCHANGED!
        let nvme_extra_cap = derive_r5_nvme_behavioral_identity_with(
            vec![
                "nvme.queue.ram_state".to_string(),
                "nvme.queue.io_mailbox".to_string(),
                "nvme.queue.mmio_doorbell".to_string(),
            ],
            "x86_64-sysv-pvh",
            R5_NVME_STATIC_STACK_BOUND_BYTES as u64,
        );
        assert_eq!(nvme_extra_cap.spec_id, nvme_base.spec_id);
        assert_ne!(nvme_extra_cap.contract_id, nvme_base.contract_id);
        assert_ne!(nvme_extra_cap.abi_id, nvme_base.abi_id);

        // 5. Vector C: Changing `max_stack_bytes` OR `target` changes Layer 3 `abi_id`, while
        //    leaving Layer 1 `spec_id` AND Layer 2 `contract_id` 100% UNCHANGED!
        let nvme_bigger_stack = derive_r5_nvme_behavioral_identity_with(
            vec![
                "nvme.queue.ram_state".to_string(),
                "nvme.queue.io_mailbox".to_string(),
            ],
            "x86_64-sysv-pvh",
            (R5_NVME_STATIC_STACK_BOUND_BYTES + 128) as u64,
        );
        assert_eq!(nvme_bigger_stack.spec_id, nvme_base.spec_id);
        assert_eq!(nvme_bigger_stack.contract_id, nvme_base.contract_id);
        assert_ne!(nvme_bigger_stack.abi_id, nvme_base.abi_id);

        let nvme_arm64_target = derive_r5_nvme_behavioral_identity_with(
            vec![
                "nvme.queue.ram_state".to_string(),
                "nvme.queue.io_mailbox".to_string(),
            ],
            "aarch64-aapcs-pvh",
            R5_NVME_STATIC_STACK_BOUND_BYTES as u64,
        );
        assert_eq!(nvme_arm64_target.spec_id, nvme_base.spec_id);
        assert_eq!(nvme_arm64_target.contract_id, nvme_base.contract_id);
        assert_ne!(nvme_arm64_target.abi_id, nvme_base.abi_id);

        // 6. GPU pre-dossier identity: zero candidate SSA hash and zero target/stack leakage in
        //    `gpu_contract_id`, with identical 3-layer separation invariants!
        let gpu_base = derive_r5_gpu_pre_dossier_identity();
        assert!(!gpu_base
            .spec_canonical_json
            .contains(R5_GPU_CANONICAL_SSA_BLAKE3));
        assert!(!gpu_base
            .contract_canonical_json
            .contains(R5_GPU_CANONICAL_SSA_BLAKE3));
        assert!(!gpu_base.contract_canonical_json.contains("x86_64"));
        assert!(!gpu_base.contract_canonical_json.contains("872"));
        assert!(gpu_base
            .abi_canonical_json
            .contains("\"max_stack_bytes\":872"));

        let gpu_extra_cap = derive_r5_gpu_pre_dossier_identity_with(
            vec![
                "gpu.compositor.disp_state".to_string(),
                "gpu.compositor.io_mailbox".to_string(),
                "gpu.compositor.dma_scanout".to_string(),
            ],
            "x86_64-sysv-pvh",
            R5_GPU_STATIC_STACK_BOUND_BYTES as u64,
        );
        assert_eq!(gpu_extra_cap.spec_id, gpu_base.spec_id);
        assert_ne!(gpu_extra_cap.contract_id, gpu_base.contract_id);
        assert_ne!(gpu_extra_cap.abi_id, gpu_base.abi_id);

        let gpu_alt_stack = derive_r5_gpu_pre_dossier_identity_with(
            vec![
                "gpu.compositor.disp_state".to_string(),
                "gpu.compositor.io_mailbox".to_string(),
            ],
            "x86_64-sysv-pvh",
            (R5_GPU_STATIC_STACK_BOUND_BYTES + 64) as u64,
        );
        assert_eq!(gpu_alt_stack.spec_id, gpu_base.spec_id);
        assert_eq!(gpu_alt_stack.contract_id, gpu_base.contract_id);
        assert_ne!(gpu_alt_stack.abi_id, gpu_base.abi_id);
    }


    #[test]
    fn s2_composed_four_layer_identity_matches_frozen_dossier_bit_for_bit() {
        let id = derive_r5_composed_auth_nvme_behavioral_identity();
        assert_eq!(bytes_to_hex(&id.spec_id), R5_COMPOSED_FROZEN_SPEC_ID);
        assert_eq!(
            bytes_to_hex(&id.contract_id),
            R5_COMPOSED_FROZEN_CONTRACT_ID
        );
        assert_eq!(bytes_to_hex(&id.abi_id), R5_COMPOSED_FROZEN_ABI_ID);

        // Compare canonical JSON strings directly against the committed frozen dossier file.
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let dossier_path =
            repo_root.join("tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json");
        let dossier_raw = fs::read_to_string(&dossier_path).expect("read frozen Step 2 dossier");
        let dossier_val: serde_json::Value =
            serde_json::from_str(&dossier_raw).expect("parse frozen Step 2 dossier JSON");
        assert_eq!(
            dossier_val["spec_canonical_json"].as_str(),
            Some(id.spec_canonical_json.as_str())
        );
        assert_eq!(
            dossier_val["contract_canonical_json"].as_str(),
            Some(id.contract_canonical_json.as_str())
        );
        assert_eq!(
            dossier_val["abi_canonical_json"].as_str(),
            Some(id.abi_canonical_json.as_str())
        );
        assert_eq!(
            dossier_val["dossier"]["dossier_blake3"].as_str(),
            Some(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3)
        );

        // Zero candidate SSA hash and zero target/stack leakage in Layers 1-2.
        assert!(!id
            .spec_canonical_json
            .contains(R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3));
        assert!(!id
            .contract_canonical_json
            .contains(R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3));
        assert!(!id.contract_canonical_json.contains("x86_64"));
        assert!(!id.contract_canonical_json.contains("1536"));
        assert!(id.abi_canonical_json.contains("\"max_stack_bytes\":1536"));

        // Compiled profile spec uses strictly `CandidatePinPolicy::PinnedCandidate`.
        let compiled = ReleaseProfile::R5HwComposedAuthorizedNvme.compiled_spec();
        assert_eq!(compiled.entries.len(), 1);
        assert_eq!(
            bytes_to_hex(&compiled.entries[0].expected_spec_id),
            R5_COMPOSED_FROZEN_SPEC_ID
        );
        assert_eq!(
            bytes_to_hex(&compiled.entries[0].expected_contract_id),
            R5_COMPOSED_FROZEN_CONTRACT_ID
        );
        assert_eq!(
            bytes_to_hex(&compiled.entries[0].expected_abi_id),
            R5_COMPOSED_FROZEN_ABI_ID
        );
        assert!(matches!(
            compiled.entries[0].candidate_pin,
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3: _,
                expected_artifact_blake3: _,
            }
        ));
    }

    #[test]
    fn s2_composed_release_profile_static_and_decisive_negative_controls() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let tmp = s2_make_temp_dir("s2-w3-composed-profile-neg");
        let elf_path = tmp.join("r5-hw-composed.elf");
        build_real_r5_hw_composed_elf_for_test(&elf_path);
        let real_elf_bytes = fs::read(&elf_path).expect("read built --r5-hw-composed ELF");
        let root_ssa = repo_root.join(DEFAULT_R5_COMPOSED_ROOT_SSA_PATH);
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");

        let make_args = |path: PathBuf| VerifyReleaseProfileArgs {
            profile: ReleaseProfile::R5HwComposedAuthorizedNvme,
            elf_path: path,
            require_live_replay: false,
            ssa_path: Some(root_ssa.clone()),
            candidate_nvme_ssa_path: None,
            proof_dir: proof_dir.clone(),
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            olean_dir: None,
            timeout_ms: 120_000,
            generation: 1,
            trust: LeanTrustOptions::default(),
        };

        // 1. POSITIVE (static mode): passes Verus static PVH boot/PT audit, hardened bridge audit,
        //    5-node permit-aware OS role check, exact non-padding RX coverage (13,857 B / 6,623 B),
        //    and dual-gate monotonic ratchet (`58,007 B -> 6,623 B <= 8,192 B`), honestly reporting
        //    `admitted: false, live_replayed: false` until `--require-live-replay` runs!
        let report = run_verify_release_profile(&make_args(elf_path.clone()))
            .expect("real --r5-hw-composed ELF MUST pass static composed release profile check");
        assert!(report.passed);
        assert!(!report.admitted);
        assert!(!report.live_replayed);
        assert_eq!(report.authority_mode, "static-profile-check-unreplayed");
        assert_eq!(report.total_exec_rx_bytes, 20_480);
        assert_eq!(report.covered_rx_bytes, 13_857);
        assert_eq!(report.unverified_rx_bytes, 6_623);
        assert_eq!(
            report.max_unverified_rx_bytes,
            R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES
        );
        assert_eq!(
            report.dossier_blake3.as_deref(),
            Some(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3)
        );
        assert_eq!(
            report.dossier_approval_blake3.as_deref(),
            Some(crate::loader_image::PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3)
        );
        assert!(
            report.release_receipt.is_none(),
            "static unreplayed profile report MUST NOT carry a live v2 release_receipt"
        );
        let bridge_sum = report
            .composed_bridge_audit
            .as_ref()
            .expect("composed_bridge_audit present");
        assert_eq!(bridge_sum.bridge_to_nonroot_subsystem_edges, 0);
        assert_eq!(bridge_sum.verified_submit_tx_count, 1);
        assert_eq!(bridge_sum.verified_poll_tx_count, 1);
        let ratchet_sum = report
            .ratchet_verdict
            .as_ref()
            .expect("ratchet_verdict present");
        assert_eq!(ratchet_sum.predecessor_unverified_rx_bytes, 58_007);
        assert_eq!(ratchet_sum.candidate_unverified_rx_bytes, 6_623);
        assert_eq!(ratchet_sum.delta_vs_predecessor, -51_384);
        assert!(ratchet_sum.strict_reduction_satisfied);

        // Locate PT_LOAD[0] file offset (`p_vaddr = 0x0020_0000`) via LoaderImage<StaticPvh>.
        let img = LoaderImage::<StaticPvh>::from_bytes(real_elf_bytes.clone(), 1).unwrap();
        let bridge_rx = img
            .rx_range(R5_COMPOSED_BOOT_ENTRY, R5_COMPOSED_BRIDGE_LEN)
            .unwrap();
        let bridge_foff = bridge_rx.file_offset() as usize;

        // 2. NEGATIVE CONTROL A (`E_BRIDGE_UNAUTHORIZED_MMIO`):
        //    Mutate SQ1 doorbell base offset `lea rdx, [rdx + 2*rcx + 0x1000]` -> `0x0014` (NVMe CC)!
        {
            let mut mutated = real_elf_bytes.clone();
            let pattern: [u8; 8] = [0x48, 0x8d, 0x94, 0x4a, 0x00, 0x10, 0x00, 0x00];
            let pos = mutated[bridge_foff..bridge_foff + R5_COMPOSED_BRIDGE_LEN as usize]
                .windows(pattern.len())
                .position(|w| w == pattern)
                .expect("locate SQ1 doorbell lea instruction in bridge");
            let imm_off = bridge_foff + pos + 4;
            mutated[imm_off..imm_off + 4].copy_from_slice(&0x0014u32.to_le_bytes());
            let bad_path = tmp.join("bad-unauth-mmio.elf");
            fs::write(&bad_path, &mutated).unwrap();
            let err = run_verify_release_profile(&make_args(bad_path))
                .expect_err("unauthorized SQ1 doorbell MMIO offset MUST fail closed");
            assert_eq!(
                err.code,
                crate::bridge_audit::E_BRIDGE_UNAUTHORIZED_MMIO,
                "expected E_BRIDGE_UNAUTHORIZED_MMIO, got {err}"
            );
        }

        // 3. NEGATIVE CONTROL B (`E_BRIDGE_SUBMIT_TX_VIOLATION`):
        //    Patch SUBMIT status guard `test rax, rax; jne <skip>` (`48 85 c0 0f 85 ...`) -> `nop`s!
        {
            let mut mutated = real_elf_bytes.clone();
            // Unique sequence inside SUBMIT helper: `call 0x201000; test rax, rax; jne` followed by `mov esi, 0x20e000; mov ebx, [rsi+0x70]`.
            let submit_sig: [u8; 11] = [
                0x48, 0x85, 0xc0, 0x0f, 0x85, 0xad, 0x00, 0x00, 0x00, 0xbe, 0x00,
            ];
            let pos = mutated[bridge_foff..bridge_foff + R5_COMPOSED_BRIDGE_LEN as usize]
                .windows(submit_sig.len())
                .position(|w| w == submit_sig)
                .expect("locate SUBMIT test rax,rax; jne instruction in bridge");
            let jnz_off = bridge_foff + pos + 3;
            mutated[jnz_off..jnz_off + 6].fill(0x90);
            let bad_path = tmp.join("bad-submit-jnz-nop.elf");
            fs::write(&bad_path, &mutated).unwrap();
            let err = run_verify_release_profile(&make_args(bad_path))
                .expect_err("SUBMIT jnz->nop bypass MUST fail closed");
            assert_eq!(
                err.code,
                crate::bridge_audit::E_BRIDGE_SUBMIT_TX_VIOLATION,
                "expected E_BRIDGE_SUBMIT_TX_VIOLATION, got {err}"
            );
        }

        // 4. NEGATIVE CONTROL C (`E_BRIDGE_DIRECT_SUBSYSTEM_CALL`):
        //    Retarget a bridge `call 0x201000` directly to non-root child `os_nvme_queue_v2_exec`
        //    (`0x0020_3880`)!
        {
            let mut mutated = real_elf_bytes.clone();
            let runtime_len =
                R5_COMPOSED_BOOT_ENTRY + R5_COMPOSED_BRIDGE_LEN - R5_COMPOSED_RUNTIME_LOOP_ENTRY_VADDR;
            let runtime_rx = img
                .rx_range(R5_COMPOSED_RUNTIME_LOOP_ENTRY_VADDR, runtime_len)
                .unwrap();
            let call_sites = crate::bridge_audit::decode_direct_call_rel32_sites(&img, &runtime_rx)
                .expect("decode 64-bit runtime bridge call sites");
            let root_call = call_sites
                .iter()
                .find(|s| s.target_vaddr == R5_COMPOSED_ROOT_VADDR)
                .expect("find bridge call to os_step_vaddr");
            let disp_foff = bridge_foff + (root_call.call_insn_vaddr - R5_COMPOSED_BOOT_ENTRY) as usize + 1;
            let evil_disp = (R5_COMPOSED_NVME_QUEUE_V2_VADDR as i64 - root_call.next_vaddr as i64) as i32;
            mutated[disp_foff..disp_foff + 4].copy_from_slice(&evil_disp.to_le_bytes());
            let bad_path = tmp.join("bad-direct-subsystem-call.elf");
            fs::write(&bad_path, &mutated).unwrap();
            let err = run_verify_release_profile(&make_args(bad_path))
                .expect_err("direct bridge->non-root subsystem call MUST fail closed");
            assert_eq!(
                err.code,
                crate::bridge_audit::E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
                "expected E_BRIDGE_DIRECT_SUBSYSTEM_CALL, got {err}"
            );
        }

        // 5. NEGATIVE CONTROL D (`E_LOADER_RANGE_BLAKE3_MISMATCH`):
        //    Flip 1 bit inside the linked root ELF range `[0x0020_1000..+13891)`!
        {
            let mut mutated = real_elf_bytes.clone();
            let root_rx = img
                .rx_range(R5_COMPOSED_ROOT_VADDR, R5_COMPOSED_ROOT_LINKED_LEN)
                .unwrap();
            let flip_off = root_rx.file_offset() as usize + 17;
            mutated[flip_off] ^= 0x01;
            let bad_path = tmp.join("bad-root-1bit.elf");
            fs::write(&bad_path, &mutated).unwrap();
            let err = run_verify_release_profile(&make_args(bad_path))
                .expect_err("1-bit tamper inside linked root MUST fail closed");
            assert_eq!(
                err.code, E_LOADER_RANGE_BLAKE3_MISMATCH,
                "expected E_LOADER_RANGE_BLAKE3_MISMATCH, got {err}"
            );
        }

        // 6. NEGATIVE CONTROL E (`E_RATCHET_CEILING_EXCEEDED`):
        //    Frozen absolute ceiling `6,622 B` (< measured `6,623 B`), separate from predecessor `58,007 B`!
        {
            let pred = compiled_r5_hw_predecessor_baseline();
            let pol = RatchetPolicy {
                profile_id: ReleaseProfile::R5HwComposedAuthorizedNvme.as_str().to_string(),
                frozen_ceiling: 6_622,
                require_strict_reduction: true,
                expected_predecessor_baseline_blake3: pred.baseline_blake3,
            };
            let spec = ReleaseProfile::R5HwComposedAuthorizedNvme.compiled_spec();
            let err = run_verify_composed_nvme_profile_with_ratchet_override(
                &make_args(elf_path.clone()),
                &spec,
                ComposedRatchetTestOverride {
                    predecessor: pred,
                    policy: pol,
                },
            )
            .expect_err("frozen absolute ceiling breach MUST fail closed");
            assert_eq!(
                err.code,
                crate::bridge_audit::E_RATCHET_CEILING_EXCEEDED,
                "expected E_RATCHET_CEILING_EXCEEDED, got {err}"
            );
        }

        // 7. NEGATIVE CONTROL F (`E_RATCHET_UNVERIFIED_RX_REGRESSION` AND `E_RATCHET_STRICT_REDUCTION_REQUIRED`):
        //    Predecessor strictly lower (`6,622 B`) -> regression; predecessor equal (`6,623 B`) -> strict reduction required!
        for (pred_unverified, expected_code) in [
            (
                6_622u64,
                crate::bridge_audit::E_RATCHET_UNVERIFIED_RX_REGRESSION,
            ),
            (
                6_623u64,
                crate::bridge_audit::E_RATCHET_STRICT_REDUCTION_REQUIRED,
            ),
        ] {
            let mut pred = compiled_r5_hw_predecessor_baseline();
            pred.unverified_rx_bytes = pred_unverified;
            pred.proven_body_bytes = pred.total_exec_mapped_bytes - pred_unverified;
            pred.baseline_blake3 = PredecessorBaseline::compute_digest(
                &pred.profile_id,
                &pred.predecessor_image_blake3,
                &pred.predecessor_witness_blake3,
                pred.total_exec_mapped_bytes,
                pred.proven_body_bytes,
                pred.unverified_rx_bytes,
                pred.bridge_to_nonroot_subsystem_edges,
            );
            let pol = RatchetPolicy {
                profile_id: pred.profile_id.clone(),
                frozen_ceiling: R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES,
                require_strict_reduction: true,
                expected_predecessor_baseline_blake3: pred.baseline_blake3,
            };
            let spec = ReleaseProfile::R5HwComposedAuthorizedNvme.compiled_spec();
            let err = run_verify_composed_nvme_profile_with_ratchet_override(
                &make_args(elf_path.clone()),
                &spec,
                ComposedRatchetTestOverride {
                    predecessor: pred,
                    policy: pol,
                },
            )
            .expect_err("predecessor regression / non-strict-reduction MUST fail closed");
            assert_eq!(err.code, expected_code, "expected {expected_code}, got {err}");
        }

        // 8. NEGATIVE CONTROL G (Component `.so` strict separation from shipping PVH):
        //    Verify `ClaimRegistry` keeps `x86_64-sysv-component-so` disjoint from `x86_64-sysv-pvh`
        //    and `CandidatePinPolicy::BehavioralContractOnly` fails closed!
        {
            let mut beh_spec = ReleaseProfile::R5HwComposedAuthorizedNvme.compiled_spec();
            beh_spec.entries[0].candidate_pin = CandidatePinPolicy::BehavioralContractOnly;
            let err_beh = run_verify_release_profile_with_spec(
                &make_args(elf_path.clone()),
                &beh_spec,
            )
            .expect_err("BehavioralContractOnly MUST fail closed on composed profile");
            assert_eq!(err_beh.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);
        }

        // 9. NEGATIVE CONTROL H (Blocker #9: missing or tampered detached human approval record):
        {
            let spec = ReleaseProfile::R5HwComposedAuthorizedNvme.compiled_spec();
            let missing_approval = tmp.join("missing.approval.json");
            let err_missing = run_verify_composed_nvme_profile_with_approval_path_for_test(
                &make_args(elf_path.clone()),
                &spec,
                &missing_approval,
            )
            .expect_err("missing detached approval JSON MUST fail closed");
            assert_eq!(
                err_missing.code,
                crate::loader_image::E_PROFILE_DOSSIER_APPROVAL_INVALID
            );

            let orig_approval = fs::read_to_string(
                repo_root.join(STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH),
            )
            .expect("read repo approval record");
            let tampered_approval = tmp.join("tampered.approval.json");
            fs::write(
                &tampered_approval,
                orig_approval.replacen("\"Britton\"", "\"UntrustedAgent\"", 1),
            )
            .unwrap();
            let err_tampered = run_verify_composed_nvme_profile_with_approval_path_for_test(
                &make_args(elf_path.clone()),
                &spec,
                &tampered_approval,
            )
            .expect_err("tampered detached approval JSON MUST fail closed");
            assert_eq!(
                err_tampered.code,
                crate::loader_image::E_PROFILE_DOSSIER_APPROVAL_INVALID
            );
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    /// Blocker #6 + Blocker #9 decisive unit test directly exercising
    /// `AdmittedOsImage::admit_composed_nvme_pvh`:
    /// 1. Positive control (gen=42, single `LoaderImage`, catalog-verified `CertifiedRootGraph`,
    ///    pinned dossier + verified detached approval) -> PASS.
    /// 2. Mismatched `bridge_receipt` generation (`gen=1` vs `image gen=42`) -> `E_LOADER_IMAGE_MISMATCH`.
    /// 3. Mismatched `ratchet_verdict` generation (`gen=1` vs `image gen=42`) -> `E_LOADER_IMAGE_MISMATCH`.
    /// 4. Legacy catalog-unverified `CertifiedRootGraph::validate` -> `E_PROFILE_GRAPH_CATALOG_UNVERIFIED`.
    /// 5. Arbitrary nonzero non-pinned `expected_dossier_blake3` -> `E_PROFILE_DOSSIER_NOT_PINNED`.
    #[test]
    fn s2_admit_composed_nvme_pvh_enforces_single_gen_catalog_verified_graph_and_pinned_dossier() {
        use crate::loader_image::{
            ReplayedClaimBinding, E_LOADER_IMAGE_MISMATCH, E_PROFILE_DOSSIER_NOT_PINNED,
            E_PROFILE_GRAPH_CATALOG_UNVERIFIED, PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3,
        };
        use crate::pcc_store_world::StoreWorldIndependentKernelReport;

        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let tmp = s2_make_temp_dir("s2-b6-admit-neg");
        let elf_path = tmp.join("r5-hw-composed.elf");
        build_real_r5_hw_composed_elf_for_test(&elf_path);
        let real_elf_bytes = fs::read(&elf_path).expect("read --r5-hw-composed ELF");

        let img_42 = LoaderImage::<StaticPvh>::from_bytes(real_elf_bytes.clone(), 42).unwrap();
        let img_1 = LoaderImage::<StaticPvh>::from_bytes(real_elf_bytes, 1).unwrap();
        let boot_audit_42 = img_42
            .audit_static_pvh_boot_bound(&R5_COMPOSED_BOOT_LAYOUT)
            .unwrap();
        let spec = ReleaseProfile::R5HwComposedAuthorizedNvme.compiled_spec();
        let root_entry = &spec.entries[0];

        let root_linked_rx = img_42
            .rx_range(root_entry.entry_vaddr, root_entry.expected_len)
            .unwrap();
        let linked_slice = img_42.rx_slice(&root_linked_rx).unwrap();
        let mut child_rx_ranges = Vec::with_capacity(4);
        let mut child_vaddr_lens = Vec::with_capacity(4);
        for c in &R5_COMPOSED_CHILDREN {
            let rx = img_42.rx_range(c.vaddr, c.len).unwrap();
            child_vaddr_lens.push((c.vaddr, c.len));
            child_rx_ranges.push(rx);
        }

        let bridge_spec = build_consumer_composed_nvme_bridge_spec(
            root_entry.entry_vaddr,
            root_entry.expected_len,
            R5_COMPOSED_ROOT_CALLER_LEN,
            &child_vaddr_lens,
        );
        let bridge_42 = audit_composed_nvme_bridge_for_image(&img_42, &bridge_spec).unwrap();
        let bridge_1 = audit_composed_nvme_bridge_for_image(&img_1, &bridge_spec).unwrap();
        assert_eq!(bridge_42.image_generation(), 42);
        assert_eq!(bridge_1.image_generation(), 1);

        let pred = compiled_r5_hw_predecessor_baseline();
        let ratchet_pol = RatchetPolicy {
            profile_id: ReleaseProfile::R5HwComposedAuthorizedNvme
                .as_str()
                .to_string(),
            frozen_ceiling: spec.max_unverified_rx_bytes,
            require_strict_reduction: true,
            expected_predecessor_baseline_blake3: pred.baseline_blake3,
        };
        let ratchet_42 =
            evaluate_composed_nvme_ratchets(&bridge_42, &pred, &ratchet_pol).unwrap();
        let ratchet_1 = evaluate_composed_nvme_ratchets(&bridge_1, &pred, &ratchet_pol).unwrap();
        assert_eq!(ratchet_42.image_generation(), 42);
        assert_eq!(ratchet_1.image_generation(), 1);

        let root_ssa = repo_root.join(DEFAULT_R5_COMPOSED_ROOT_SSA_PATH);
        let role_bundle = load_and_check_r5_composed_ssa_and_roles(&root_ssa).unwrap();
        let dossier_approval = VerifiedDossierApproval::verify_step2_composed_nvme_approval_path(
            &repo_root.join(STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH),
        )
        .unwrap();

        let img_b3_hex = bytes_to_hex(&img_42.image_blake3());
        let mk_ind = || StoreWorldIndependentKernelReport {
            nanoda_passed: true,
            nanoda_ms: 1,
            nanoda_declarations_checked: 10,
            nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
            leanexport_ms: 1,
            exported_bytes: 1024,
            export_blake3: blake3::hash(b"s2-b6-admit-neg-export").to_hex().to_string(),
            export_format_version: "3.1.0".to_string(),
            axioms: vec!["propext".to_string()],
            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            leanchecker_paranoid_passed: true,
            leanchecker_paranoid_ms: 1,
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            exported_theorem_roots: vec!["sw_store_world_pcc_sound".to_string()],
        };
        let mk_test_att = |impl_id: &str,
                           fn_name: &str,
                           ssa_b3: &str,
                           bytes: &[u8],
                           caller_len: usize,
                           vaddr: u64,
                           stack_bytes: usize,
                           callees: Vec<VerifiedStoreWorldCalleeInfo>,
                           call_sites: Vec<VerifiedCallSiteInfo>|
         -> NodeReceiptAttestation {
            let raw_b3 = blake3::hash(bytes).to_hex().to_string();
            let sw_rec = VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: LEGACY_DUAL_KERNEL_TRUST_MODEL.to_string(),
                program: format!("ssa:{fn_name}"),
                fn_name: fn_name.to_string(),
                ssa_blake3: Some(ssa_b3.to_string()),
                stmt_blake3: blake3::hash(format!("stmt:{impl_id}").as_bytes())
                    .to_hex()
                    .to_string(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: img_b3_hex.clone(),
                extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
                caller_len,
                linked_text_len: bytes.len(),
                frame_bytes: 64,
                static_stack_bound_bytes: stack_bytes,
                linked_text_blake3: hash_pcc_text_bytes(bytes),
                raw_linked_text_blake3: raw_b3.clone(),
                verified_linked_text_hex: bytes_to_hex(bytes),
                vaddr_start: vaddr,
                vaddr_end: vaddr + bytes.len() as u64,
                callees,
                call_sites,
                transitive_isa_required: Vec::new(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 1,
                axioms: vec!["propext".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: BTreeMap::new(),
                authenticated_base_olean_pins: Some(BTreeMap::new()),
                independent_kernel_recheck: Some(mk_ind()),
                builtin_manifest_blake3: None,
                base_cert_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            };
            NodeReceiptAttestation::for_store_world_receipt_unit_test(impl_id, &sw_rec)
        };

        let mut child_atts = Vec::with_capacity(4);
        let mut root_callees = Vec::with_capacity(4);
        let mut impl_to_cidx = BTreeMap::new();
        for (idx, c) in R5_COMPOSED_CHILDREN.iter().enumerate() {
            impl_to_cidx.insert(c.impl_id, idx);
            let bytes = img_42.rx_slice(&child_rx_ranges[idx]).unwrap();
            let att = mk_test_att(
                c.impl_id,
                c.fn_name,
                role_bundle.child_progs[idx].ssa_blake3(),
                bytes,
                bytes.len(),
                c.vaddr,
                c.static_stack_bytes,
                Vec::new(),
                Vec::new(),
            );
            root_callees.push(VerifiedStoreWorldCalleeInfo {
                callee_idx: idx,
                name: c.fn_name.to_string(),
                builtin_kind: None,
                ssa_blake3: role_bundle.child_progs[idx].ssa_blake3().to_string(),
                raw_text_blake3: bytes_to_hex(&child_rx_ranges[idx].range_blake3()),
                text_blake3: hash_pcc_text_bytes(bytes),
                target_offset: c.offset_in_root,
                byte_len: c.len as usize,
                arity: 4,
                static_stack_bytes: c.static_stack_bytes,
                isa_required: Vec::new(),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: c.len,
                }],
            });
            child_atts.push(att);
        }
        let root_sites: Vec<VerifiedCallSiteInfo> = role_bundle
            .parsed_root_sites
            .iter()
            .map(|site| {
                let cidx = impl_to_cidx[site.callee_impl_id.as_str()];
                let c = &R5_COMPOSED_CHILDREN[cidx];
                VerifiedCallSiteInfo {
                    site_id: format!("site_{}", site.site_id),
                    callee_index: cidx,
                    callee_fn: c.fn_name.to_string(),
                    callee_code_blake3: bytes_to_hex(&child_rx_ranges[cidx].range_blake3()),
                    callee_ssa_blake3: role_bundle.child_progs[cidx].ssa_blake3().to_string(),
                    callee_contract_blake3: None,
                }
            })
            .collect();

        const ROOT_IMPL_ID: &str = "impl_os_step_root_nvme_auth";
        let root_att = mk_test_att(
            ROOT_IMPL_ID,
            &root_entry.entry_symbol,
            role_bundle.root_prog.ssa_blake3(),
            linked_slice,
            R5_COMPOSED_ROOT_CALLER_LEN as usize,
            root_entry.entry_vaddr,
            R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES,
            root_callees,
            root_sites,
        );

        let clobbers = derive_sysv_x86_64_clobbers(&BTreeSet::new());
        let sorted_order: [(usize, u64); 4] = [(1, 2048), (2, 4096), (0, 4096), (3, 4096)];
        let mut impl_to_node = BTreeMap::new();
        let mut nodes = Vec::with_capacity(5);
        let mut atts = Vec::with_capacity(5);
        let mut bindings = Vec::with_capacity(5);
        for (node_idx, &(cidx, arena_bytes)) in sorted_order.iter().enumerate() {
            let c = &R5_COMPOSED_CHILDREN[cidx];
            impl_to_node.insert(c.impl_id, node_idx);
            nodes.push(LinkNode {
                impl_id: c.impl_id.to_string(),
                spec_id: None,
                contract_id: child_atts[cidx].contract_id().to_string(),
                abi_id: child_atts[cidx].abi_id().to_string(),
                artifact_blake3: Some(child_atts[cidx].artifact_blake3().to_string()),
                receipt_blake3: Some(child_atts[cidx].receipt_blake3().to_string()),
                target_fabric: TargetFabric::X86_64,
                tier: VerifyTier::T1NativeBytes,
                isa_required: Vec::new(),
                checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                max_stack_bytes: c.static_stack_bytes as u64,
                live_stack_bytes: c.static_stack_bytes as u64,
                clobbers: clobbers.clone(),
                step_grade: None,
                caps: Vec::new(),
                oom_success_region: OomSuccessRegion::Scalar(0),
                repr_id: None,
                repr_descriptor: None,
                rx_pages: Vec::new(),
                rx_bytes: c.len,
                arena_bytes,
                rank: 0,
                callee_assumptions: Vec::new(),
            });
            atts.push(child_atts[cidx].clone());
            let sw_entry = role_bundle
                .catalog
                .resolve_exact(&role_bundle.child_import_ids[cidx])
                .unwrap()
                .clone();
            bindings.push(RootGraphNodeBinding {
                impl_id: c.impl_id.to_string(),
                sw_import_entry: Some(sw_entry),
                rx_range: child_rx_ranges[cidx],
                entry_vaddr: c.vaddr,
                caller_code_len: None,
                parsed_call_sw_sites: Vec::new(),
            });
        }
        let mut root_assumptions = Vec::new();
        let mut edges = Vec::new();
        for site in &role_bundle.parsed_root_sites {
            let cidx = impl_to_cidx[site.callee_impl_id.as_str()];
            let nidx = impl_to_node[site.callee_impl_id.as_str()];
            root_assumptions.push(CallSiteAssumption {
                site_id: site.site_id,
                expected_contract_id: child_atts[cidx].contract_id().to_string(),
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: R5_COMPOSED_CHILDREN[cidx].static_stack_bytes as u64,
                allowed_clobbers: clobbers.clone(),
                step_grade: None,
                caps: Vec::new(),
                oom_success_region: OomSuccessRegion::Scalar(0),
                expected_repr_id: None,
                caller_live_stack: R5_COMPOSED_ROOT_LIVE_STACK_BYTES,
                call_overhead: 8,
            });
            edges.push(LinkEdge {
                caller_idx: 4,
                site_id: site.site_id,
                callee_idx: nidx,
                state_token: None,
                subsumption_blake3: None,
            });
        }
        nodes.push(LinkNode {
            impl_id: ROOT_IMPL_ID.to_string(),
            spec_id: None,
            contract_id: root_att.contract_id().to_string(),
            abi_id: root_att.abi_id().to_string(),
            artifact_blake3: Some(root_att.artifact_blake3().to_string()),
            receipt_blake3: Some(root_att.receipt_blake3().to_string()),
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: Vec::new(),
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES as u64,
            live_stack_bytes: R5_COMPOSED_ROOT_LIVE_STACK_BYTES,
            clobbers,
            step_grade: None,
            caps: Vec::new(),
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: Vec::new(),
            rx_bytes: R5_COMPOSED_ROOT_LINKED_LEN,
            arena_bytes: 16384,
            rank: 1,
            callee_assumptions: root_assumptions,
        });
        atts.push(root_att);
        bindings.push(RootGraphNodeBinding {
            impl_id: ROOT_IMPL_ID.to_string(),
            sw_import_entry: None,
            rx_range: root_linked_rx,
            entry_vaddr: root_entry.entry_vaddr,
            caller_code_len: Some(R5_COMPOSED_ROOT_CALLER_LEN),
            parsed_call_sw_sites: role_bundle.parsed_root_sites.clone(),
        });
        let mut manifest = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 4,
            nodes,
            edges,
            rx_page_budget: 16,
            rx_page_size: Some(DEFAULT_RX_PAGE_SIZE),
            rx_byte_budget: Some(65_536),
            heap_budget: 65_536,
            max_instances: 16,
            root_max_stack_bytes: Some(R5_COMPOSED_ROOT_ABI_MAX_STACK_BYTES),
            state_token_aliases: Vec::new(),
            linkset_blake3: None,
        };
        manifest.linkset_blake3 = Some(compute_linkset_blake3(&manifest));

        let find_site = |id: &str| {
            role_bundle
                .parsed_root_sites
                .iter()
                .find(|s| s.callee_impl_id == id)
                .unwrap()
                .site_id
        };
        let graph_policy = RootGraphReleasePolicy {
            declared_root_impl_ids: vec![ROOT_IMPL_ID.to_string()],
            required_services: vec![
                RequiredServiceEdge {
                    service_name: "nvme_boot_init".to_string(),
                    required_event_id: "EV_BOOT_INIT".to_string(),
                    root_event_site_id: find_site("impl_nvme_boot_init"),
                    service_impl_id: "impl_nvme_boot_init".to_string(),
                    expected_contract_id: child_atts[0].contract_id().to_string(),
                },
                RequiredServiceEdge {
                    service_name: "cap_arena".to_string(),
                    required_event_id: "EV_CAP_CHECK".to_string(),
                    root_event_site_id: find_site("impl_cap_arena"),
                    service_impl_id: "impl_cap_arena".to_string(),
                    expected_contract_id: child_atts[1].contract_id().to_string(),
                },
                RequiredServiceEdge {
                    service_name: "gpu_compositor_auth".to_string(),
                    required_event_id: "EV_GPU_OP".to_string(),
                    root_event_site_id: find_site("impl_gpu_compositor_auth"),
                    service_impl_id: "impl_gpu_compositor_auth".to_string(),
                    expected_contract_id: child_atts[2].contract_id().to_string(),
                },
                RequiredServiceEdge {
                    service_name: "nvme_queue_v2".to_string(),
                    required_event_id: "EV_NVME_OP".to_string(),
                    root_event_site_id: find_site("impl_nvme_queue_v2"),
                    service_impl_id: "impl_nvme_queue_v2".to_string(),
                    expected_contract_id: child_atts[3].contract_id().to_string(),
                },
            ],
            admit_policy: AdmitPolicy {
                allowed_tiers: vec![VerifyTier::T1NativeBytes],
                banned_checkers: vec!["legacy-broken-checker-v0".to_string()],
                revoked_impls: Vec::new(),
                isa_profile: Vec::new(),
            },
            approved_subsumptions: BTreeMap::new(),
            require_independent_kernel: true,
        };

        let graph_catalog_ok = CertifiedRootGraph::validate_with_import_catalog(
            &img_42,
            &manifest,
            &graph_policy,
            &atts,
            &bindings,
            &role_bundle.catalog,
        )
        .expect("catalog-verified CertifiedRootGraph must succeed");
        assert!(graph_catalog_ok.is_import_catalog_verified());

        let graph_legacy = CertifiedRootGraph::validate(
            &img_42,
            &manifest,
            &graph_policy,
            &atts,
            &bindings,
        )
        .expect("legacy CertifiedRootGraph::validate must succeed");
        assert!(!graph_legacy.is_import_catalog_verified());

        let claim = ReplayedKernelClaim::for_unit_test(
            root_linked_rx.range_blake3(),
            [0x21; 32],
            [0x22; 32],
            ReplayedClaimBinding {
                entry_symbol: root_entry.entry_symbol.clone(),
                slot_vaddr: Some(root_entry.entry_vaddr),
                spec_id: root_entry.expected_spec_id,
                contract_id: root_entry.expected_contract_id,
                abi_id: root_entry.expected_abi_id,
                canonical_ssa_blake3: decode_const_hex_32(R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3),
                source_observation_model: root_entry.required_source_observation_model.clone(),
                target_observation_model: root_entry.required_target_observation_model.clone(),
                composition_theorem_name: root_entry.required_composition_theorem.clone(),
                assumptions: root_entry.required_assumptions.clone(),
            },
        )
        .unwrap();
        let root_admitted = img_42.admit_entry(root_entry, &claim).unwrap();

        let contract = ComposedNvmePvhContract {
            profile_name: ReleaseProfile::R5HwComposedAuthorizedNvme.as_str(),
            expected_boot_entry_vaddr: spec.boot_entry_vaddr,
            expected_pml4_vaddr: spec.pml4_vaddr,
            expected_guard_vaddr: spec.guard_vaddr,
            expected_dossier_blake3: decode_const_hex_32(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3),
            dossier_approval: &dossier_approval,
            max_unverified_rx_bytes: spec.max_unverified_rx_bytes,
            root_entry,
            expected_child_count: 4,
        };

        // 1. POSITIVE CONTROL: single generation 42 + catalog-verified graph + pinned dossier + verified approval!
        let admitted = AdmittedOsImage::admit_composed_nvme_pvh(
            &img_42,
            &contract,
            boot_audit_42,
            root_admitted.clone(),
            &graph_catalog_ok,
            &bridge_42,
            &ratchet_42,
        )
        .expect("aligned single-gen catalog-verified pinned admission MUST succeed");
        assert_eq!(admitted.image_generation(), 42);
        assert_eq!(
            admitted
                .dossier_approval_blake3()
                .map(|b| bytes_to_hex(&b))
                .as_deref(),
            Some(PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3)
        );

        // 2. NEGATIVE A1: mismatched `bridge_receipt` generation (gen 1 vs image gen 42)!
        let err_bridge_gen = AdmittedOsImage::admit_composed_nvme_pvh(
            &img_42,
            &contract,
            boot_audit_42,
            root_admitted.clone(),
            &graph_catalog_ok,
            &bridge_1,
            &ratchet_42,
        )
        .expect_err("mismatched bridge_receipt generation MUST fail closed");
        assert_eq!(err_bridge_gen.code, E_LOADER_IMAGE_MISMATCH);

        // 3. NEGATIVE A2: mismatched `ratchet_verdict` generation (gen 1 vs image gen 42)!
        let err_ratchet_gen = AdmittedOsImage::admit_composed_nvme_pvh(
            &img_42,
            &contract,
            boot_audit_42,
            root_admitted.clone(),
            &graph_catalog_ok,
            &bridge_42,
            &ratchet_1,
        )
        .expect_err("mismatched ratchet_verdict generation MUST fail closed");
        assert_eq!(err_ratchet_gen.code, E_LOADER_IMAGE_MISMATCH);

        // 4. NEGATIVE B: catalog-unverified `CertifiedRootGraph::validate` rejected!
        let err_graph_cat = AdmittedOsImage::admit_composed_nvme_pvh(
            &img_42,
            &contract,
            boot_audit_42,
            root_admitted.clone(),
            &graph_legacy,
            &bridge_42,
            &ratchet_42,
        )
        .expect_err("catalog-unverified CertifiedRootGraph MUST fail closed");
        assert_eq!(err_graph_cat.code, E_PROFILE_GRAPH_CATALOG_UNVERIFIED);

        // 4b. NEGATIVE B2 (Astra Item #6): graph validated WITH `ExactImportCatalog` where even ONE
        //     edge uses `ParsedCallSelector::RawArtifactBlake3` instead of `PortableSwImport` MUST
        //     mark `is_import_catalog_verified() == false` and be rejected by `admit_composed_nvme_pvh`!
        let mut raw_edge_bindings = bindings.clone();
        let root_binding_mut = raw_edge_bindings
            .iter_mut()
            .find(|b| b.impl_id == ROOT_IMPL_ID)
            .expect("root binding present");
        let first_callee_id = root_binding_mut.parsed_call_sw_sites[0]
            .callee_impl_id
            .clone();
        let first_callee_elf_hex = bytes_to_hex(
            &bindings
                .iter()
                .find(|b| b.impl_id == first_callee_id)
                .expect("callee binding present")
                .rx_range
                .range_blake3(),
        );
        root_binding_mut.parsed_call_sw_sites[0].selector =
            crate::linkset::ParsedCallSelector::RawArtifactBlake3(first_callee_elf_hex);
        let graph_raw_edge = CertifiedRootGraph::validate_with_import_catalog(
            &img_42,
            &manifest,
            &graph_policy,
            &atts,
            &raw_edge_bindings,
            &role_bundle.catalog,
        )
        .expect("graph with matching RawArtifactBlake3 edge validates structurally");
        assert!(
            !graph_raw_edge.is_import_catalog_verified(),
            "ANY RawArtifactBlake3 selector edge MUST force is_import_catalog_verified() == false"
        );
        let err_graph_raw_edge = AdmittedOsImage::admit_composed_nvme_pvh(
            &img_42,
            &contract,
            boot_audit_42,
            root_admitted.clone(),
            &graph_raw_edge,
            &bridge_42,
            &ratchet_42,
        )
        .expect_err("RawArtifactBlake3-edge graph MUST be rejected by admit_composed_nvme_pvh");
        assert_eq!(err_graph_raw_edge.code, E_PROFILE_GRAPH_CATALOG_UNVERIFIED);

        // 5. NEGATIVE C: arbitrary nonzero non-pinned `expected_dossier_blake3` rejected!
        let mut bad_dossier_contract = contract.clone();
        bad_dossier_contract.expected_dossier_blake3 = [0x42u8; 32];
        let err_dossier = AdmittedOsImage::admit_composed_nvme_pvh(
            &img_42,
            &bad_dossier_contract,
            boot_audit_42,
            root_admitted,
            &graph_catalog_ok,
            &bridge_42,
            &ratchet_42,
        )
        .expect_err("non-pinned nonzero dossier_blake3 MUST fail closed");
        assert_eq!(err_dossier.code, E_PROFILE_DOSSIER_NOT_PINNED);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn s2_live_r5_composed_authorized_nvme_triple_kernel_admission_and_revalidation() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let tmp = s2_make_temp_dir("s2-w3-live-composed-admission");
        let elf_path = tmp.join("r5-hw-composed-live.elf");
        build_real_r5_hw_composed_elf_for_test(&elf_path);

        let olean_dir = std::env::var("NOBLE_S2_WARM_OLEAN_DIR")
            .ok()
            .map(PathBuf::from)
            .filter(|p| p.is_dir());

        let args = VerifyReleaseProfileArgs {
            profile: ReleaseProfile::R5HwComposedAuthorizedNvme,
            elf_path: elf_path.clone(),
            require_live_replay: true,
            ssa_path: Some(repo_root.join(DEFAULT_R5_COMPOSED_ROOT_SSA_PATH)),
            candidate_nvme_ssa_path: None,
            proof_dir: repo_root.join("verification/gpu-lower/proofs"),
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            olean_dir,
            timeout_ms: 480_000,
            generation: 42,
            trust: LeanTrustOptions::default(),
        };

        let report = run_verify_release_profile(&args)
            .expect("live triple-kernel Step 2 composed authorized NVMe release admission MUST succeed");

        assert!(report.passed);
        assert!(report.admitted);
        assert!(report.live_replayed);
        assert_eq!(report.status, "admitted");
        assert_eq!(report.authority_mode, "live-replayed-admitted-os-image");
        assert!(report.admitted_os_image_digest.is_some());
        assert_eq!(report.total_exec_rx_bytes, 20_480);
        assert_eq!(report.covered_rx_bytes, 13_857);
        assert_eq!(report.unverified_rx_bytes, 6_623);
        assert_eq!(
            report.max_unverified_rx_bytes,
            R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES
        );
        assert_eq!(
            report.dossier_blake3.as_deref(),
            Some(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3)
        );
        assert_eq!(
            report.dossier_approval_blake3.as_deref(),
            Some(crate::loader_image::PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3)
        );
        let live_v2_rec = report
            .release_receipt
            .as_ref()
            .expect("live report MUST embed v2 triple-kernel release_receipt");
        assert_eq!(
            live_v2_rec["schema"].as_str(),
            Some(crate::release::receipt::RELEASE_RECEIPT_SCHEMA)
        );
        assert_eq!(
            live_v2_rec["trust_model"].as_str(),
            Some(RELEASE_TRUST_MODEL)
        );
        assert_eq!(
            live_v2_rec["subject_kind"].as_str(),
            Some("composed_nvme_auth_e2e")
        );
        assert_eq!(report.entries.len(), 1);
        assert!(report.entries[0].live_replayed);
        assert!(report.entries[0].release_receipt_blake3.is_some());
        assert_eq!(
            report.entries[0].composition_theorem,
            COMPOSED_NVME_AUTH_E2E_THEOREM
        );

        let graph = report
            .certified_root_graph
            .as_ref()
            .expect("live report MUST carry certified_root_graph");
        assert!(graph.admitted);
        assert_eq!(graph.node_count, 5);
        assert_eq!(graph.edge_count, 14);
        assert_eq!(graph.verified_three_way_sites, 14);
        assert_eq!(graph.required_services_verified, 4);
        assert_eq!(graph.proven_body_union_bytes, 13_857);
        assert_eq!(graph.root_padding_bytes, 34);
        assert_eq!(graph.root_peak_stack_bytes, 1_112);

        let bridge = report
            .composed_bridge_audit
            .as_ref()
            .expect("live report MUST carry composed_bridge_audit");
        assert_eq!(bridge.bridge_to_nonroot_subsystem_edges, 0);
        assert_eq!(bridge.verified_submit_tx_count, 1);
        assert_eq!(bridge.verified_poll_tx_count, 1);

        let ratchet = report
            .ratchet_verdict
            .as_ref()
            .expect("live report MUST carry ratchet_verdict");
        assert_eq!(ratchet.predecessor_unverified_rx_bytes, 58_007);
        assert_eq!(ratchet.candidate_unverified_rx_bytes, 6_623);
        assert_eq!(ratchet.delta_vs_predecessor, -51_384);
        assert!(ratchet.strict_reduction_satisfied);

        let children = report
            .child_entries
            .as_ref()
            .expect("live report MUST carry 4 live child entries");
        assert_eq!(children.len(), 4);
        for c in children {
            assert!(c.live_replayed);
            assert!(c.release_receipt_blake3.is_some());
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    fn build_real_r5_hw_composed_elf_with_candidate_for_test(cand_ssa: &Path, out_elf: &Path) {
        let lower_bin = locate_or_build_untrusted_lower_bin_for_test();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let out = std::process::Command::new(&lower_bin)
            .current_dir(&repo_root)
            .args([
                "build-pure-noble-os",
                "--r5-hw-composed",
                "--nvme-queue-ssa",
            ])
            .arg(cand_ssa)
            .arg("--out")
            .arg(out_elf)
            .output()
            .expect("spawn noble-lower build-pure-noble-os --r5-hw-composed --nvme-queue-ssa");
        assert!(
            out.status.success(),
            "noble-lower build-pure-noble-os --r5-hw-composed --nvme-queue-ssa failed: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            out_elf.is_file(),
            "expected built parametric --r5-hw-composed ELF at {}",
            out_elf.display()
        );
    }

    /// Structurally distinct alternate NVMe 1.4 queue driver fixture (different function name,
    /// reversed POLL-before-SUBMIT dispatch, flat-flag reordered guards, `(nlb - 1) < 8`,
    /// `opcode < 3`, overflow-checked `slba + nlb <= max_lba`, `mul 64` / `mul 16` + masks,
    /// `if` branch `1 - cq_phase` wrap, `c_stat >> 1`, reordered stores, and dead temp ops).
    const S3_CAND_ALT_FIXTURE_NSSA: &str = r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_queue_alt_exec(buf.u8 %nvme, buf.u8 %io, %op: i64, %permit: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c2 = const 2
  %c3 = const 3
  %c8 = const 8
  %c15 = const 15
  %c16 = const 16
  %c24 = const 24
  %c32 = const 32
  %c40 = const 40
  %c48 = const 48
  %c56 = const 56
  %c64 = const 64
  %c96 = const 96
  %c104 = const 104
  %c112 = const 112
  %c4095 = const 4095
  %m_cid = const 0xFFFF
  %m_sq = const 0x3C0
  %m_cq = const 0xF0
  %e_bad_cmd = const -95
  %e_io_status = const -96
  %e_sq_full = const -97

  // Dead temporary computations (ignored semantically; differentiates canonical SSA + byte length)
  %dead0 = i64.xor %permit, %c1
  %dead1 = i64.add %dead0, %c16

  %p_sq_cdw0 = i64.add %nvme, 64
  %p_sq_nsid = i64.add %nvme, 68
  %p_sq_res0 = i64.add %nvme, 72
  %p_sq_mptr = i64.add %nvme, 80
  %p_sq_prp1 = i64.add %nvme, 88
  %p_sq_prp2 = i64.add %nvme, 96
  %p_sq_slba = i64.add %nvme, 104
  %p_sq_cdw12 = i64.add %nvme, 112
  %p_sq_cdw13 = i64.add %nvme, 116
  %p_sq_cdw14 = i64.add %nvme, 120
  %p_cq_cid = i64.add %nvme, 1100
  %p_cq_stat = i64.add %nvme, 1102

  let mut %rc = copy %e_bad_cmd
  let mut %ok = copy %c1
  let mut %new_phase = copy %c0

  %qsize = buf.load.u64 %nvme, %c0
  %q_bad = i64.ne %qsize, %c16

  if %q_bad {
    %rc = copy %e_bad_cmd
  } else {
    // Reversed dispatch: POLL (op == 2) before SUBMIT (op == 1)
    %is_poll = i64.eq %op, %c2
    if %is_poll {
      %cq_head = buf.load.u64 %nvme, %c16
      %cq_phase = buf.load.u64 %nvme, %c24
      %cslot = i64.and %cq_head, %c15
      %cq_mul = i64.mul %cslot, %c16
      %cq_off = i64.and %cq_mul, %m_cq

      %c_cid = buf.load.u16 %p_cq_cid, %cq_off
      %c_stat = buf.load.u16 %p_cq_stat, %cq_off
      %phase_bit = i64.and %c_stat, %c1
      %phase_bad = i64.ne %phase_bit, %cq_phase

      if %phase_bad {
        %rc = copy %c1
      } else {
        %head_inc = i64.add %cslot, %c1
        %new_head = i64.and %head_inc, %c15
        %wrapped = i64.eq %new_head, %c0
        %new_phase = copy %cq_phase
        if %wrapped {
          %new_phase = i64.sub %c1, %cq_phase
        } else {
        }
        %cmp0 = buf.load.u64 %nvme, %c48
        %cmp1 = i64.add %cmp0, %c1

        // Reordered stores: IO response first, then NVMe header
        buf.store.u64 %io, %c112, %new_phase
        buf.store.u64 %io, %c104, %new_head
        buf.store.u64 %io, %c96, %c_cid
        buf.store.u64 %nvme, %c48, %cmp1
        buf.store.u64 %nvme, %c24, %new_phase
        buf.store.u64 %nvme, %c16, %new_head

        %sf_shift = i64.shr %c_stat, %c1
        if %sf_shift {
          %rc = copy %e_io_status
        } else {
          %rc = copy %c0
        }
      }
    } else {
      %is_sub = i64.eq %op, %c1
      if %is_sub {
        %opcode = buf.load.u64 %io, %c32
        %nsid = buf.load.u64 %io, %c40
        %slba = buf.load.u64 %io, %c48
        %nlb = buf.load.u64 %io, %c56
        %prp1 = buf.load.u64 %io, %c64
        %max_lba = buf.load.u64 %nvme, %c32

        // Flat-flag reordered guards
        %ok = copy %c1
        %ns_bad = i64.ne %nsid, %c1
        if %ns_bad {
          %ok = copy %c0
        } else {
        }
        %nlb_m1 = i64.sub %nlb, %c1
        %nlb_bad = i64.ule %c8, %nlb_m1
        if %nlb_bad {
          %ok = copy %c0
        } else {
        }
        %prp_rem = i64.and %prp1, %c4095
        if %prp_rem {
          %ok = copy %c0
        } else {
        }
        %op_bad = i64.ule %c3, %opcode
        if %op_bad {
          %ok = copy %c0
        } else {
        }
        %end_lba = i64.add %slba, %nlb
        %lba_ovf = i64.ult %end_lba, %slba
        if %lba_ovf {
          %ok = copy %c0
        } else {
        }
        %lba_oob = i64.ult %max_lba, %end_lba
        if %lba_oob {
          %ok = copy %c0
        } else {
        }

        if %ok {
          %sub0 = buf.load.u64 %nvme, %c40
          %cmp_s = buf.load.u64 %nvme, %c48
          %inflight = i64.sub %sub0, %cmp_s
          %has_space = i64.ule %inflight, %c15
          if %has_space {
            %sq_tail = buf.load.u64 %nvme, %c8
            %slot = i64.and %sq_tail, %c15
            %sq_mul = i64.mul %slot, %c64
            %sq_off = i64.and %sq_mul, %m_sq

            %cid = i64.and %sub0, %m_cid
            %cid_hi = i64.shl %cid, %c16
            %cdw0 = i64.add %cid_hi, %opcode
            %tail_inc = i64.add %slot, %c1
            %new_tail = i64.and %tail_inc, %c15
            %sub1 = i64.add %sub0, %c1

            // Reordered stores: IO & header first, then SQE in reverse order
            buf.store.u64 %io, %c112, %new_tail
            buf.store.u64 %io, %c104, %cid
            buf.store.u64 %nvme, %c40, %sub1
            buf.store.u64 %nvme, %c8, %new_tail

            buf.store.u64 %p_sq_cdw14, %sq_off, %c0
            buf.store.u32 %p_sq_cdw13, %sq_off, %c0
            buf.store.u32 %p_sq_cdw12, %sq_off, %nlb_m1
            buf.store.u64 %p_sq_slba, %sq_off, %slba
            buf.store.u64 %p_sq_prp2, %sq_off, %c0
            buf.store.u64 %p_sq_prp1, %sq_off, %prp1
            buf.store.u64 %p_sq_mptr, %sq_off, %c0
            buf.store.u64 %p_sq_res0, %sq_off, %c0
            buf.store.u32 %p_sq_nsid, %sq_off, %c1
            buf.store.u32 %p_sq_cdw0, %sq_off, %cdw0
            %rc = copy %c0
          } else {
            %rc = copy %e_sq_full
          }
        } else {
          %rc = copy %e_bad_cmd
        }
      } else {
        %rc = copy %e_bad_cmd
      }
    }
  }

  ret %rc
}
"#;

    /// Fast hosted-CI unit test for Step 3 Wave 2:
    /// 1. Zero-hint trailing-`0xCC` Child 3 extraction positive (including interior `0xCC`,
    ///    min 1 B, max 4,096 B) and negative controls (tampered inter-function gaps, wrong Child 3
    ///    offset, missing `0xC3`, empty all-`0xCC` slot, length > 4,096 B).
    /// 2. Legacy `BehavioralContractOnly` refusal preserved unconditionally across
    ///    `r5-hw-nvme-connected`, `r5-hw-composed-authorized-nvme`, and `r5-hw-full`.
    /// 3. Compiled `R5HwAuthorizedNvmeSubmit` profile shares the exact frozen Step 2
    ///    `(spec_id, contract_id, abi_id, dossier_blake3)` and authenticates its dedicated
    ///    `58,007 B` predecessor baseline.
    /// 4. Private `admit_composed_nvme_parametric_pvh` refuses non-parametric profiles and
    ///    non-parametric `ReleaseEvidence` subjects.
    #[test]
    fn s3_zero_hint_extraction_and_legacy_behavioral_only_refusal_and_parametric_admit_guards() {
        use crate::loader_image::{
            ComposedNvmeParametricAdmissionInput, ReplayedClaimBinding,
            E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
        };
        use crate::release::check::{
            COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM, COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET,
        };
        use crate::release::custody::ApprovedSourceClosure;
        use crate::release::ReleaseEvidence;

        // 1. Zero-hint trailing-0xCC extraction positive & negative controls.
        let mk_window = |cand: &[u8]| -> Vec<u8> {
            let mut w = vec![0x90u8; R5_COMPOSED_KERNEL_RX_WINDOW_BYTES as usize];
            for (s, e) in [(2966, 2976), (3545, 3552), (6279, 6288), (10360, 10368)] {
                w[s..e].fill(0xCC);
            }
            w[COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET..].fill(0xCC);
            w[COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET
                ..COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + cand.len()]
                .copy_from_slice(cand);
            w
        };

        // Positive: interior 0xCC byte before trailing 0xC3 is preserved!
        let cand_with_interior_cc = [0x55u8, 0xCC, 0x90, 0xC3];
        assert_eq!(
            extract_parametric_child3_len_zero_hint(&mk_window(&cand_with_interior_cc))
                .expect("interior 0xCC before trailing 0xC3 must extract exact length"),
            4
        );
        assert_eq!(
            extract_parametric_child3_len_zero_hint(&mk_window(&[0xC3]))
                .expect("1-byte ret candidate must succeed"),
            1
        );
        let mut max_cand = vec![0x90u8; 4096];
        max_cand[4095] = 0xC3;
        assert_eq!(
            extract_parametric_child3_len_zero_hint(&mk_window(&max_cand))
                .expect("4096-byte max candidate must succeed"),
            4096
        );

        // Negative: any non-0xCC byte in ANY of the 4 inter-function gaps MUST fail closed!
        for gap_off in [2966usize, 3548, 6280, 10367] {
            let mut bad = mk_window(&[0x90, 0xC3]);
            bad[gap_off] = 0x90;
            let err = extract_parametric_child3_len_zero_hint(&bad)
                .expect_err("non-0xCC byte in inter-function gap MUST fail closed");
            assert_eq!(err.code, E_PROFILE_PARAMETRIC_LAYOUT_INVALID);
        }

        // Negative: leading 0xCC at Child 3 offset (shifted right by 16 B) MUST fail closed!
        let mut shifted = mk_window(&[0x90, 0xC3]);
        shifted[COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET..COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + 16]
            .fill(0xCC);
        shifted[COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + 16] = 0x90;
        shifted[COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + 17] = 0xC3;
        let err_shifted = extract_parametric_child3_len_zero_hint(&shifted)
            .expect_err("shifted Child 3 offset MUST fail closed");
        assert_eq!(err_shifted.code, E_PROFILE_PARAMETRIC_LAYOUT_INVALID);

        // Negative: missing trailing 0xC3 -> fail closed!
        let err_no_ret = extract_parametric_child3_len_zero_hint(&mk_window(&[0x90, 0x90]))
            .expect_err("candidate not ending with 0xC3 MUST fail closed");
        assert_eq!(err_no_ret.code, E_PROFILE_PARAMETRIC_LAYOUT_INVALID);

        // Negative: all-0xCC empty slot -> fail closed!
        let err_empty = extract_parametric_child3_len_zero_hint(&mk_window(&[]))
            .expect_err("empty Child 3 slot MUST fail closed");
        assert_eq!(err_empty.code, E_PROFILE_PARAMETRIC_LAYOUT_INVALID);

        // Negative: candidate > 4,096 B -> fail closed!
        let mut too_big = mk_window(&max_cand);
        too_big[COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + 4096] = 0xC3;
        let err_big = extract_parametric_child3_len_zero_hint(&too_big)
            .expect_err("candidate > 4096 B MUST fail closed");
        assert_eq!(err_big.code, E_PROFILE_PARAMETRIC_LAYOUT_INVALID);

        // 2. Compiled parametric profile identity matches untouched Step 2 frozen dossier
        //    bit-for-bit, while using `CandidatePinPolicy::BehavioralContractOnly` & parametric theorem!
        let step2_spec = ReleaseProfile::R5HwComposedAuthorizedNvme.compiled_spec();
        let param_spec = ReleaseProfile::R5HwAuthorizedNvmeSubmit.compiled_spec();
        assert_eq!(param_spec.entries.len(), 1);
        assert_eq!(
            param_spec.entries[0].expected_spec_id,
            step2_spec.entries[0].expected_spec_id
        );
        assert_eq!(
            param_spec.entries[0].expected_contract_id,
            step2_spec.entries[0].expected_contract_id
        );
        assert_eq!(
            param_spec.entries[0].expected_abi_id,
            step2_spec.entries[0].expected_abi_id
        );
        assert_eq!(
            param_spec.entries[0].candidate_pin,
            CandidatePinPolicy::BehavioralContractOnly
        );
        assert_eq!(
            param_spec.entries[0].required_composition_theorem,
            COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM
        );
        let pred = compiled_r5_hw_parametric_predecessor_baseline();
        assert_eq!(
            bytes_to_hex(&pred.baseline_blake3),
            R5_HW_PARAMETRIC_PREDECESSOR_BASELINE_BLAKE3
        );
        assert_eq!(pred.unverified_rx_bytes, 58_007);

        // 3. Legacy profiles (`r5-hw-nvme-connected`, `r5-hw-composed-authorized-nvme`,
        //    `r5-hw-full`) MUST STILL unconditionally refuse `BehavioralContractOnly`!
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let tmp = s2_make_temp_dir("s3-legacy-behavioral-refusal");
        let elf_path = tmp.join("r5-hw-composed.elf");
        build_real_r5_hw_composed_elf_for_test(&elf_path);
        let elf_bytes = fs::read(&elf_path).expect("read --r5-hw-composed ELF");
        let img = LoaderImage::<StaticPvh>::from_bytes(elf_bytes, 7).expect("parse ELF");

        for legacy_prof in [
            ReleaseProfile::R5HwNvmeConnected,
            ReleaseProfile::R5HwComposedAuthorizedNvme,
            ReleaseProfile::R5HwFull,
        ] {
            let legacy_spec = legacy_prof.compiled_spec();
            let mut behavioral_entry = legacy_spec.entries[0].clone();
            behavioral_entry.candidate_pin = CandidatePinPolicy::BehavioralContractOnly;
            let dummy_claim = ReplayedKernelClaim::for_unit_test(
                [0x11; 32],
                [0x22; 32],
                [0x33; 32],
                ReplayedClaimBinding {
                    entry_symbol: behavioral_entry.entry_symbol.clone(),
                    slot_vaddr: Some(behavioral_entry.entry_vaddr),
                    spec_id: behavioral_entry.expected_spec_id,
                    contract_id: behavioral_entry.expected_contract_id,
                    abi_id: behavioral_entry.expected_abi_id,
                    canonical_ssa_blake3: [0x44; 32],
                    source_observation_model: behavioral_entry
                        .required_source_observation_model
                        .clone(),
                    target_observation_model: behavioral_entry
                        .required_target_observation_model
                        .clone(),
                    composition_theorem_name: behavioral_entry.required_composition_theorem.clone(),
                    assumptions: behavioral_entry.required_assumptions.clone(),
                },
            )
            .expect("build test claim");
            let err = img
                .admit_entry(&behavioral_entry, &dummy_claim)
                .expect_err(&format!(
                    "legacy profile `{}` MUST refuse BehavioralContractOnly on admit_entry",
                    legacy_prof.as_str()
                ));
            assert_eq!(err.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);
        }

        // 4. `admit_composed_nvme_parametric_pvh` MUST refuse non-parametric profile names AND
        //    non-parametric `ReleaseEvidence` subjects!
        let boot_audit = img
            .audit_static_pvh_boot_bound(&R5_COMPOSED_BOOT_LAYOUT)
            .expect("boot audit");
        let dossier_approval = VerifiedDossierApproval::verify_step2_composed_nvme_approval_path(
            &repo_root.join(STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH),
        )
        .expect("verify detached approval");
        let root_linked_rx = img
            .rx_range(R5_COMPOSED_ROOT_VADDR, R5_COMPOSED_ROOT_LINKED_LEN)
            .expect("root rx");
        let child_vaddr_lens: Vec<(u64, u64)> =
            R5_COMPOSED_CHILDREN.iter().map(|c| (c.vaddr, c.len)).collect();
        let bridge_spec = build_consumer_composed_nvme_bridge_spec(
            R5_COMPOSED_ROOT_VADDR,
            R5_COMPOSED_ROOT_LINKED_LEN,
            R5_COMPOSED_ROOT_CALLER_LEN,
            &child_vaddr_lens,
        );
        let bridge_receipt =
            audit_composed_nvme_bridge_for_image(&img, &bridge_spec).expect("bridge audit");
        let ratchet_pol = RatchetPolicy {
            profile_id: ReleaseProfile::R5HwAuthorizedNvmeSubmit
                .as_str()
                .to_string(),
            frozen_ceiling: param_spec.max_unverified_rx_bytes,
            require_strict_reduction: true,
            expected_predecessor_baseline_blake3: pred.baseline_blake3,
        };
        let ratchet_verdict =
            evaluate_composed_nvme_ratchets(&bridge_receipt, &pred, &ratchet_pol)
                .expect("ratchet verdict");

        let sw_closure = decode_hex_32(
            ApprovedSourceClosure::ComposedNvmeAuthE2E.pinned_source_closure_blake3(),
            "step2_closure",
        )
        .expect("step2 closure hex");
        let non_param_ev = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            Subject::ComposedNvmeAuthE2E {
                fn_name: "os_step_root_nvme_auth_exec".to_string(),
                ssa_blake3: decode_const_hex_32(R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3),
                elf_text_blake3: root_linked_rx.range_blake3(),
                stmt_blake3: [0x55; 32],
                connected_theorem: COMPOSED_NVME_AUTH_E2E_THEOREM.to_string(),
                callee_count: 4,
            },
            vec![COMPOSED_NVME_AUTH_E2E_THEOREM.to_string()],
            sw_closure,
            Some(1_112),
        );
        let root_claim_step2 = ReplayedKernelClaim::for_unit_test(
            root_linked_rx.range_blake3(),
            [0x21; 32],
            [0x22; 32],
            ReplayedClaimBinding {
                entry_symbol: step2_spec.entries[0].entry_symbol.clone(),
                slot_vaddr: Some(step2_spec.entries[0].entry_vaddr),
                spec_id: step2_spec.entries[0].expected_spec_id,
                contract_id: step2_spec.entries[0].expected_contract_id,
                abi_id: step2_spec.entries[0].expected_abi_id,
                canonical_ssa_blake3: decode_const_hex_32(R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3),
                source_observation_model: step2_spec.entries[0]
                    .required_source_observation_model
                    .clone(),
                target_observation_model: step2_spec.entries[0]
                    .required_target_observation_model
                    .clone(),
                composition_theorem_name: step2_spec.entries[0]
                    .required_composition_theorem
                    .clone(),
                assumptions: step2_spec.entries[0].required_assumptions.clone(),
            },
        )
        .expect("step2 claim");
        let root_admitted_step2 = img
            .admit_entry(&step2_spec.entries[0], &root_claim_step2)
            .expect("step2 admit_entry");

        // Build minimal dummy graph via existing Step 2 route solely to verify the earlier guards
        // (profile_name and Subject::ComposedNvmeAuthParametric) fire immediately!
        let non_param_contract = ComposedNvmePvhContract {
            profile_name: ReleaseProfile::R5HwComposedAuthorizedNvme.as_str(),
            expected_boot_entry_vaddr: param_spec.boot_entry_vaddr,
            expected_pml4_vaddr: param_spec.pml4_vaddr,
            expected_guard_vaddr: param_spec.guard_vaddr,
            expected_dossier_blake3: decode_const_hex_32(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3),
            dossier_approval: &dossier_approval,
            max_unverified_rx_bytes: param_spec.max_unverified_rx_bytes,
            root_entry: &param_spec.entries[0],
            expected_child_count: 4,
        };
        // Also verify `admit_entry_parametric` refuses non-parametric `ReleaseEvidence`!
        let err_entry_subj = img
            .admit_entry_parametric(
                &param_spec.entries[0],
                &root_claim_step2,
                &non_param_ev,
                R5_COMPOSED_ROOT_LINKED_LEN,
            )
            .expect_err("admit_entry_parametric MUST refuse Subject::ComposedNvmeAuthE2E");
        assert_eq!(
            err_entry_subj.code,
            crate::loader_image::E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE
        );

        let test_graph = s3_build_test_certified_graph_for_composed_img(&repo_root, &img);
        let err_wrong_prof = AdmittedOsImage::admit_composed_nvme_parametric_pvh(
            ComposedNvmeParametricAdmissionInput {
                image: &img,
                contract: &non_param_contract,
                boot_audit,
                root_admitted: root_admitted_step2.clone(),
                root_evidence: &non_param_ev,
                certified_graph: &test_graph,
                bridge_receipt: &bridge_receipt,
                ratchet_verdict: &ratchet_verdict,
            },
        )
        .expect_err("admit_composed_nvme_parametric_pvh MUST refuse legacy profile name");
        assert_eq!(err_wrong_prof.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);

        let param_contract = ComposedNvmePvhContract {
            profile_name: ReleaseProfile::R5HwAuthorizedNvmeSubmit.as_str(),
            expected_boot_entry_vaddr: param_spec.boot_entry_vaddr,
            expected_pml4_vaddr: param_spec.pml4_vaddr,
            expected_guard_vaddr: param_spec.guard_vaddr,
            expected_dossier_blake3: decode_const_hex_32(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3),
            dossier_approval: &dossier_approval,
            max_unverified_rx_bytes: param_spec.max_unverified_rx_bytes,
            root_entry: &param_spec.entries[0],
            expected_child_count: 4,
        };
        let err_wrong_subj = AdmittedOsImage::admit_composed_nvme_parametric_pvh(
            ComposedNvmeParametricAdmissionInput {
                image: &img,
                contract: &param_contract,
                boot_audit,
                root_admitted: root_admitted_step2,
                root_evidence: &non_param_ev,
                certified_graph: &test_graph,
                bridge_receipt: &bridge_receipt,
                ratchet_verdict: &ratchet_verdict,
            },
        )
        .expect_err("admit_composed_nvme_parametric_pvh MUST refuse non-parametric Subject");
        assert_eq!(
            err_wrong_subj.code,
            crate::loader_image::E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    fn s3_build_test_certified_graph_for_composed_img(
        repo_root: &Path,
        img: &LoaderImage<StaticPvh>,
    ) -> CertifiedRootGraph {
        use crate::pcc_store_world::StoreWorldIndependentKernelReport;

        let root_ssa = repo_root.join(DEFAULT_R5_COMPOSED_ROOT_SSA_PATH);
        let role_bundle = load_and_check_r5_composed_ssa_and_roles(&root_ssa).unwrap();
        let root_linked_rx = img
            .rx_range(R5_COMPOSED_ROOT_VADDR, R5_COMPOSED_ROOT_LINKED_LEN)
            .unwrap();
        let linked_slice = img.rx_slice(&root_linked_rx).unwrap();
        let child_rx_ranges: Vec<_> = R5_COMPOSED_CHILDREN
            .iter()
            .map(|c| img.rx_range(c.vaddr, c.len).unwrap())
            .collect();
        let img_b3_hex = bytes_to_hex(&img.image_blake3());
        let mk_ind = || StoreWorldIndependentKernelReport {
            nanoda_passed: true,
            nanoda_ms: 1,
            nanoda_declarations_checked: 10,
            nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
            leanexport_ms: 1,
            exported_bytes: 1024,
            export_blake3: blake3::hash(b"s3-test-graph-export").to_hex().to_string(),
            export_format_version: "3.1.0".to_string(),
            axioms: vec!["propext".to_string()],
            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            leanchecker_paranoid_passed: true,
            leanchecker_paranoid_ms: 1,
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            exported_theorem_roots: vec!["sw_store_world_pcc_sound".to_string()],
        };
        let mk_att = |impl_id: &str,
                      fn_name: &str,
                      ssa_b3: &str,
                      bytes: &[u8],
                      caller_len: usize,
                      vaddr: u64,
                      stack_bytes: usize,
                      callees: Vec<VerifiedStoreWorldCalleeInfo>,
                      call_sites: Vec<VerifiedCallSiteInfo>|
         -> NodeReceiptAttestation {
            let raw_b3 = blake3::hash(bytes).to_hex().to_string();
            let sw_rec = VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: LEGACY_DUAL_KERNEL_TRUST_MODEL.to_string(),
                program: format!("ssa:{fn_name}"),
                fn_name: fn_name.to_string(),
                ssa_blake3: Some(ssa_b3.to_string()),
                stmt_blake3: blake3::hash(format!("stmt:{impl_id}").as_bytes())
                    .to_hex()
                    .to_string(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: img_b3_hex.clone(),
                extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
                caller_len,
                linked_text_len: bytes.len(),
                frame_bytes: 64,
                static_stack_bound_bytes: stack_bytes,
                linked_text_blake3: hash_pcc_text_bytes(bytes),
                raw_linked_text_blake3: raw_b3.clone(),
                verified_linked_text_hex: bytes_to_hex(bytes),
                vaddr_start: vaddr,
                vaddr_end: vaddr + bytes.len() as u64,
                callees,
                call_sites,
                transitive_isa_required: Vec::new(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 1,
                axioms: vec!["propext".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: BTreeMap::new(),
                authenticated_base_olean_pins: Some(BTreeMap::new()),
                independent_kernel_recheck: Some(mk_ind()),
                builtin_manifest_blake3: None,
                base_cert_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            };
            NodeReceiptAttestation::for_store_world_receipt_unit_test(impl_id, &sw_rec)
        };

        let mut child_atts = Vec::with_capacity(4);
        let mut root_callees = Vec::with_capacity(4);
        let mut impl_to_cidx = BTreeMap::new();
        for (idx, c) in R5_COMPOSED_CHILDREN.iter().enumerate() {
            impl_to_cidx.insert(c.impl_id, idx);
            let bytes = img.rx_slice(&child_rx_ranges[idx]).unwrap();
            child_atts.push(mk_att(
                c.impl_id,
                c.fn_name,
                role_bundle.child_progs[idx].ssa_blake3(),
                bytes,
                bytes.len(),
                c.vaddr,
                c.static_stack_bytes,
                Vec::new(),
                Vec::new(),
            ));
            root_callees.push(VerifiedStoreWorldCalleeInfo {
                callee_idx: idx,
                name: c.fn_name.to_string(),
                builtin_kind: None,
                ssa_blake3: role_bundle.child_progs[idx].ssa_blake3().to_string(),
                raw_text_blake3: bytes_to_hex(&child_rx_ranges[idx].range_blake3()),
                text_blake3: hash_pcc_text_bytes(bytes),
                target_offset: c.offset_in_root,
                byte_len: c.len as usize,
                arity: 4,
                static_stack_bytes: c.static_stack_bytes,
                isa_required: Vec::new(),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: c.len,
                }],
            });
        }
        let root_sites: Vec<VerifiedCallSiteInfo> = role_bundle
            .parsed_root_sites
            .iter()
            .map(|site| {
                let cidx = impl_to_cidx[site.callee_impl_id.as_str()];
                let c = &R5_COMPOSED_CHILDREN[cidx];
                VerifiedCallSiteInfo {
                    site_id: format!("site_{}", site.site_id),
                    callee_index: cidx,
                    callee_fn: c.fn_name.to_string(),
                    callee_code_blake3: bytes_to_hex(&child_rx_ranges[cidx].range_blake3()),
                    callee_ssa_blake3: role_bundle.child_progs[cidx].ssa_blake3().to_string(),
                    callee_contract_blake3: None,
                }
            })
            .collect();
        const ROOT_IMPL_ID: &str = "impl_os_step_root_nvme_auth";
        let root_att = mk_att(
            ROOT_IMPL_ID,
            "os_step_root_nvme_auth_exec",
            role_bundle.root_prog.ssa_blake3(),
            linked_slice,
            R5_COMPOSED_ROOT_CALLER_LEN as usize,
            R5_COMPOSED_ROOT_VADDR,
            R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES,
            root_callees,
            root_sites,
        );
        let clobbers = derive_sysv_x86_64_clobbers(&BTreeSet::new());
        let sorted_order: [(usize, u64); 4] = [(1, 2048), (2, 4096), (0, 4096), (3, 4096)];
        let mut impl_to_node = BTreeMap::new();
        let mut nodes = Vec::with_capacity(5);
        let mut atts = Vec::with_capacity(5);
        let mut bindings = Vec::with_capacity(5);
        for (node_idx, &(cidx, arena_bytes)) in sorted_order.iter().enumerate() {
            let c = &R5_COMPOSED_CHILDREN[cidx];
            impl_to_node.insert(c.impl_id, node_idx);
            nodes.push(LinkNode {
                impl_id: c.impl_id.to_string(),
                spec_id: None,
                contract_id: child_atts[cidx].contract_id().to_string(),
                abi_id: child_atts[cidx].abi_id().to_string(),
                artifact_blake3: Some(child_atts[cidx].artifact_blake3().to_string()),
                receipt_blake3: Some(child_atts[cidx].receipt_blake3().to_string()),
                target_fabric: TargetFabric::X86_64,
                tier: VerifyTier::T1NativeBytes,
                isa_required: Vec::new(),
                checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                max_stack_bytes: c.static_stack_bytes as u64,
                live_stack_bytes: c.static_stack_bytes as u64,
                clobbers: clobbers.clone(),
                step_grade: None,
                caps: Vec::new(),
                oom_success_region: OomSuccessRegion::Scalar(0),
                repr_id: None,
                repr_descriptor: None,
                rx_pages: Vec::new(),
                rx_bytes: c.len,
                arena_bytes,
                rank: 0,
                callee_assumptions: Vec::new(),
            });
            atts.push(child_atts[cidx].clone());
            let sw_entry = role_bundle
                .catalog
                .resolve_exact(&role_bundle.child_import_ids[cidx])
                .unwrap()
                .clone();
            bindings.push(RootGraphNodeBinding {
                impl_id: c.impl_id.to_string(),
                sw_import_entry: Some(sw_entry),
                rx_range: child_rx_ranges[cidx],
                entry_vaddr: c.vaddr,
                caller_code_len: None,
                parsed_call_sw_sites: Vec::new(),
            });
        }
        let mut root_assumptions = Vec::new();
        let mut edges = Vec::new();
        for site in &role_bundle.parsed_root_sites {
            let cidx = impl_to_cidx[site.callee_impl_id.as_str()];
            let nidx = impl_to_node[site.callee_impl_id.as_str()];
            root_assumptions.push(CallSiteAssumption {
                site_id: site.site_id,
                expected_contract_id: child_atts[cidx].contract_id().to_string(),
                expected_spec_id: None,
                assumed_abi_id: None,
                target_fabric: TargetFabric::X86_64,
                max_stack_bytes: R5_COMPOSED_CHILDREN[cidx].static_stack_bytes as u64,
                allowed_clobbers: clobbers.clone(),
                step_grade: None,
                caps: Vec::new(),
                oom_success_region: OomSuccessRegion::Scalar(0),
                expected_repr_id: None,
                caller_live_stack: R5_COMPOSED_ROOT_LIVE_STACK_BYTES,
                call_overhead: 8,
            });
            edges.push(LinkEdge {
                caller_idx: 4,
                site_id: site.site_id,
                callee_idx: nidx,
                state_token: None,
                subsumption_blake3: None,
            });
        }
        nodes.push(LinkNode {
            impl_id: ROOT_IMPL_ID.to_string(),
            spec_id: None,
            contract_id: root_att.contract_id().to_string(),
            abi_id: root_att.abi_id().to_string(),
            artifact_blake3: Some(root_att.artifact_blake3().to_string()),
            receipt_blake3: Some(root_att.receipt_blake3().to_string()),
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: Vec::new(),
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES as u64,
            live_stack_bytes: R5_COMPOSED_ROOT_LIVE_STACK_BYTES,
            clobbers,
            step_grade: None,
            caps: Vec::new(),
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: Vec::new(),
            rx_bytes: R5_COMPOSED_ROOT_LINKED_LEN,
            arena_bytes: 16384,
            rank: 1,
            callee_assumptions: root_assumptions,
        });
        atts.push(root_att);
        bindings.push(RootGraphNodeBinding {
            impl_id: ROOT_IMPL_ID.to_string(),
            sw_import_entry: None,
            rx_range: root_linked_rx,
            entry_vaddr: R5_COMPOSED_ROOT_VADDR,
            caller_code_len: Some(R5_COMPOSED_ROOT_CALLER_LEN),
            parsed_call_sw_sites: role_bundle.parsed_root_sites.clone(),
        });
        let mut manifest = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 4,
            nodes,
            edges,
            rx_page_budget: 16,
            rx_page_size: Some(DEFAULT_RX_PAGE_SIZE),
            rx_byte_budget: Some(65_536),
            heap_budget: 65_536,
            max_instances: 16,
            root_max_stack_bytes: Some(R5_COMPOSED_ROOT_ABI_MAX_STACK_BYTES),
            state_token_aliases: Vec::new(),
            linkset_blake3: None,
        };
        manifest.linkset_blake3 = Some(compute_linkset_blake3(&manifest));
        let find_site = |id: &str| {
            role_bundle
                .parsed_root_sites
                .iter()
                .find(|s| s.callee_impl_id == id)
                .unwrap()
                .site_id
        };
        let graph_policy = RootGraphReleasePolicy {
            declared_root_impl_ids: vec![ROOT_IMPL_ID.to_string()],
            required_services: vec![
                RequiredServiceEdge {
                    service_name: "nvme_boot_init".to_string(),
                    required_event_id: "EV_BOOT_INIT".to_string(),
                    root_event_site_id: find_site("impl_nvme_boot_init"),
                    service_impl_id: "impl_nvme_boot_init".to_string(),
                    expected_contract_id: child_atts[0].contract_id().to_string(),
                },
                RequiredServiceEdge {
                    service_name: "cap_arena".to_string(),
                    required_event_id: "EV_CAP_CHECK".to_string(),
                    root_event_site_id: find_site("impl_cap_arena"),
                    service_impl_id: "impl_cap_arena".to_string(),
                    expected_contract_id: child_atts[1].contract_id().to_string(),
                },
                RequiredServiceEdge {
                    service_name: "gpu_compositor_auth".to_string(),
                    required_event_id: "EV_GPU_OP".to_string(),
                    root_event_site_id: find_site("impl_gpu_compositor_auth"),
                    service_impl_id: "impl_gpu_compositor_auth".to_string(),
                    expected_contract_id: child_atts[2].contract_id().to_string(),
                },
                RequiredServiceEdge {
                    service_name: "nvme_queue_v2".to_string(),
                    required_event_id: "EV_NVME_OP".to_string(),
                    root_event_site_id: find_site("impl_nvme_queue_v2"),
                    service_impl_id: "impl_nvme_queue_v2".to_string(),
                    expected_contract_id: child_atts[3].contract_id().to_string(),
                },
            ],
            admit_policy: AdmitPolicy {
                allowed_tiers: vec![VerifyTier::T1NativeBytes],
                banned_checkers: vec!["legacy-broken-checker-v0".to_string()],
                revoked_impls: Vec::new(),
                isa_profile: Vec::new(),
            },
            approved_subsumptions: BTreeMap::new(),
            require_independent_kernel: true,
        };
        CertifiedRootGraph::validate_with_import_catalog(
            img,
            &manifest,
            &graph_policy,
            &atts,
            &bindings,
            &role_bundle.catalog,
        )
        .expect("build test certified graph")
    }

    /// Wave 2 Pre-Blind Gate sequential live triple-kernel test proving ALL 7 mandatory cases
    /// under Option A pure `r5-hw-authorized-nvme-submit --require-live-replay`:
    /// 1. Positive Candidate A (`kernels/os/os_nvme_queue_v2.nssa`, 3,523 B) -> admitted.
    /// 2. Positive Alternate Different-Length Fixture (`S3_CAND_ALT_FIXTURE_NSSA`) -> admitted
    ///    with the EXACT SAME unchanged verifier AND EXACT SAME `(spec_id, contract_id, abi_id,
    ///    dossier_blake3, dossier_approval_blake3)`, while carrying distinct length, canonical
    ///    SSA hash, `SwImportId`, `raw_linked_text_blake3`, `image_blake3`, and `admitted_os_image_digest`.
    /// 3. Crossed Source/ELF controls (A ELF + Alt SSA AND Alt ELF + A SSA) -> rejected fail-closed.
    /// 4. Crossed Receipt Substitution controls (BOTH directions: A's v2 `ReleaseReceipt` against
    ///    Alt's `(artifact_blake3, claim_id)` AND Alt's v2 `ReleaseReceipt` against A's) -> rejected.
    /// 5. Wrong Child 3 Offset controls (shifted right AND shifted left into gap) -> rejected.
    /// 6. Well-Formed Byte-Valid `os_roles`-Passing Buggy Candidate C (`slt` signed inflight bug)
    ///    -> passes static unreplayed layout/boot/bridge/ratchet/`os_roles`, and under live replay
    ///    is REJECTED specifically with `E_PCC_NVME_QUEUE_CONTRACT_FAILED`!
    /// 7. Legacy `BehavioralContractOnly` refusal preserved across `r5-hw-nvme-connected`,
    ///    `r5-hw-composed-authorized-nvme`, and `r5-hw-full`.
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn s3_live_r5_authorized_nvme_submit_candidate_a_and_alt_and_negative_controls() {
        use crate::loader_image::E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED;
        use crate::release::check::COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM;
        use crate::release::receipt::{ReleasePolicy, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA};

        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let tmp = s2_make_temp_dir("s3-w2-live-preblind-gate");
        let cand_a_ssa = repo_root.join("kernels/os/os_nvme_queue_v2.nssa");
        let cand_alt_ssa = tmp.join("os_nvme_queue_alt.nssa");
        fs::write(&cand_alt_ssa, S3_CAND_ALT_FIXTURE_NSSA).expect("write cand_alt_fixture");

        // Buggy Candidate C: valid, memory-safe, os_roles-passing, but signed `<` (`i64.slt`)
        // on `inflight < 16`!
        let cand_a_src = fs::read_to_string(&cand_a_ssa).expect("read Candidate A SSA");
        let cand_buggy_src = cand_a_src.replacen(
            "%has_space = i64.ult %inflight, %c16",
            "%has_space = i64.slt %inflight, %c16",
            1,
        );
        assert_ne!(
            cand_buggy_src, cand_a_src,
            "Candidate C mutant must rewrite `i64.ult` to `i64.slt`"
        );
        let cand_c_ssa = tmp.join("os_nvme_queue_buggy_c.nssa");
        fs::write(&cand_c_ssa, &cand_buggy_src).expect("write cand_buggy_c_fixture");

        let img_a_elf = tmp.join("img-a.elf");
        let img_alt_elf = tmp.join("img-alt.elf");
        let img_c_elf = tmp.join("img-buggy-c.elf");
        build_real_r5_hw_composed_elf_with_candidate_for_test(&cand_a_ssa, &img_a_elf);
        build_real_r5_hw_composed_elf_with_candidate_for_test(&cand_alt_ssa, &img_alt_elf);
        build_real_r5_hw_composed_elf_with_candidate_for_test(&cand_c_ssa, &img_c_elf);

        let olean_dir = std::env::var("NOBLE_S3_WARM_OLEAN_DIR")
            .ok()
            .or_else(|| std::env::var("NOBLE_S2_WARM_OLEAN_DIR").ok())
            .map(PathBuf::from)
            .filter(|p| p.is_dir());

        let mk_args = |elf: &Path, cand_ssa: &Path, live: bool, gen: u64| VerifyReleaseProfileArgs {
            profile: ReleaseProfile::R5HwAuthorizedNvmeSubmit,
            elf_path: elf.to_path_buf(),
            require_live_replay: live,
            ssa_path: Some(repo_root.join(DEFAULT_R5_COMPOSED_ROOT_SSA_PATH)),
            candidate_nvme_ssa_path: Some(cand_ssa.to_path_buf()),
            proof_dir: repo_root.join("verification/gpu-lower/proofs"),
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            olean_dir: olean_dir.clone(),
            timeout_ms: 480_000,
            generation: gen,
            trust: LeanTrustOptions::default(),
        };

        // -------------------------------------------------------------------
        // 1. POSITIVE Candidate A (`kernels/os/os_nvme_queue_v2.nssa`, 3,523 B)
        // -------------------------------------------------------------------
        let report_a = run_verify_release_profile(&mk_args(&img_a_elf, &cand_a_ssa, true, 101))
            .expect("Case 1: Candidate A live triple-kernel parametric admission MUST succeed");
        assert!(report_a.passed && report_a.admitted && report_a.live_replayed);
        assert_eq!(report_a.profile, "r5-hw-authorized-nvme-submit");
        assert_eq!(report_a.status, "admitted");
        assert_eq!(report_a.authority_mode, "live-replayed-admitted-os-image");
        assert_eq!(report_a.total_exec_rx_bytes, 20_480);
        assert_eq!(report_a.covered_rx_bytes, 13_857);
        assert_eq!(report_a.unverified_rx_bytes, 6_623);
        assert_eq!(
            report_a.dossier_blake3.as_deref(),
            Some(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3)
        );
        assert_eq!(
            report_a.dossier_approval_blake3.as_deref(),
            Some(crate::loader_image::PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3)
        );
        assert_eq!(
            report_a.entries[0].composition_theorem,
            COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM
        );
        let child3_a = &report_a.child_entries.as_ref().expect("child entries A")[3];
        assert_eq!(child3_a.len, 3_523);
        let rec_a_val = report_a
            .release_receipt
            .as_ref()
            .expect("Candidate A v2 release_receipt");
        assert_eq!(rec_a_val["schema"].as_str(), Some(RELEASE_RECEIPT_SCHEMA));
        assert_eq!(
            rec_a_val["subject_kind"].as_str(),
            Some("composed_nvme_auth_parametric")
        );

        // -------------------------------------------------------------------
        // 2. POSITIVE Alternate Different-Length Fixture (`cand_alt_fixture`)
        // -------------------------------------------------------------------
        let report_alt =
            run_verify_release_profile(&mk_args(&img_alt_elf, &cand_alt_ssa, true, 102))
                .expect("Case 2: Alternate different-length fixture live triple-kernel admission MUST succeed");
        assert!(report_alt.passed && report_alt.admitted && report_alt.live_replayed);
        assert_eq!(report_alt.profile, "r5-hw-authorized-nvme-submit");
        assert_eq!(report_alt.status, "admitted");
        assert_eq!(report_alt.total_exec_rx_bytes, 20_480);
        assert!(report_alt.unverified_rx_bytes <= R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES);
        // EXACT SAME behavioral contract + frozen dossier + human approval!
        assert_eq!(report_alt.entries[0].spec_id, report_a.entries[0].spec_id);
        assert_eq!(
            report_alt.entries[0].contract_id,
            report_a.entries[0].contract_id
        );
        assert_eq!(report_alt.entries[0].abi_id, report_a.entries[0].abi_id);
        assert_eq!(report_alt.dossier_blake3, report_a.dossier_blake3);
        assert_eq!(
            report_alt.dossier_approval_blake3,
            report_a.dossier_approval_blake3
        );
        // GENUINELY DIFFERENT candidate identity, length, ELF, and admitted image digest!
        let child3_alt = &report_alt.child_entries.as_ref().expect("child entries Alt")[3];
        assert_ne!(
            child3_alt.len, child3_a.len,
            "Alt fixture MUST have distinct compiled length != 3,523 B (got {})",
            child3_alt.len
        );
        assert_ne!(child3_alt.canonical_ssa_blake3, child3_a.canonical_ssa_blake3);
        assert_ne!(child3_alt.sw_import_id, child3_a.sw_import_id);
        assert_ne!(child3_alt.raw_text_blake3, child3_a.raw_text_blake3);
        assert_ne!(report_alt.entries[0].range_blake3, report_a.entries[0].range_blake3);
        assert_ne!(report_alt.image_blake3, report_a.image_blake3);
        assert_ne!(
            report_alt.admitted_os_image_digest,
            report_a.admitted_os_image_digest
        );
        let rec_alt_val = report_alt
            .release_receipt
            .as_ref()
            .expect("Alt v2 release_receipt");
        assert_eq!(
            rec_alt_val["subject_kind"].as_str(),
            Some("composed_nvme_auth_parametric")
        );

        eprintln!(
            "[s3-preblind] Candidate A: child3_len={} B stack={} B root_peak={} B unverified_rx={} B image={} admitted={}",
            child3_a.len,
            child3_a.static_stack_bound_bytes,
            report_a.certified_root_graph.as_ref().unwrap().root_peak_stack_bytes,
            report_a.unverified_rx_bytes,
            report_a.image_blake3,
            report_a.admitted_os_image_digest.as_deref().unwrap_or("")
        );
        eprintln!(
            "[s3-preblind] Candidate Alt: child3_len={} B stack={} B root_peak={} B unverified_rx={} B image={} admitted={}",
            child3_alt.len,
            child3_alt.static_stack_bound_bytes,
            report_alt.certified_root_graph.as_ref().unwrap().root_peak_stack_bytes,
            report_alt.unverified_rx_bytes,
            report_alt.image_blake3,
            report_alt.admitted_os_image_digest.as_deref().unwrap_or("")
        );

        // -------------------------------------------------------------------
        // 3. CROSSED SOURCE / ELF CONTROLS (BOTH directions!)
        // -------------------------------------------------------------------
        let err_a_elf_alt_ssa =
            run_verify_release_profile(&mk_args(&img_a_elf, &cand_alt_ssa, true, 103))
                .expect_err("Case 3a: Image A ELF + Alt SSA MUST fail closed");
        eprintln!(
            "[s3-preblind] Neg 3a (A ELF + Alt SSA): {} — {}",
            err_a_elf_alt_ssa.code, err_a_elf_alt_ssa.message
        );
        assert_eq!(err_a_elf_alt_ssa.code, "E_PCC_SW_BYTES_MISMATCH");

        let err_alt_elf_a_ssa =
            run_verify_release_profile(&mk_args(&img_alt_elf, &cand_a_ssa, true, 104))
                .expect_err("Case 3b: Alt ELF + Image A SSA MUST fail closed");
        eprintln!(
            "[s3-preblind] Neg 3b (Alt ELF + A SSA): {} — {}",
            err_alt_elf_a_ssa.code, err_alt_elf_a_ssa.message
        );
        assert_eq!(err_alt_elf_a_ssa.code, "E_PCC_SW_BYTES_MISMATCH");

        // -------------------------------------------------------------------
        // 4. CROSSED RECEIPT SUBSTITUTION CONTROLS (BOTH directions!)
        // -------------------------------------------------------------------
        let policy = ReleasePolicy::pinned_435();
        let art_a = decode_hex_32(
            rec_a_val["artifact_blake3"].as_str().expect("art_a"),
            "art_a",
        )
        .unwrap();
        let claim_a = decode_hex_32(rec_a_val["claim_id"].as_str().expect("claim_a"), "claim_a")
            .unwrap();
        let art_alt = decode_hex_32(
            rec_alt_val["artifact_blake3"].as_str().expect("art_alt"),
            "art_alt",
        )
        .unwrap();
        let claim_alt = decode_hex_32(
            rec_alt_val["claim_id"].as_str().expect("claim_alt"),
            "claim_alt",
        )
        .unwrap();
        let untrusted_a: UntrustedReceipt =
            serde_json::from_value(rec_a_val.clone()).expect("parse A untrusted receipt");
        let untrusted_alt: UntrustedReceipt =
            serde_json::from_value(rec_alt_val.clone()).expect("parse Alt untrusted receipt");

        // Sanity: own receipts revalidate cleanly against own `(artifact, claim_id)`.
        untrusted_a
            .revalidate_against(&policy, art_a, claim_a)
            .expect("A receipt matches A");
        untrusted_alt
            .revalidate_against(&policy, art_alt, claim_alt)
            .expect("Alt receipt matches Alt");

        // Crossed direction 1: Alt receipt presented for A's `(artifact_blake3, claim_id)` -> REJECTED!
        let err_swap_alt_for_a = untrusted_alt
            .revalidate_against(&policy, art_a, claim_a)
            .expect_err("Case 4a: Alt receipt presented for A MUST fail closed");
        eprintln!(
            "[s3-preblind] Neg 4a (Alt receipt for A): {} — {}",
            err_swap_alt_for_a.code, err_swap_alt_for_a.message
        );
        assert_eq!(err_swap_alt_for_a.code, "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH");

        // Crossed direction 2: A receipt presented for Alt's `(artifact_blake3, claim_id)` -> REJECTED!
        let err_swap_a_for_alt = untrusted_a
            .revalidate_against(&policy, art_alt, claim_alt)
            .expect_err("Case 4b: A receipt presented for Alt MUST fail closed");
        eprintln!(
            "[s3-preblind] Neg 4b (A receipt for Alt): {} — {}",
            err_swap_a_for_alt.code, err_swap_a_for_alt.message
        );
        assert_eq!(err_swap_a_for_alt.code, "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH");

        // -------------------------------------------------------------------
        // 5. WRONG CHILD 3 OFFSET CONTROL
        // -------------------------------------------------------------------
        let mut wrong_off_bytes = fs::read(&img_a_elf).expect("read img A bytes");
        // In `--r5-hw-composed` ELF: `0x0020_1000` is at file offset `0x2000` (8,192 B),
        // so Child 3 (`0x0020_3880`, offset `10,368` in kernel window) starts at file offset `18,560`.
        let child3_file_off = 8_192 + 10_368;
        let child3_orig = wrong_off_bytes[child3_file_off..child3_file_off + 3_523].to_vec();
        // Shift Child 3 right by 16 bytes, leaving 0xCC padding at `0x0020_3880`.
        wrong_off_bytes[child3_file_off..child3_file_off + 16].fill(0xCC);
        wrong_off_bytes[child3_file_off + 16..child3_file_off + 16 + 3_523]
            .copy_from_slice(&child3_orig);
        let img_wrong_off_elf = tmp.join("img-wrong-child3-offset.elf");
        fs::write(&img_wrong_off_elf, &wrong_off_bytes).expect("write wrong offset ELF");
        let err_wrong_off =
            run_verify_release_profile(&mk_args(&img_wrong_off_elf, &cand_a_ssa, true, 105))
                .expect_err("Case 5: shifted Child 3 offset MUST fail closed");
        eprintln!(
            "[s3-preblind] Neg 5 (wrong Child 3 offset): {} — {}",
            err_wrong_off.code, err_wrong_off.message
        );
        assert_eq!(err_wrong_off.code, E_PROFILE_PARAMETRIC_LAYOUT_INVALID);

        // -------------------------------------------------------------------
        // 6. WELL-FORMED BYTE-VALID BUGGY CANDIDATE C (signed `slt` inflight!)
        // -------------------------------------------------------------------
        // First prove Buggy Candidate C passes ALL static structural/layout/Verus/bridge/ratchet/os_roles checks!
        let static_c = run_verify_release_profile(&mk_args(&img_c_elf, &cand_c_ssa, false, 106))
            .expect("Case 6 precheck: well-formed Buggy Candidate C MUST pass static unreplayed checks");
        assert!(static_c.passed && !static_c.admitted);

        // Then prove under live triple-kernel replay it passes StoreWorld compilation/safety and is
        // REJECTED specifically at `checkNvmeV2QueueContract == false`!
        let err_buggy_c = run_verify_release_profile(&mk_args(&img_c_elf, &cand_c_ssa, true, 107))
            .expect_err("Case 6: Buggy Candidate C MUST be rejected by behavioral contract checker");
        eprintln!(
            "[s3-preblind] Neg 6 (Buggy Candidate C slt inflight): {} — {}",
            err_buggy_c.code, err_buggy_c.message
        );
        assert_eq!(err_buggy_c.code, "E_PCC_NVME_QUEUE_CONTRACT_FAILED");

        // -------------------------------------------------------------------
        // 7. LEGACY `BehavioralContractOnly` REFUSAL PRESERVED
        // -------------------------------------------------------------------
        let img_a_loaded =
            LoaderImage::<StaticPvh>::from_bytes(fs::read(&img_a_elf).unwrap(), 108).unwrap();
        for legacy_prof in [
            ReleaseProfile::R5HwNvmeConnected,
            ReleaseProfile::R5HwComposedAuthorizedNvme,
            ReleaseProfile::R5HwFull,
        ] {
            let legacy_spec = legacy_prof.compiled_spec();
            let mut behavioral_entry = legacy_spec.entries[0].clone();
            behavioral_entry.candidate_pin = CandidatePinPolicy::BehavioralContractOnly;
            let dummy_claim = ReplayedKernelClaim::for_unit_test(
                [0x11; 32],
                [0x22; 32],
                [0x33; 32],
                crate::loader_image::ReplayedClaimBinding {
                    entry_symbol: behavioral_entry.entry_symbol.clone(),
                    slot_vaddr: Some(behavioral_entry.entry_vaddr),
                    spec_id: behavioral_entry.expected_spec_id,
                    contract_id: behavioral_entry.expected_contract_id,
                    abi_id: behavioral_entry.expected_abi_id,
                    canonical_ssa_blake3: [0x44; 32],
                    source_observation_model: behavioral_entry
                        .required_source_observation_model
                        .clone(),
                    target_observation_model: behavioral_entry
                        .required_target_observation_model
                        .clone(),
                    composition_theorem_name: behavioral_entry.required_composition_theorem.clone(),
                    assumptions: behavioral_entry.required_assumptions.clone(),
                },
            )
            .unwrap();
            let err = img_a_loaded
                .admit_entry(&behavioral_entry, &dummy_claim)
                .expect_err("Case 7: legacy profiles MUST still refuse BehavioralContractOnly");
            assert_eq!(err.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn parametric_root_ssa_template_hash_pin_fails_closed_on_drift() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let root_ssa = repo_root.join(DEFAULT_R5_COMPOSED_ROOT_SSA_PATH);
        let cand_ssa = repo_root.join("kernels/os").join(R5_COMPOSED_CHILDREN[3].ssa_filename);

        // Positive control: canonical Step 2/3 root template passes hash-pin + role check.
        let bundle = load_and_check_r5_composed_parametric_ssa_and_roles(&root_ssa, &cand_ssa)
            .expect("canonical root SSA template MUST pass hash-pin");
        assert_eq!(bundle.root_prog.fn_name(), "os_step_root_nvme_auth_exec");

        // Negative control: 1-byte comment drift in root template MUST fail closed with
        // `E_PROFILE_ROOT_TEMPLATE_MISMATCH`!
        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-root-template-drift-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).expect("create temp dir");
        let drifted_root = tmp.join("os_step_root_nvme_auth_v2.nssa");
        for child in &R5_COMPOSED_CHILDREN[..3] {
            let src = repo_root.join("kernels/os").join(child.ssa_filename);
            fs::copy(&src, tmp.join(child.ssa_filename)).expect("copy sibling child SSA");
        }
        let mut drifted_src = fs::read_to_string(&root_ssa).expect("read real root template");
        drifted_src.push_str("\n// drifted root template\n");
        fs::write(&drifted_root, drifted_src).expect("write drifted root template");

        let err = match load_and_check_r5_composed_parametric_ssa_and_roles(&drifted_root, &cand_ssa)
        {
            Ok(_) => panic!("drifted composed root SSA template MUST fail closed"),
            Err(e) => e,
        };
        assert_eq!(err.code, E_PROFILE_ROOT_TEMPLATE_MISMATCH);

        let _ = fs::remove_dir_all(&tmp);
    }
}
