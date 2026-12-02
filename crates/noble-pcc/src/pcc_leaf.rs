#![forbid(unsafe_code)]
//! Consumer-Owned Leaf-Kernel Proof-Carrying ELF Verifier (`noble-pcc verify-leaf-pcc`).
//!
//! Directly verifies any of the 6 HW-56 proved standalone PIC leaf kernels against the
//! **final executable ELF64** (PVH unikernel `ET_EXEC`/`ET_DYN` via `--vaddr <HEX_OR_DEC>`,
//! even when completely stripped `e_shoff == 0`, OR a standalone `.so` via `--symbol <SYM>`):
//!
//! 1. `resp_index_lf_avx512` (191 B, `X86_64RespIndexSem`)
//! 2. `fnv1a_hash_u8` (47 B, `X86_64Fnv1aSem`)
//! 3. `bytes_eq_avx512` (134 B, `X86_64MemEqSem`)
//! 4. `rfc1071_cksum_u8` (215 B, `X86_64CksumSem`)
//! 5. `virtio_rx_consume_validate` (119 B, `X86_64VirtioDmaSem`)
//! 6. `virtio_rx_recycle_avail` (84 B, `X86_64VirtioDmaSem`)
//!
//! **Strict TCB Guarantees:**
//! - Extracts exact executable bytes strictly from ELF64 `PF_X && !PF_W` `PT_LOAD` segments
//!   (rejecting W+X segments, overlapping `PT_LOAD`, and executable `PT_GNU_STACK`).
//! - Computes a domain-tagged (`noble-pcc-leaf-semantics/v1`) BLAKE3 pin over EVERY module in
//!   the leaf's exact topological Lean source closure (rejecting any drift fail-closed with
//!   `E_PCC_SEMANTICS_PIN_MISMATCH` unless `--allow-unpinned-semantics` is passed).
//! - Uses a shared cryptographic `leaf-base-oleans-manifest.json` cache so warm runs across
//!   all 6 slots reuse `NobleMemSem`/`X86_64MemSem`/`X86_64LoopInv`/`X86_64Avx2Sem` safely
//!   while refusing bare/symlinked/tampered `.olean` files (`E_PCC_OLEAN_CACHE_TAMPERED`).
//! - Generates a 100% consumer-owned Lean 4.35 module asserting exact byte equality
//!   `emittedBytes_<tag> = <bytesIdent> := rfl`, dynamically audits `#print axioms` on BOTH
//!   the leaf's flagship soundness theorem AND `emittedBytes_eq_proved` (`⊆ [propext,
//!   Classical.choice, Quot.sound]`), and when `--independent-kernel` is passed replays BOTH
//!   roots through `leanexport` -> strict 8 MiB `nanoda_bin` (`stack_size_bytes: 8_388_608`,
//!   `unpermitted_axiom_hard_error: true`) AND `leanchecker-paranoid --fresh`!

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes, PccElfError};

use crate::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, emit_lean_byte_list,
    extract_elf_symbol_text_with_max_bytes, resolve_and_verify_independent_kernel_tools,
    resolve_and_verify_lean_toolchain, resolve_private_olean_cache_root, LeanTrustOptions,
    MAX_PCC_TEXT_BYTES,
};
use crate::pcc_report::{parse_elf64_loader_view, ExecSegmentRange};

/// Schema tag for `verify-leaf-pcc` verification receipts.
pub const PCC_LEAF_RECEIPT_SCHEMA: &str = "noble-pcc-leaf-verify/v1";

/// Domain tag for hashing a leaf's full topological Lean source closure (`semantics_blake3`).
pub const PCC_LEAF_SEMANTICS_DOMAIN: &str = "noble-pcc-leaf-semantics/v1";

/// Domain tag for hashing consumer-generated leaf verification Lean source (`stmt_blake3`).
pub const PCC_LEAF_STMT_DOMAIN: &str = "noble-pcc-leaf-stmt/v1";

/// Domain tag for synthesizing canonical leaf specification identity (`ssa_blake3`).
pub const PCC_LEAF_SPEC_DOMAIN: &str = "noble-pcc-leaf-spec/v1";

/// Domain tag for hashing individual Lean source files inside `LeafBaseOleansManifest`.
pub const LEAF_MODULE_SOURCE_DOMAIN: &str = "noble-pcc-leaf-mod-src/v1";

/// Schema tag for the shared leaf base `.olean` cache sidecar manifest.
pub const LEAF_BASE_OLEANS_MANIFEST_SCHEMA: &str = "noble-pcc-leaf-base-oleans/v1";

/// Filename of the cryptographic sidecar manifest stored inside the leaf `.olean` cache dir.
pub const LEAF_BASE_OLEANS_MANIFEST_FILENAME: &str = "leaf-base-oleans-manifest.json";

/// Domain tag for authenticating `LeafBaseOleansManifest`.
pub const LEAF_BASE_OLEANS_MANIFEST_DOMAIN: &str = "noble-pcc-leaf-base-oleans-manifest/v1";

/// Strict 8 MiB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const LEAF_NANODA_STRICT_STACK_BYTES: u64 = 8_388_608;

/// Default Lean timeout (ms) for leaf verification.
pub const DEFAULT_LEAF_LEAN_TIMEOUT_MS: u64 = 120_000;

/// Default `.olean` build timeout (ms) per Lean module.
const LEAF_OLEAN_BUILD_TIMEOUT_MS: u64 = 300_000;

/// Minimum timeout (ms) for independent dual-kernel replay (`nanoda_bin` 8 MiB +
/// `leanchecker-paranoid --fresh`).
const DEFAULT_LEAF_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000;

const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;

/// Compiled-in full transitive closure BLAKE3 pin for `resp_index_lf_avx512`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64Avx2Sem`, `X86_64RespIndexSem`).
pub const PINNED_LEAF_CLOSURE_RESP_INDEX_LF_AVX512: &str =
    "a90c0c8071d1d42f56890d84ad4d4f41d41d0155b2f3b6f3e923aa639d5378b4";

/// Compiled-in full transitive closure BLAKE3 pin for `fnv1a_hash_u8`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64Fnv1aSem`).
pub const PINNED_LEAF_CLOSURE_FNV1A_HASH_U8: &str =
    "658b7a15650814960020feaba35078b259225eca1037c7e394402772aa1e6ac1";

/// Compiled-in full transitive closure BLAKE3 pin for `bytes_eq_avx512`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64Avx2Sem`, `X86_64MemEqSem`).
pub const PINNED_LEAF_CLOSURE_BYTES_EQ_AVX512: &str =
    "d44c623d8f78883cd8c6981c8186d80f264f3463d64f3497002757f6417d8a42";

/// Compiled-in full transitive closure BLAKE3 pin for `rfc1071_cksum_u8`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64CksumSem`).
pub const PINNED_LEAF_CLOSURE_RFC1071_CKSUM_U8: &str =
    "b4dc49263ba0bba7f82eb2855949ae0a72d98389d16e51b9ed2a077551c33d01";

/// Compiled-in full transitive closure BLAKE3 pin for `virtio_rx_consume_validate`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64VirtioDmaSem`).
pub const PINNED_LEAF_CLOSURE_VIRTIO_RX_CONSUME_VALIDATE: &str =
    "cc655650e0aa87ffe3bb42f51e04a755ff45869533fd6240e109fc1e1a3ceed8";

/// Compiled-in full transitive closure BLAKE3 pin for `virtio_rx_recycle_avail`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64VirtioDmaSem`).
pub const PINNED_LEAF_CLOSURE_VIRTIO_RX_RECYCLE_AVAIL: &str =
    "cc655650e0aa87ffe3bb42f51e04a755ff45869533fd6240e109fc1e1a3ceed8";

/// Union of all 9 Lean modules appearing across the 6 HW-56 leaf closures.
const ALL_LEAF_CACHE_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64RespIndexSem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64VirtioDmaSem",
];

static LEAF_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Consumer-owned selector for the 6 HW-56 proved standalone PIC leaf kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LeafKernel {
    RespIndexLfAvx512,
    Fnv1aHashU8,
    BytesEqAvx512,
    Rfc1071CksumU8,
    VirtioRxConsumeValidate,
    VirtioRxRecycleAvail,
}

impl LeafKernel {
    pub const ALL: &'static [Self] = &[
        Self::RespIndexLfAvx512,
        Self::Fnv1aHashU8,
        Self::BytesEqAvx512,
        Self::Rfc1071CksumU8,
        Self::VirtioRxConsumeValidate,
        Self::VirtioRxRecycleAvail,
    ];

    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "resp_index_lf_avx512" => Ok(Self::RespIndexLfAvx512),
            "fnv1a_hash_u8" => Ok(Self::Fnv1aHashU8),
            "bytes_eq_avx512" => Ok(Self::BytesEqAvx512),
            "rfc1071_cksum_u8" => Ok(Self::Rfc1071CksumU8),
            "virtio_rx_consume_validate" => Ok(Self::VirtioRxConsumeValidate),
            "virtio_rx_recycle_avail" => Ok(Self::VirtioRxRecycleAvail),
            other => Err(PccElfError::new(
                "E_PCC_LEAF_UNKNOWN",
                format!(
                    "unknown --leaf `{other}` (expected one of: resp_index_lf_avx512, fnv1a_hash_u8, bytes_eq_avx512, rfc1071_cksum_u8, virtio_rx_consume_validate, virtio_rx_recycle_avail)"
                ),
            )),
        }
    }

    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::RespIndexLfAvx512 => "resp_index_lf_avx512",
            Self::Fnv1aHashU8 => "fnv1a_hash_u8",
            Self::BytesEqAvx512 => "bytes_eq_avx512",
            Self::Rfc1071CksumU8 => "rfc1071_cksum_u8",
            Self::VirtioRxConsumeValidate => "virtio_rx_consume_validate",
            Self::VirtioRxRecycleAvail => "virtio_rx_recycle_avail",
        }
    }

    pub const fn expected_len(self) -> usize {
        match self {
            Self::RespIndexLfAvx512 => 191,
            Self::Fnv1aHashU8 => 47,
            Self::BytesEqAvx512 => 134,
            Self::Rfc1071CksumU8 => 215,
            Self::VirtioRxConsumeValidate => 119,
            Self::VirtioRxRecycleAvail => 84,
        }
    }

    pub const fn lean_module(self) -> &'static str {
        match self {
            Self::RespIndexLfAvx512 => "X86_64RespIndexSem",
            Self::Fnv1aHashU8 => "X86_64Fnv1aSem",
            Self::BytesEqAvx512 => "X86_64MemEqSem",
            Self::Rfc1071CksumU8 => "X86_64CksumSem",
            Self::VirtioRxConsumeValidate | Self::VirtioRxRecycleAvail => "X86_64VirtioDmaSem",
        }
    }

    pub const fn lean_bytes_ident(self) -> &'static str {
        match self {
            Self::RespIndexLfAvx512 => "X86_64RespIndexSem.respIndexLfAvx512Bytes",
            Self::Fnv1aHashU8 => "X86_64Fnv1aSem.fnv1aHashU8Bytes",
            Self::BytesEqAvx512 => "X86_64MemEqSem.bytesEqAvx512Bytes",
            Self::Rfc1071CksumU8 => "X86_64CksumSem.rfc1071CksumBytes",
            Self::VirtioRxConsumeValidate => "X86_64VirtioDmaSem.virtioRxConsumeValidateBytes",
            Self::VirtioRxRecycleAvail => "X86_64VirtioDmaSem.virtioRxRecycleAvailBytes",
        }
    }

    pub const fn lean_theorem_ident(self) -> &'static str {
        match self {
            Self::RespIndexLfAvx512 => "X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines",
            Self::Fnv1aHashU8 => "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
            Self::BytesEqAvx512 => "X86_64MemEqSem.bytes_eq_avx512_unbounded_refines",
            Self::Rfc1071CksumU8 => "X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines",
            Self::VirtioRxConsumeValidate => {
                "X86_64VirtioDmaSem.virtio_rx_consume_validate_sound"
            }
            Self::VirtioRxRecycleAvail => "X86_64VirtioDmaSem.virtio_rx_recycle_avail_sound",
        }
    }

    /// Strict topological module closure required to compile and verify this leaf.
    pub const fn closure_modules(self) -> &'static [&'static str] {
        match self {
            Self::RespIndexLfAvx512 => &[
                "NobleMemSem",
                "X86_64MemSem",
                "X86_64LoopInv",
                "X86_64Avx2Sem",
                "X86_64RespIndexSem",
            ],
            Self::Fnv1aHashU8 => &[
                "NobleMemSem",
                "X86_64MemSem",
                "X86_64LoopInv",
                "X86_64Fnv1aSem",
            ],
            Self::BytesEqAvx512 => &[
                "NobleMemSem",
                "X86_64MemSem",
                "X86_64LoopInv",
                "X86_64Avx2Sem",
                "X86_64MemEqSem",
            ],
            Self::Rfc1071CksumU8 => &[
                "NobleMemSem",
                "X86_64MemSem",
                "X86_64LoopInv",
                "X86_64CksumSem",
            ],
            Self::VirtioRxConsumeValidate | Self::VirtioRxRecycleAvail => &[
                "NobleMemSem",
                "X86_64MemSem",
                "X86_64LoopInv",
                "X86_64VirtioDmaSem",
            ],
        }
    }

    pub const fn pinned_semantics_blake3(self) -> &'static str {
        match self {
            Self::RespIndexLfAvx512 => PINNED_LEAF_CLOSURE_RESP_INDEX_LF_AVX512,
            Self::Fnv1aHashU8 => PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
            Self::BytesEqAvx512 => PINNED_LEAF_CLOSURE_BYTES_EQ_AVX512,
            Self::Rfc1071CksumU8 => PINNED_LEAF_CLOSURE_RFC1071_CKSUM_U8,
            Self::VirtioRxConsumeValidate => PINNED_LEAF_CLOSURE_VIRTIO_RX_CONSUME_VALIDATE,
            Self::VirtioRxRecycleAvail => PINNED_LEAF_CLOSURE_VIRTIO_RX_RECYCLE_AVAIL,
        }
    }

    /// Static stack usage (bytes) for each standalone PIC leaf (zero stack frame, leaf-only).
    pub const fn static_stack_bound_bytes(self) -> u64 {
        0
    }
}

/// Returns `true` iff `leaf_name` is a known HW-56 proved leaf AND `semantics_blake3`
/// matches its compiled-in full transitive closure BLAKE3 pin.
pub fn is_pinned_leaf_semantics(leaf_name: &str, semantics_blake3: &str) -> bool {
    LeafKernel::parse_cli(leaf_name)
        .map(|leaf| semantics_blake3 == leaf.pinned_semantics_blake3())
        .unwrap_or(false)
}

/// Target locator inside `--elf` for `verify-leaf-pcc`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LeafElfTarget {
    /// Exact virtual address inside a `PF_X && !PF_W` `PT_LOAD` segment (works on stripped PVH ELFs).
    Vaddr(u64),
    /// Dynamic symbol name resolved via full loader-view `extract_elf_symbol_text_with_max_bytes`.
    Symbol(String),
}

/// CLI / library request for `noble-pcc verify-leaf-pcc`.
#[derive(Clone, Debug)]
pub struct VerifyLeafPccArgs {
    pub leaf: LeafKernel,
    pub elf_path: PathBuf,
    pub target: LeafElfTarget,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub olean_dir: Option<PathBuf>,
    pub out_path: Option<PathBuf>,
    pub independent_kernel: bool,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Independent dual-kernel recheck report (`nanoda_bin` strict 8 MiB stack +
/// `leanchecker-paranoid --fresh`) for `verify-leaf-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeafIndependentKernelReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanchecker_paranoid_sha256: String,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
}

/// Authentic verification receipt returned by `noble-pcc verify-leaf-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyLeafPccReceipt {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub trust_model: String,
    pub leaf_name: String,
    pub fn_name: String,
    pub elf_path: String,
    pub elf_blake3: String,
    pub vaddr_start: u64,
    pub vaddr_end: u64,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_blake3: String,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub static_stack_bound_bytes: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<LeafIndependentKernelReport>,
}

// ============================================================================
// Loader-View ELF64 Extraction (`--vaddr` or `--symbol`)
// ============================================================================

/// Parse a decimal or `0x`/`0X`-prefixed hexadecimal `u64` virtual address.
pub fn parse_vaddr_dec_or_hex(raw: &str) -> Result<u64, PccElfError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(PccElfError::new("E_USAGE", "--vaddr must be non-empty"));
    }
    let parsed = if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16)
    } else {
        trimmed.parse::<u64>()
    };
    parsed.map_err(|_| {
        PccElfError::new(
            "E_USAGE",
            format!("invalid --vaddr `{raw}` (expected decimal or 0x... hexadecimal u64)"),
        )
    })
}

fn slice_wx_clean_exec_vaddr<'a>(
    elf_bytes: &'a [u8],
    exec_segments: &[ExecSegmentRange],
    vaddr_start: u64,
    expected_len: usize,
) -> Result<(u64, &'a [u8]), PccElfError> {
    let vaddr_end = vaddr_start
        .checked_add(expected_len as u64)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_RANGE_OUTSIDE_PF_X",
                "leaf vaddr_start + expected_len overflow",
            )
        })?;
    for seg in exec_segments {
        if (seg.p_flags & PF_X) == 0 || (seg.p_flags & PF_W) != 0 {
            return Err(PccElfError::new(
                "E_PCC_WX_SEGMENT",
                format!(
                    "executable PT_LOAD segment at 0x{:x} violates W^X (flags=0x{:x})",
                    seg.p_vaddr, seg.p_flags
                ),
            ));
        }
        let seg_end = seg.p_vaddr.saturating_add(seg.p_filesz);
        if vaddr_start >= seg.p_vaddr && vaddr_end <= seg_end {
            let rel = vaddr_start - seg.p_vaddr;
            let file_off = usize::try_from(seg.p_offset.checked_add(rel).ok_or_else(|| {
                PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "leaf file offset overflow")
            })?)
            .map_err(|_| {
                PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "leaf file offset overflows usize")
            })?;
            let file_end = file_off.checked_add(expected_len).ok_or_else(|| {
                PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "leaf file slice end overflow")
            })?;
            let slice = elf_bytes.get(file_off..file_end).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_RANGE_OUTSIDE_PF_X",
                    format!(
                        "leaf file slice [0x{file_off:x}, 0x{file_end:x}) exceeds ELF length {}",
                        elf_bytes.len()
                    ),
                )
            })?;
            return Ok((vaddr_end, slice));
        }
    }
    Err(PccElfError::new(
        "E_PCC_RANGE_OUTSIDE_PF_X",
        format!(
            "leaf range [0x{vaddr_start:x}, 0x{vaddr_end:x}) does not lie inside any PF_X && !PF_W PT_LOAD segment"
        ),
    ))
}

/// Extract exact loader-view executable bytes for `leaf` from `elf_bytes` via either
/// `--vaddr` (direct `PT_LOAD` `PF_X && !PF_W`) or `--symbol` (`extract_elf_symbol_text_with_max_bytes`
/// cross-checked against `PF_X && !PF_W` `PT_LOAD`).
pub fn extract_leaf_bytes_from_elf(
    elf_bytes: &[u8],
    leaf: LeafKernel,
    target: &LeafElfTarget,
) -> Result<(String, u64, u64, Vec<u8>), PccElfError> {
    let loader_view = parse_elf64_loader_view(elf_bytes)?;
    let expected_len = leaf.expected_len();
    match target {
        LeafElfTarget::Vaddr(vaddr_start) => {
            let (vaddr_end, slice) = slice_wx_clean_exec_vaddr(
                elf_bytes,
                &loader_view.exec_segments,
                *vaddr_start,
                expected_len,
            )?;
            Ok((
                leaf.canonical_name().to_string(),
                *vaddr_start,
                vaddr_end,
                slice.to_vec(),
            ))
        }
        LeafElfTarget::Symbol(sym) => {
            let extracted =
                extract_elf_symbol_text_with_max_bytes(elf_bytes, sym, MAX_PCC_TEXT_BYTES)?;
            if extracted.bytes.len() != expected_len {
                return Err(PccElfError::new(
                    "E_PCC_LEAF_LEN_MISMATCH",
                    format!(
                        "symbol `{sym}` length ({} bytes) disagrees with expected `{}` length ({expected_len} bytes)",
                        extracted.bytes.len(),
                        leaf.canonical_name()
                    ),
                ));
            }
            let (vaddr_end, lv_slice) = slice_wx_clean_exec_vaddr(
                elf_bytes,
                &loader_view.exec_segments,
                extracted.vaddr,
                expected_len,
            )?;
            if lv_slice != extracted.bytes.as_slice() {
                return Err(PccElfError::new(
                    "E_PCC_LOADER_VIEW_MISMATCH",
                    format!(
                        "symbol `{sym}` extracted bytes disagree with PF_X PT_LOAD loader view at 0x{:x}",
                        extracted.vaddr
                    ),
                ));
            }
            Ok((sym.clone(), extracted.vaddr, vaddr_end, extracted.bytes))
        }
    }
}

// ============================================================================
// Transitive Closure BLAKE3 Pinning & Consumer-Owned Lean Source Generation
// ============================================================================

fn compute_single_module_source_hash(mod_name: &str, bytes: &[u8]) -> String {
    let mut buf = Vec::with_capacity(mod_name.len() + 1 + bytes.len());
    buf.extend_from_slice(mod_name.as_bytes());
    buf.push(0);
    buf.extend_from_slice(bytes);
    blake3_domain(LEAF_MODULE_SOURCE_DOMAIN, &buf)
}

/// Compute the canonical domain-tagged (`noble-pcc-leaf-semantics/v1`) BLAKE3 hash over
/// EVERY module in `leaf.closure_modules()` (`mod_name || NUL || source_bytes || NUL`).
pub fn compute_leaf_semantics_blake3(
    proof_dir: &Path,
    leaf: LeafKernel,
) -> Result<String, PccElfError> {
    let mut buf = Vec::new();
    for &mod_name in leaf.closure_modules() {
        let path = proof_dir.join(format!("{mod_name}.lean"));
        let bytes = fs::read(&path).map_err(|e| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("failed reading {}: {e}", path.display()),
            )
        })?;
        buf.extend_from_slice(mod_name.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&bytes);
        buf.push(0);
    }
    Ok(blake3_domain(PCC_LEAF_SEMANTICS_DOMAIN, &buf))
}

/// Verify compiled-in leaf closure pin (and optional `--expected-source-closure`).
/// Fails closed with `E_PCC_SEMANTICS_PIN_MISMATCH` unless `trust.allow_unpinned_semantics`.
pub fn verify_leaf_semantics_pin(
    leaf: LeafKernel,
    semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<bool, PccElfError> {
    if let Some(ref explicit) = trust.expected_source_closure {
        let norm = explicit.trim().to_ascii_lowercase();
        if norm.len() != 64 || !norm.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "invalid --expected-source-closure digest `{explicit}` (expected 64 hex chars)"
                ),
            ));
        }
        if semantics_blake3 != norm {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "leaf `{}` semantics_blake3 ({semantics_blake3}) disagrees with --expected-source-closure ({norm})",
                    leaf.canonical_name()
                ),
            ));
        }
    }

    let expected_pin = leaf.pinned_semantics_blake3();
    let matches_pin = semantics_blake3 == expected_pin;
    if !matches_pin && !trust.allow_unpinned_semantics {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "leaf `{}` semantics_blake3 ({semantics_blake3}) disagrees with compiled-in pin ({expected_pin}); pass --allow-unpinned-semantics only for unpinned-dev runs",
                leaf.canonical_name()
            ),
        ));
    }
    Ok(matches_pin)
}

/// Compute honest `trust_model` label unified with `pcc_linked.rs` and `pcc_store_world.rs`.
pub fn compute_leaf_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    allow_unpinned_semantics: bool,
    allow_unpinned_lean: bool,
) -> String {
    if !semantics_pinned || allow_unpinned_semantics || allow_unpinned_lean {
        "unpinned-dev".to_string()
    } else if independent_kernel {
        "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string()
    } else {
        "lean4.35-only".to_string()
    }
}

/// Compute canonical leaf specification identity digest (`ssa_blake3`).
pub fn compute_leaf_ssa_blake3(leaf: LeafKernel, semantics_blake3: &str) -> String {
    let payload = format!(
        "{}\0{}\0{}\0{}\0{}",
        leaf.canonical_name(),
        leaf.lean_module(),
        leaf.lean_bytes_ident(),
        leaf.lean_theorem_ident(),
        semantics_blake3
    );
    blake3_domain(PCC_LEAF_SPEC_DOMAIN, payload.as_bytes())
}

/// Render 100% consumer-owned Lean 4.35 leaf verification module.
pub fn render_leaf_verification_lean(leaf: LeafKernel, extracted_bytes: &[u8]) -> String {
    let tag = leaf.canonical_name();
    let byte_list = emit_lean_byte_list(extracted_bytes);
    format!(
        "import {mod_name}\n\n\
         set_option maxRecDepth 4096 in\n\
         def emittedBytes_{tag} : List UInt8 := {byte_list}\n\n\
         set_option maxRecDepth 4096 in\n\
         theorem emittedBytes_eq_proved : emittedBytes_{tag} = {bytes_ident} := rfl\n\n\
         #print axioms {thm_ident}\n\
         #print axioms emittedBytes_eq_proved\n",
        mod_name = leaf.lean_module(),
        tag = tag,
        byte_list = byte_list,
        bytes_ident = leaf.lean_bytes_ident(),
        thm_ident = leaf.lean_theorem_ident(),
    )
}

// ============================================================================
// Private Sandbox, Shared Authenticated `.olean` Cache & Dual-Kernel Replay
// ============================================================================

#[cfg(unix)]
fn set_mode(path: &Path, mode: u32) {
    let _ = fs::set_permissions(path, fs::Permissions::from_mode(mode));
}

#[cfg(not(unix))]
fn set_mode(_path: &Path, _mode: u32) {}

struct LeafSandbox {
    root: PathBuf,
    cwd: PathBuf,
    home: PathBuf,
    tmp: PathBuf,
    src: PathBuf,
    out_olean: PathBuf,
}

impl LeafSandbox {
    fn create(tag: &str) -> Result<Self, PccElfError> {
        let pid = std::process::id();
        let seq = LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("noble_pcc_leaf_{tag}_{pid}_{seq}"));
        let cwd = root.join("cwd");
        let home = root.join("home");
        let tmp = root.join("tmp");
        let src = root.join("src");
        let out_olean = root.join("olean");
        for dir in [&root, &cwd, &home, &tmp, &src, &out_olean] {
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            builder.mode(0o700);
            builder.create(dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating sandbox dir {}: {e}", dir.display()),
                )
            })?;
            set_mode(dir, 0o700);
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
            src,
            out_olean,
        })
    }
}

impl Drop for LeafSandbox {
    fn drop(&mut self) {
        for dir in [
            &self.cwd,
            &self.home,
            &self.tmp,
            &self.src,
            &self.out_olean,
            &self.root,
        ] {
            set_mode(dir, 0o700);
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

struct CmdOut {
    exit_code: Option<i32>,
    success: bool,
    stdout: String,
    stderr: String,
    elapsed_ms: u64,
}

fn run_cmd_timeout(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
) -> Result<CmdOut, PccElfError> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let start = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("failed spawning `{label}`: {e}"),
        )
    })?;
    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();
    let t_out = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = stdout_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let t_err = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = stderr_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let deadline = Duration::from_millis(timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = t_out.join();
                let _ = t_err.join();
                return Err(PccElfError::new(
                    "E_PCC_LEAN_UNAVAILABLE",
                    format!("failed waiting on `{label}`: {e}"),
                ));
            }
        }
    };
    let elapsed_ms = start.elapsed().as_millis() as u64;
    let stdout = String::from_utf8_lossy(&t_out.join().unwrap_or_default()).to_string();
    let stderr = String::from_utf8_lossy(&t_err.join().unwrap_or_default()).to_string();
    let Some(st) = status else {
        return Err(PccElfError::new(
            "E_PCC_LEAN_TIMEOUT",
            format!("`{label}` exceeded hard timeout of {timeout_ms} ms"),
        )
        .with_lean_details(elapsed_ms, Vec::new(), Some(format!("{stdout}{stderr}"))));
    };
    Ok(CmdOut {
        exit_code: st.code(),
        success: st.success(),
        stdout,
        stderr,
        elapsed_ms,
    })
}

/// Cryptographic sidecar manifest (`leaf-base-oleans-manifest.json`) shared across all 6 HW-56
/// leaf closures so warm runs reuse `NobleMemSem`/`X86_64MemSem`/`X86_64LoopInv`/`X86_64Avx2Sem`
/// without rebuilding while rejecting any bare/symlinked/tampered `.olean` file fail-closed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeafBaseOleansManifest {
    pub schema: String,
    pub lean_binary_sha256: String,
    /// Per-module domain-tagged source BLAKE3 (`mod_name -> source_blake3`).
    pub module_sources: BTreeMap<String, String>,
    /// Per-module compiled `.olean` BLAKE3 (`mod_name -> olean_blake3`).
    pub module_oleans: BTreeMap<String, String>,
    pub manifest_blake3: String,
}

/// Compute canonical domain-separated BLAKE3 over `LeafBaseOleansManifest` fields.
pub fn compute_leaf_base_oleans_manifest_blake3(
    lean_binary_sha256: &str,
    module_sources: &BTreeMap<String, String>,
    module_oleans: &BTreeMap<String, String>,
) -> String {
    let mut buf = Vec::new();
    buf.extend_from_slice(LEAF_BASE_OLEANS_MANIFEST_SCHEMA.as_bytes());
    buf.push(0);
    buf.extend_from_slice(lean_binary_sha256.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(module_sources.len() as u64).to_le_bytes());
    for (k, v) in module_sources {
        buf.extend_from_slice(k.as_bytes());
        buf.push(0);
        buf.extend_from_slice(v.as_bytes());
        buf.push(0);
    }
    buf.extend_from_slice(&(module_oleans.len() as u64).to_le_bytes());
    for (k, v) in module_oleans {
        buf.extend_from_slice(k.as_bytes());
        buf.push(0);
        buf.extend_from_slice(v.as_bytes());
        buf.push(0);
    }
    blake3_domain(LEAF_BASE_OLEANS_MANIFEST_DOMAIN, &buf)
}

fn check_leaf_pinned_olean_expectations(
    mod_name: &str,
    actual_hash: &str,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    let has_pins = !trust.expected_olean_blake3.is_empty();
    if trust.require_pinned_oleans && !has_pins {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
            "pinned .olean verification required (--require-pinned-oleans), but no --expected-olean-blake3 pins were supplied",
        ));
    }
    if has_pins {
        let Some(expected_hash) = trust.expected_olean_blake3.get(mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                format!("expected_olean_blake3 pin table missing module `{mod_name}`"),
            ));
        };
        if actual_hash != expected_hash {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                format!(
                    "module `{mod_name}.olean` BLAKE3 ({actual_hash}) disagrees with pinned expected BLAKE3 ({expected_hash})"
                ),
            ));
        }
    }
    Ok(())
}

/// Read and authenticate an existing `leaf-base-oleans-manifest.json` file fail-closed.
pub fn load_and_verify_leaf_oleans_manifest(
    olean_dir: &Path,
    expected_lean_binary_sha256: &str,
) -> Result<LeafBaseOleansManifest, PccElfError> {
    let manifest_path = olean_dir.join(LEAF_BASE_OLEANS_MANIFEST_FILENAME);
    let meta = fs::symlink_metadata(&manifest_path).map_err(|_| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "missing cryptographic leaf `.olean` manifest {} (refusing bare/unmanifested `.olean` files)",
                manifest_path.display()
            ),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "leaf `.olean` manifest {} must be a regular non-symlink file",
                manifest_path.display()
            ),
        ));
    }
    let raw = fs::read_to_string(&manifest_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "failed reading leaf `.olean` manifest {}: {e}",
                manifest_path.display()
            ),
        )
    })?;
    let manifest: LeafBaseOleansManifest = serde_json::from_str(&raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "malformed leaf `.olean` manifest {}: {e}",
                manifest_path.display()
            ),
        )
    })?;
    let expected_hash = compute_leaf_base_oleans_manifest_blake3(
        &manifest.lean_binary_sha256,
        &manifest.module_sources,
        &manifest.module_oleans,
    );
    if manifest.schema != LEAF_BASE_OLEANS_MANIFEST_SCHEMA
        || manifest.lean_binary_sha256 != expected_lean_binary_sha256
        || manifest.manifest_blake3 != expected_hash
        || manifest.module_sources.len() != manifest.module_oleans.len()
    {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "leaf `.olean` manifest at {} failed lean_binary_sha256/integrity check",
                manifest_path.display()
            ),
        ));
    }
    Ok(manifest)
}

/// Authenticate every module in `leaf.closure_modules()` against `leaf-base-oleans-manifest.json`
/// in `olean_dir` (rejecting bare `.olean`s, symlinks, source drift, or byte tampering with
/// `E_PCC_OLEAN_CACHE_TAMPERED`, and enforcing pinned `.olean` expectations with
/// `E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED`).
pub fn verify_leaf_closure_oleans_manifest(
    olean_dir: &Path,
    proof_dir: &Path,
    leaf: LeafKernel,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
) -> Result<LeafBaseOleansManifest, PccElfError> {
    let manifest = load_and_verify_leaf_oleans_manifest(olean_dir, expected_lean_binary_sha256)?;
    for &mod_name in leaf.closure_modules() {
        let src_path = proof_dir.join(format!("{mod_name}.lean"));
        let src_bytes = fs::read(&src_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("failed reading {}: {e}", src_path.display()),
            )
        })?;
        let expected_src_hash = compute_single_module_source_hash(mod_name, &src_bytes);
        let Some(recorded_src) = manifest.module_sources.get(mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("leaf `.olean` manifest missing source digest for `{mod_name}`"),
            ));
        };
        if recorded_src != &expected_src_hash {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!(
                    "leaf `.olean` manifest source digest mismatch for `{mod_name}` (cached {recorded_src} != current {expected_src_hash})"
                ),
            ));
        }
        let Some(recorded_olean) = manifest.module_oleans.get(mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("leaf `.olean` manifest missing `.olean` digest for `{mod_name}`"),
            ));
        };
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        let meta = fs::symlink_metadata(&olean_path).map_err(|_| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("leaf `.olean` cache missing `{mod_name}.olean` listed in manifest"),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!(
                    "leaf `.olean` {} must be a regular non-symlink file",
                    olean_path.display()
                ),
            ));
        }
        let olean_bytes = fs::read(&olean_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("failed reading `{}`: {e}", olean_path.display()),
            )
        })?;
        let actual_olean_hash = blake3::hash(&olean_bytes).to_hex().to_string();
        if actual_olean_hash != *recorded_olean {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!(
                    "tampered leaf `.olean` `{mod_name}.olean`: manifest expected {recorded_olean}, actual BLAKE3 is {actual_olean_hash}"
                ),
            ));
        }
        check_leaf_pinned_olean_expectations(mod_name, &actual_olean_hash, trust)?;
    }
    Ok(manifest)
}

fn compute_shared_leaf_cache_key(proof_dir: &Path, leaf: LeafKernel) -> Result<String, PccElfError> {
    let mut buf = Vec::new();
    let mut found_all = true;
    for &mod_name in ALL_LEAF_CACHE_MODULES {
        let p = proof_dir.join(format!("{mod_name}.lean"));
        if let Ok(bytes) = fs::read(&p) {
            buf.extend_from_slice(mod_name.as_bytes());
            buf.push(0);
            buf.extend_from_slice(&bytes);
            buf.push(0);
        } else {
            found_all = false;
        }
    }
    if !found_all {
        // Fallback for minimal synthetic proof dirs containing only this leaf's closure.
        return compute_leaf_semantics_blake3(proof_dir, leaf);
    }
    Ok(blake3_domain("noble-pcc-leaf-shared-cache/v1", &buf))
}

fn write_leaf_oleans_manifest_atomic(
    olean_dir: &Path,
    lean_binary_sha256: &str,
    module_sources: BTreeMap<String, String>,
    module_oleans: BTreeMap<String, String>,
) -> Result<(), PccElfError> {
    let manifest_blake3 = compute_leaf_base_oleans_manifest_blake3(
        lean_binary_sha256,
        &module_sources,
        &module_oleans,
    );
    let manifest = LeafBaseOleansManifest {
        schema: LEAF_BASE_OLEANS_MANIFEST_SCHEMA.to_string(),
        lean_binary_sha256: lean_binary_sha256.to_string(),
        module_sources,
        module_oleans,
        manifest_blake3,
    };
    let manifest_json = serde_json::to_string_pretty(&manifest).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing leaf olean manifest: {e}"),
        )
    })?;
    let manifest_path = olean_dir.join(LEAF_BASE_OLEANS_MANIFEST_FILENAME);
    let tmp_manifest = olean_dir.join(format!(
        ".{LEAF_BASE_OLEANS_MANIFEST_FILENAME}.tmp.{}.{}",
        std::process::id(),
        LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&tmp_manifest, format!("{manifest_json}\n")).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing leaf olean manifest tmp: {e}"),
        )
    })?;
    fs::rename(&tmp_manifest, &manifest_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_manifest);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed moving leaf olean manifest into place: {e}"),
        )
    })?;
    Ok(())
}

fn ensure_leaf_closure_oleans(
    proof_dir: &Path,
    leaf: LeafKernel,
    lean_bin: &Path,
    lean_binary_sha256: &str,
    explicit_olean_dir: Option<&Path>,
    sandbox: &LeafSandbox,
    trust: &LeanTrustOptions,
) -> Result<PathBuf, PccElfError> {
    let olean_dir = match explicit_olean_dir {
        Some(p) => {
            fs::create_dir_all(p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating olean dir {}: {e}", p.display()),
                )
            })?;
            p.to_path_buf()
        }
        None => {
            let root = resolve_private_olean_cache_root()?;
            let shared_key = compute_shared_leaf_cache_key(proof_dir, leaf)?;
            let lean_tag = &lean_binary_sha256[..lean_binary_sha256.len().min(12)];
            let dir = root.join(format!("leaf_v1_{}_{lean_tag}", &shared_key[..16]));
            fs::create_dir_all(&dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating private olean cache dir {}: {e}", dir.display()),
                )
            })?;
            set_mode(&dir, 0o700);
            dir
        }
    };

    let manifest_path = olean_dir.join(LEAF_BASE_OLEANS_MANIFEST_FILENAME);
    let has_manifest = fs::symlink_metadata(&manifest_path).is_ok();
    let has_any_existing_olean = leaf
        .closure_modules()
        .iter()
        .any(|m| fs::symlink_metadata(olean_dir.join(format!("{m}.olean"))).is_ok());

    if !has_manifest && has_any_existing_olean {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "refusing bare/unmanifested `.olean` files in {} (missing {LEAF_BASE_OLEANS_MANIFEST_FILENAME})",
                olean_dir.display()
            ),
        ));
    }

    let (mut module_sources, mut module_oleans) = if has_manifest {
        let existing = load_and_verify_leaf_oleans_manifest(&olean_dir, lean_binary_sha256)?;
        (existing.module_sources, existing.module_oleans)
    } else {
        (BTreeMap::new(), BTreeMap::new())
    };

    let mut compiled_any = false;
    for &mod_name in leaf.closure_modules() {
        let src_path = proof_dir.join(format!("{mod_name}.lean"));
        let src_bytes = fs::read(&src_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("failed reading {}: {e}", src_path.display()),
            )
        })?;
        let expected_src_hash = compute_single_module_source_hash(mod_name, &src_bytes);
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));

        if let Some(recorded_olean) = module_oleans.get(mod_name) {
            let recorded_src = module_sources.get(mod_name).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!("leaf `.olean` manifest missing source digest for `{mod_name}`"),
                )
            })?;
            if recorded_src != &expected_src_hash {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!(
                        "cached `{mod_name}.olean` source digest ({recorded_src}) disagrees with `{}` ({expected_src_hash})",
                        src_path.display()
                    ),
                ));
            }
            let meta = fs::symlink_metadata(&olean_path).map_err(|_| {
                PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!("cached `{mod_name}.olean` listed in manifest is missing"),
                )
            })?;
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!(
                        "cached `{}` must be a regular non-symlink file",
                        olean_path.display()
                    ),
                ));
            }
            let olean_bytes = fs::read(&olean_path).map_err(|e| {
                PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!("failed reading cached `{}`: {e}", olean_path.display()),
                )
            })?;
            let actual_hash = blake3::hash(&olean_bytes).to_hex().to_string();
            if actual_hash != *recorded_olean {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!(
                        "tampered cached `{mod_name}.olean`: manifest expected {recorded_olean}, actual BLAKE3 is {actual_hash}"
                    ),
                ));
            }
            check_leaf_pinned_olean_expectations(mod_name, &actual_hash, trust)?;
            continue;
        }

        // Module not yet in manifest: refuse bare pre-existing `.olean` on disk!
        if fs::symlink_metadata(&olean_path).is_ok() {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!(
                    "unmanifested bare `{mod_name}.olean` present in {}",
                    olean_dir.display()
                ),
            ));
        }

        let tmp_olean = olean_dir.join(format!(
            ".{mod_name}.olean.tmp.{}.{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut cmd = Command::new(lean_bin);
        cmd.arg("-R")
            .arg(proof_dir)
            .arg("-o")
            .arg(&tmp_olean)
            .arg(&src_path);
        apply_scrubbed_lean_env_with_paths(
            &mut cmd,
            lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            &[olean_dir.as_path()],
        );
        let out = run_cmd_timeout(
            cmd,
            LEAF_OLEAN_BUILD_TIMEOUT_MS,
            &format!("lean -o {mod_name}.olean"),
        )?;
        if !out.success || out.exit_code != Some(0) {
            let _ = fs::remove_file(&tmp_olean);
            return Err(PccElfError::new(
                "E_PCC_PROOF_LIB_BUILD_FAILED",
                format!(
                    "failed compiling `{mod_name}.lean` into leaf olean cache (exit {:?})",
                    out.exit_code
                ),
            )
            .with_lean_details(
                out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", out.stdout, out.stderr)),
            ));
        }
        let compiled_bytes = fs::read(&tmp_olean).map_err(|e| {
            let _ = fs::remove_file(&tmp_olean);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed reading compiled `{mod_name}.olean`: {e}"),
            )
        })?;
        let actual_hash = blake3::hash(&compiled_bytes).to_hex().to_string();
        if let Err(err) = check_leaf_pinned_olean_expectations(mod_name, &actual_hash, trust) {
            let _ = fs::remove_file(&tmp_olean);
            return Err(err);
        }
        fs::rename(&tmp_olean, &olean_path).map_err(|e| {
            let _ = fs::remove_file(&tmp_olean);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed moving `{mod_name}.olean` into place: {e}"),
            )
        })?;
        module_sources.insert(mod_name.to_string(), expected_src_hash);
        module_oleans.insert(mod_name.to_string(), actual_hash);
        compiled_any = true;
    }

    if compiled_any || !has_manifest {
        write_leaf_oleans_manifest_atomic(
            &olean_dir,
            lean_binary_sha256,
            module_sources,
            module_oleans,
        )?;
    }

    Ok(olean_dir)
}

fn is_pure_kernel_axiom(ax: &str) -> bool {
    matches!(ax, "propext" | "Classical.choice" | "Quot.sound")
}

fn parse_and_validate_pure_kernel_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let prefix_dep = format!("'{theorem_name}' depends on axioms: [");
    let prefix_none = format!("'{theorem_name}' does not depend on any axioms");
    for line in stdout.lines() {
        let t = line.trim();
        if t == prefix_none {
            return Ok(Vec::new());
        }
        if let Some(rest) = t.strip_prefix(&prefix_dep) {
            let Some(inner) = rest.strip_suffix(']') else {
                return Err(PccElfError::new(
                    "E_PCC_AXIOM_AUDIT_FAILED",
                    format!("malformed `#print axioms` line: `{t}`"),
                ));
            };
            let axioms: Vec<String> = inner
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            let forbidden: Vec<String> = axioms
                .iter()
                .filter(|a| !is_pure_kernel_axiom(a))
                .cloned()
                .collect();
            if !forbidden.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_FORBIDDEN_AXIOM",
                    format!(
                        "theorem `{theorem_name}` depends on forbidden axiom(s): [{}]",
                        forbidden.join(", ")
                    ),
                ));
            }
            return Ok(axioms);
        }
    }
    Err(PccElfError::new(
        "E_PCC_AXIOM_AUDIT_FAILED",
        format!("missing `#print axioms` output for `{theorem_name}`"),
    ))
}

fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

/// Audit a `leanexport` NDJSON file requiring EVERY theorem in `required_theorems` to appear
/// as a `thm` declaration and rejecting any axiom outside `["propext", "Classical.choice", "Quot.sound"]`.
pub fn inspect_leaf_export_closure(
    export_path: &Path,
    required_theorems: &[&str],
) -> Result<(String, usize, String, Vec<String>), PccElfError> {
    let raw_bytes = fs::read(export_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("failed reading leanexport output: {e}"),
        )
    })?;
    if raw_bytes.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport produced an empty file",
        ));
    }
    let exported_bytes = raw_bytes.len();
    let export_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
    let mut names: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
    let mut found_theorems: BTreeSet<String> = BTreeSet::new();
    let mut axioms: BTreeSet<String> = BTreeSet::new();
    let mut format_version: Option<String> = None;

    for (line_idx, line_res) in BufReader::new(raw_bytes.as_slice()).lines().enumerate() {
        let line = line_res.map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("NDJSON read error line {}: {e}", line_idx + 1),
            )
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let item: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("malformed NDJSON line {}: {e}", line_idx + 1),
            )
        })?;
        if let Some(ver) = item
            .get("meta")
            .and_then(|m| m.get("format"))
            .and_then(|f| f.get("version"))
            .and_then(|v| v.as_str())
        {
            format_version = Some(ver.to_string());
        }
        if let Some(index) = item.get("in").and_then(|v| v.as_u64()) {
            if let Some(part) = item.get("str").or_else(|| item.get("num")) {
                if let Some(pre_id) = part.get("pre").and_then(|v| v.as_u64()) {
                    if let Some(prefix) = names.get(&pre_id) {
                        if let Some(tail) = part
                            .get("str")
                            .and_then(|v| v.as_str())
                            .map(ToString::to_string)
                            .or_else(|| {
                                part.get("i")
                                    .and_then(|v| v.as_u64())
                                    .map(|n| n.to_string())
                            })
                        {
                            let full = if prefix.is_empty() {
                                tail
                            } else {
                                format!("{prefix}.{tail}")
                            };
                            names.insert(index, full);
                        }
                    }
                }
            }
        }
        for kind in ["axiom", "thm"] {
            if let Some(id) = item
                .get(kind)
                .and_then(|o| o.get("name"))
                .and_then(|v| v.as_u64())
            {
                if let Some(name) = names.get(&id) {
                    if kind == "axiom" {
                        axioms.insert(name.clone());
                    } else {
                        found_theorems.insert(name.clone());
                    }
                }
            }
        }
    }

    let format_version = format_version.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport NDJSON missing meta.format.version",
        )
    })?;
    for &req in required_theorems {
        if !found_theorems.contains(req) {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("export closure omits required theorem `{req}`"),
            ));
        }
    }
    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|a| !is_pure_kernel_axiom(a))
        .cloned()
        .collect();
    if !forbidden.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_FORBIDDEN_AXIOM",
            format!(
                "export closure declares forbidden axiom(s): [{}]",
                forbidden.join(", ")
            ),
        ));
    }
    let ordered: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| axioms.contains(**a))
        .map(|a| (*a).to_string())
        .collect();
    Ok((format_version, exported_bytes, export_blake3, ordered))
}

fn run_leaf_independent_dual_kernel_recheck(
    lean_bin: &Path,
    olean_paths: &[&Path],
    mod_name: &str,
    required_theorems: &[&str],
    sandbox: &LeafSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<LeafIndependentKernelReport, PccElfError> {
    let ind_tools = resolve_and_verify_independent_kernel_tools(lean_bin, trust)?;
    let export_path = sandbox.root.join(format!("{mod_name}.export.ndjson"));

    // Step 1: `leanexport` exporting BOTH root theorems
    let mut exp_cmd = Command::new(&ind_tools.leanexport_bin);
    exp_cmd.arg(mod_name).arg("--");
    for &thm in required_theorems {
        exp_cmd.arg(thm);
    }
    apply_scrubbed_lean_env_with_paths(
        &mut exp_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        olean_paths,
    );
    let exp_out = run_cmd_timeout(exp_cmd, timeout_ms, "leanexport")?;
    if !exp_out.success || exp_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("leanexport failed (exit {:?})", exp_out.exit_code),
        )
        .with_lean_details(
            exp_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", exp_out.stdout, exp_out.stderr)),
        ));
    }
    fs::write(&export_path, exp_out.stdout.as_bytes()).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing export file: {e}"),
        )
    })?;

    let (format_version, exported_bytes, export_blake3, axioms) =
        inspect_leaf_export_closure(&export_path, required_theorems)?;

    // Step 2: `nanoda_bin` (strict 8 MiB stack, unpermitted_axiom_hard_error: true)
    let cfg_path = sandbox.root.join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": LEAF_NANODA_STRICT_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(
        &cfg_path,
        serde_json::to_vec_pretty(&cfg).unwrap_or_default(),
    )
    .map_err(|e| PccElfError::new("E_PCC_TEMP_IO", format!("failed writing nanoda cfg: {e}")))?;

    let mut nan_cmd = Command::new(&ind_tools.nanoda_bin);
    nan_cmd.arg(&cfg_path);
    apply_scrubbed_lean_env_with_paths(
        &mut nan_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[],
    );
    let nan_out = run_cmd_timeout(nan_cmd, timeout_ms, "nanoda_bin (8 MB stack)")?;
    if !nan_out.success || nan_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "nanoda_bin (8 MB stack) rejected leaf export (exit {:?})",
                nan_out.exit_code
            ),
        )
        .with_lean_details(
            nan_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", nan_out.stdout, nan_out.stderr)),
        ));
    }
    let Some(checked) = parse_nanoda_checked_count(&nan_out.stdout) else {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "nanoda_bin succeeded without positive `Checked N declarations with no errors` sentinel",
        )
        .with_lean_details(
            nan_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", nan_out.stdout, nan_out.stderr)),
        ));
    };

    // Step 3: `leanchecker-paranoid --fresh --verbose <mod_name>`
    let mut par_cmd = Command::new(&ind_tools.leanchecker_paranoid_bin);
    par_cmd.arg("--fresh").arg("--verbose").arg(mod_name);
    apply_scrubbed_lean_env_with_paths(
        &mut par_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        olean_paths,
    );
    let par_out = run_cmd_timeout(par_cmd, timeout_ms, "leanchecker-paranoid --fresh")?;
    if !par_out.success || par_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "leanchecker-paranoid --fresh rejected `{mod_name}` (exit {:?})",
                par_out.exit_code
            ),
        )
        .with_lean_details(
            par_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", par_out.stdout, par_out.stderr)),
        ));
    }

    Ok(LeafIndependentKernelReport {
        nanoda_passed: true,
        nanoda_ms: nan_out.elapsed_ms,
        nanoda_declarations_checked: checked,
        nanoda_stack_size_bytes: LEAF_NANODA_STRICT_STACK_BYTES,
        leanchecker_paranoid_passed: true,
        leanchecker_paranoid_ms: par_out.elapsed_ms,
        leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
        leanexport_ms: exp_out.elapsed_ms,
        exported_bytes,
        export_blake3,
        export_format_version: format_version,
        axioms,
        leanexport_sha256: ind_tools.leanexport_sha256,
        nanoda_sha256: ind_tools.nanoda_sha256,
    })
}

// ============================================================================
// Public Entrypoint: `run_verify_leaf_pcc`
// ============================================================================

/// Consumer-owned verifier for `noble-pcc verify-leaf-pcc`.
pub fn run_verify_leaf_pcc(args: &VerifyLeafPccArgs) -> Result<VerifyLeafPccReceipt, PccElfError> {
    // 1. Read ELF64 bytes and extract exact executable bytes from PF_X && !PF_W PT_LOAD.
    let elf_bytes = fs::read(&args.elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_ELF_IO",
            format!("failed reading ELF {}: {e}", args.elf_path.display()),
        )
    })?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();
    let (fn_name, vaddr_start, vaddr_end, extracted_bytes) =
        extract_leaf_bytes_from_elf(&elf_bytes, args.leaf, &args.target)?;
    let text_bytes_hex = bytes_to_hex(&extracted_bytes);
    let text_blake3 = hash_pcc_text_bytes(&extracted_bytes);

    // 2. Verify pinned Lean 4.35 toolchain + full transitive closure BLAKE3 pin.
    let verified_tc = resolve_and_verify_lean_toolchain(&args.lean_bin, &args.trust)?;
    let semantics_blake3 = compute_leaf_semantics_blake3(&args.proof_dir, args.leaf)?;
    let semantics_pinned = verify_leaf_semantics_pin(args.leaf, &semantics_blake3, &args.trust)?;
    let trust_model = compute_leaf_trust_model(
        args.independent_kernel,
        semantics_pinned,
        args.trust.allow_unpinned_semantics,
        args.trust.allow_unpinned_lean,
    );
    let ssa_blake3 = compute_leaf_ssa_blake3(args.leaf, &semantics_blake3);

    // 3. Ensure shared manifested `.olean` cache for the leaf's topological closure.
    let sandbox = LeafSandbox::create(args.leaf.canonical_name())?;
    let base_olean_dir = ensure_leaf_closure_oleans(
        &args.proof_dir,
        args.leaf,
        &verified_tc.lean_bin,
        &verified_tc.lean_binary_sha256,
        args.olean_dir.as_deref(),
        &sandbox,
        &args.trust,
    )?;

    // 4. Generate 100% consumer-owned Lean verification module & compile with pinned Lean 4.35.
    let lean_source = render_leaf_verification_lean(args.leaf, &extracted_bytes);
    let stmt_blake3 = blake3_domain(PCC_LEAF_STMT_DOMAIN, lean_source.as_bytes());
    let mod_name = format!("NoblePccLeaf_{}", args.leaf.canonical_name());
    let lean_file = sandbox.src.join(format!("{mod_name}.lean"));
    let mod_olean = sandbox.out_olean.join(format!("{mod_name}.olean"));
    fs::write(&lean_file, &lean_source).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing consumer leaf Lean module: {e}"),
        )
    })?;
    set_mode(&lean_file, 0o400);

    let olean_paths: Vec<&Path> = vec![base_olean_dir.as_path(), sandbox.out_olean.as_path()];
    let mut lean_cmd = Command::new(&verified_tc.lean_bin);
    lean_cmd
        .arg("-R")
        .arg(&sandbox.src)
        .arg("-o")
        .arg(&mod_olean)
        .arg(&lean_file);
    apply_scrubbed_lean_env_with_paths(
        &mut lean_cmd,
        &verified_tc.lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &olean_paths,
    );
    let lean_out = run_cmd_timeout(lean_cmd, args.timeout_ms, "lean (verify-leaf-pcc)")?;
    set_mode(&lean_file, 0o600);
    if !lean_out.success || lean_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_LEAF_BYTES_MISMATCH",
            format!(
                "pinned Lean 4.35 rejected leaf `{}` byte equality / soundness check (exit {:?})",
                args.leaf.canonical_name(),
                lean_out.exit_code
            ),
        )
        .with_lean_details(
            lean_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", lean_out.stdout, lean_out.stderr)),
        ));
    }

    // 5. Dynamically parse `#print axioms` on BOTH the leaf theorem AND `emittedBytes_eq_proved`.
    let thm_axioms =
        parse_and_validate_pure_kernel_axioms(&lean_out.stdout, args.leaf.lean_theorem_ident())?;
    let eq_axioms =
        parse_and_validate_pure_kernel_axioms(&lean_out.stdout, "emittedBytes_eq_proved")?;
    let mut axiom_set: BTreeSet<String> = BTreeSet::new();
    for a in thm_axioms.into_iter().chain(eq_axioms) {
        axiom_set.insert(a);
    }
    let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| axiom_set.contains(**a))
        .map(|a| (*a).to_string())
        .collect();

    // 6. Optional independent dual-kernel replay (`leanexport` -> strict 8 MiB `nanoda_bin`
    //    AND `leanchecker-paranoid --fresh`) on BOTH roots!
    let independent_kernel_recheck = if args.independent_kernel {
        let ind_timeout = args.timeout_ms.max(DEFAULT_LEAF_INDEPENDENT_KERNEL_TIMEOUT_MS);
        let required_roots = [args.leaf.lean_theorem_ident(), "emittedBytes_eq_proved"];
        Some(run_leaf_independent_dual_kernel_recheck(
            &verified_tc.lean_bin,
            &olean_paths,
            &mod_name,
            &required_roots,
            &sandbox,
            ind_timeout,
            &args.trust,
        )?)
    } else {
        None
    };

    let receipt = VerifyLeafPccReceipt {
        schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
        status: "verified".to_string(),
        verified: true,
        trust_model,
        leaf_name: args.leaf.canonical_name().to_string(),
        fn_name,
        elf_path: args.elf_path.display().to_string(),
        elf_blake3,
        vaddr_start,
        vaddr_end,
        text_size_bytes: extracted_bytes.len(),
        text_bytes_hex,
        text_blake3,
        ssa_blake3,
        stmt_blake3,
        semantics_blake3,
        lean_binary_sha256: verified_tc.lean_binary_sha256,
        lean_ms: lean_out.elapsed_ms,
        axioms,
        static_stack_bound_bytes: args.leaf.static_stack_bound_bytes(),
        independent_kernel_recheck,
    };

    if let Some(ref out_path) = args.out_path {
        let json = serde_json::to_string_pretty(&receipt).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_IO",
                format!("failed serializing leaf PCC receipt: {e}"),
            )
        })?;
        fs::write(out_path, format!("{json}\n")).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_IO",
                format!(
                    "failed writing leaf PCC receipt {}: {e}",
                    out_path.display()
                ),
            )
        })?;
    }

    Ok(receipt)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_minimal_exec_elf(vaddr: u64, payload: &[u8], flags: u32) -> Vec<u8> {
        let phoff = 64u64;
        let phentsize = 56u16;
        let phnum = 1u16;
        let payload_off = 0x1000usize;
        let mut buf = vec![0u8; payload_off + payload.len()];
        buf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
        buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[24..32].copy_from_slice(&vaddr.to_le_bytes());
        buf[32..40].copy_from_slice(&phoff.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
        buf[56..58].copy_from_slice(&phnum.to_le_bytes());

        let base = phoff as usize;
        buf[base..base + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[base + 4..base + 8].copy_from_slice(&flags.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&(payload_off as u64).to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&vaddr.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&vaddr.to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        buf[base + 40..base + 48].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        buf[base + 48..base + 56].copy_from_slice(&0x1000u64.to_le_bytes());

        buf[payload_off..payload_off + payload.len()].copy_from_slice(payload);
        buf
    }

    #[test]
    fn all_six_leaf_closure_pins_match_head() {
        let proof_dir =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
        for &leaf in LeafKernel::ALL {
            let actual = compute_leaf_semantics_blake3(&proof_dir, leaf).expect("compute closure");
            assert_eq!(
                actual,
                leaf.pinned_semantics_blake3(),
                "compiled-in transitive closure pin mismatch for leaf `{}`",
                leaf.canonical_name()
            );
            assert!(is_pinned_leaf_semantics(leaf.canonical_name(), &actual));
        }
        assert!(!is_pinned_leaf_semantics(
            "fnv1a_hash_u8",
            PINNED_LEAF_CLOSURE_RFC1071_CKSUM_U8
        ));
        assert!(!is_pinned_leaf_semantics(
            "unknown_leaf",
            PINNED_LEAF_CLOSURE_FNV1A_HASH_U8
        ));
    }

    #[test]
    fn leaf_vaddr_extraction_enforces_wx_and_bounds() {
        let bytes = vec![0x90u8; 64];
        let elf_rx = build_minimal_exec_elf(0x10_0000, &bytes, 4 | PF_X);
        let (name, vs, ve, out) = extract_leaf_bytes_from_elf(
            &elf_rx,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0008),
        )
        .expect("extract fnv1a_hash_u8 bytes");
        assert_eq!(name, "fnv1a_hash_u8");
        assert_eq!(vs, 0x10_0008);
        assert_eq!(ve, 0x10_0008 + 47);
        assert_eq!(out.len(), 47);

        // Outside PF_X -> E_PCC_RANGE_OUTSIDE_PF_X
        let err_oob = extract_leaf_bytes_from_elf(
            &elf_rx,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0030),
        )
        .expect_err("out-of-bounds range must fail closed");
        assert_eq!(err_oob.code, "E_PCC_RANGE_OUTSIDE_PF_X");

        // W+X segment -> E_PCC_WX_SEGMENT
        let elf_wx = build_minimal_exec_elf(0x10_0000, &bytes, 4 | PF_W | PF_X);
        let err_wx = extract_leaf_bytes_from_elf(
            &elf_wx,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0000),
        )
        .expect_err("W+X segment must fail closed");
        assert_eq!(err_wx.code, "E_PCC_WX_SEGMENT");

        assert_eq!(parse_vaddr_dec_or_hex("0x100040").unwrap(), 0x10_0040);
        assert_eq!(parse_vaddr_dec_or_hex("1048640").unwrap(), 0x10_0040);
        assert_eq!(
            LeafKernel::parse_cli("bogus").unwrap_err().code,
            "E_PCC_LEAF_UNKNOWN"
        );
    }

    #[test]
    fn leaf_semantics_pin_and_trust_model_fail_closed() {
        let leaf = LeafKernel::Fnv1aHashU8;
        let good = leaf.pinned_semantics_blake3();
        assert!(verify_leaf_semantics_pin(leaf, good, &LeanTrustOptions::default()).unwrap());
        let bad = blake3::hash(b"tampered-closure").to_hex().to_string();
        assert_eq!(
            verify_leaf_semantics_pin(leaf, &bad, &LeanTrustOptions::default())
                .unwrap_err()
                .code,
            "E_PCC_SEMANTICS_PIN_MISMATCH"
        );
        let unpinned_trust = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        assert!(!verify_leaf_semantics_pin(leaf, &bad, &unpinned_trust).unwrap());
        assert_eq!(
            compute_leaf_trust_model(true, false, true, false),
            "unpinned-dev"
        );
        assert_eq!(
            compute_leaf_trust_model(true, true, false, false),
            "lean4.35+nanoda-8MB+leanchecker-paranoid"
        );
        assert_eq!(
            compute_leaf_trust_model(false, true, false, false),
            "lean4.35-only"
        );
    }

    #[test]
    fn leaf_olean_manifest_rejects_bare_tampered_and_unpinned_oleans() {
        let tmp = std::env::temp_dir().join(format!(
            "noble_leaf_manifest_test_{}_{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let proof_dir = tmp.join("proofs");
        let olean_dir = tmp.join("oleans");
        fs::create_dir_all(&proof_dir).unwrap();
        fs::create_dir_all(&olean_dir).unwrap();

        let lean_sha = blake3::hash(b"pinned-lean-sha").to_hex().to_string();
        let leaf = LeafKernel::Fnv1aHashU8;
        let mut mod_sources = BTreeMap::new();
        let mut mod_oleans = BTreeMap::new();
        for &m in leaf.closure_modules() {
            let src = format!("-- dummy {m}\n");
            fs::write(proof_dir.join(format!("{m}.lean")), &src).unwrap();
            let olean_bytes = format!("OLEAN_BYTES_{m}").into_bytes();
            fs::write(olean_dir.join(format!("{m}.olean")), &olean_bytes).unwrap();
            mod_sources.insert(
                m.to_string(),
                compute_single_module_source_hash(m, src.as_bytes()),
            );
            mod_oleans.insert(
                m.to_string(),
                blake3::hash(&olean_bytes).to_hex().to_string(),
            );
        }

        // Bare .oleans without manifest -> E_PCC_OLEAN_CACHE_TAMPERED
        assert_eq!(
            verify_leaf_closure_oleans_manifest(
                &olean_dir,
                &proof_dir,
                leaf,
                &lean_sha,
                &LeanTrustOptions::default(),
            )
            .unwrap_err()
            .code,
            "E_PCC_OLEAN_CACHE_TAMPERED"
        );

        // Write valid manifest -> passes!
        write_leaf_oleans_manifest_atomic(
            &olean_dir,
            &lean_sha,
            mod_sources.clone(),
            mod_oleans.clone(),
        )
        .unwrap();
        verify_leaf_closure_oleans_manifest(
            &olean_dir,
            &proof_dir,
            leaf,
            &lean_sha,
            &LeanTrustOptions::default(),
        )
        .unwrap();

        // --require-pinned-oleans without pins -> E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED
        let req_pin_trust = LeanTrustOptions {
            require_pinned_oleans: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            verify_leaf_closure_oleans_manifest(
                &olean_dir,
                &proof_dir,
                leaf,
                &lean_sha,
                &req_pin_trust,
            )
            .unwrap_err()
            .code,
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED"
        );

        // Tamper 1 byte in X86_64Fnv1aSem.olean -> E_PCC_OLEAN_CACHE_TAMPERED
        fs::write(olean_dir.join("X86_64Fnv1aSem.olean"), b"TAMPERED").unwrap();
        assert_eq!(
            verify_leaf_closure_oleans_manifest(
                &olean_dir,
                &proof_dir,
                leaf,
                &lean_sha,
                &LeanTrustOptions::default(),
            )
            .unwrap_err()
            .code,
            "E_PCC_OLEAN_CACHE_TAMPERED"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn leaf_export_closure_requires_both_roots_and_pure_axioms() {
        let tmp = std::env::temp_dir().join(format!(
            "noble_leaf_ndjson_test_{}_{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp).unwrap();
        let good = tmp.join("good.ndjson");
        fs::write(
            &good,
            concat!(
                "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
                "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"X86_64Fnv1aSem\"}}\n",
                "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"fnv1a_hash_u8_unbounded_refines\"}}\n",
                "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"emittedBytes_eq_proved\"}}\n",
                "{\"axiom\":{\"name\":1}}\n",
                "{\"thm\":{\"name\":3}}\n",
                "{\"thm\":{\"name\":4}}\n",
            ),
        )
        .unwrap();
        let (ver, _, _, axs) = inspect_leaf_export_closure(
            &good,
            &[
                "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
                "emittedBytes_eq_proved",
            ],
        )
        .unwrap();
        assert_eq!(ver, "3.1.0");
        assert_eq!(axs, vec!["propext".to_string()]);

        // Missing second root -> E_PCC_INDEPENDENT_KERNEL_FAILED
        assert_eq!(
            inspect_leaf_export_closure(
                &good,
                &[
                    "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
                    "missing_root",
                ],
            )
            .unwrap_err()
            .code,
            "E_PCC_INDEPENDENT_KERNEL_FAILED"
        );

        let _ = fs::remove_dir_all(&tmp);
    }
}
