#![forbid(unsafe_code)]
//! Consumer-Owned Leaf-Kernel Proof-Carrying ELF Verifier (`noble-pcc verify-leaf-pcc`).
//!
//! Directly verifies any of the 8 proved standalone PIC leaf kernels (6 HW-56 + 2 NSSA-3B VirtIO TX) against the
//! **final executable ELF64** (static PVH unikernel `ET_EXEC` via `--vaddr <HEX_OR_DEC>`,
//! enforcing zero `PT_DYNAMIC`/`PT_INTERP`/relocation sections and `p_paddr == p_vaddr` even when
//! completely stripped `e_shoff == 0`, OR a standalone `.so` via `--symbol <SYM>`):
//!
//! 1. `resp_index_lf_avx512` (191 B, `X86_64RespIndexSem`)
//! 2. `fnv1a_hash_u8` (47 B, `X86_64Fnv1aSem`)
//! 3. `bytes_eq_avx512` (134 B, `X86_64MemEqSem`)
//! 4. `rfc1071_cksum_u8` (215 B, `X86_64CksumSem`)
//! 5. `virtio_rx_consume_validate` (119 B, `X86_64VirtioDmaSem`)
//! 6. `virtio_rx_recycle_avail` (84 B, `X86_64VirtioDmaSem`)
//! 7. `virtio_tx_reclaim_used` (96 B, `X86_64VirtioTxSem`)
//! 8. `virtio_tx_submit_avail` (84 B, `X86_64VirtioTxSem`)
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

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
#[cfg(unix)]
use std::os::unix::fs::{
    DirBuilderExt as _, MetadataExt as _, OpenOptionsExt as _, PermissionsExt as _,
};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use crate::release::check::{
    classify_trust_model, is_release_pinned_trust, BoundObligation, DevDiagnostic, ReleaseChecker,
};
use crate::release::custody::{
    ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin, RELEASE_TRUST_MODEL,
};
use crate::release::receipt::ReleaseReceipt;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use noble_pcc_core::elf64_loader::{
    read_u16_le as core_read_u16_le, read_u32_le as core_read_u32_le,
    read_u64_le as core_read_u64_le,
    validate_pvh_physical_placement as core_validate_pvh_physical_placement, ElfCoreError,
    PtLoadEntry,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    canonical_store_lock_path, hex_to_bytes, parse_strict_json_object,
    validate_strict_json_object_rows, Blake3Hex, StrictJsonError, BYTES_EQ_TEXT_HEX,
    FNV1A_TEXT_HEX, RESP_INDEX_LF_TEXT_HEX, RFC1071_CKSUM_TEXT_HEX,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes, PccElfError};

use crate::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, emit_lean_byte_list,
    extract_elf_symbol_text_with_max_bytes, resolve_and_verify_independent_kernel_tools,
    resolve_and_verify_lean_toolchain, resolve_private_olean_cache_root, LeanTrustOptions,
    MAX_PCC_TEXT_BYTES,
};
use crate::pcc_linked::VerifiedOleanBytes;
use crate::pcc_report::{parse_elf64_loader_view, ExecSegmentRange};

/// Schema tag for `verify-leaf-pcc` verification receipts.
pub const PCC_LEAF_RECEIPT_SCHEMA: &str = "noble-pcc-leaf-verify/v1";

/// Schema tag for hash-pinned canonical leaf provenance manifests (`R35 P1-2`).
pub const PCC_LEAF_MANIFEST_SCHEMA: &str = "noble-pcc-leaf-manifest/v1";

/// Extraction mode recorded when `verify-leaf-pcc` extracts bytes via static PVH `--vaddr`.
pub const LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR: &str = "static_pvh_vaddr";

/// Extraction mode recorded when `verify-leaf-pcc` extracts bytes via dynamic `--symbol`.
pub const LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL: &str = "dynamic_symbol";

/// Canonical proved 119-byte standalone PIC x86_64 machine code for `virtio_rx_consume_validate`
/// (`X86_64VirtioDmaSem.virtioRxConsumeValidateBytes`).
pub const VIRTIO_RX_CONSUME_VALIDATE_TEXT_HEX: &str = "0fb74702440fb7024439c0744f0faee84589c14181e1ff000000468b54cf04468b5ccf084181fa000100007332420fb6041683f80175304939cb7f3342c604160041ffc04181e0ffff00004c89024c8952084c895a10b801000000c331c0c348c7c0ffffffffc348c7c0feffffffc348c7c0fdffffffc3";

/// Canonical proved 84-byte standalone PIC x86_64 machine code for `virtio_rx_recycle_avail`
/// (`X86_64VirtioDmaSem.virtioRxRecycleAvailBytes`).
pub const VIRTIO_RX_RECYCLE_AVAIL_TEXT_HEX: &str = "4881f900010000733b0fb6040e85c0753bc6040e01440fb7024589c14181e1ff0000006642894c4f040faef841ffc04181e0ffff000066448947024c8902b801000000c348c7c0ffffffffc348c7c0feffffffc3";

/// Canonical proved 96-byte standalone PIC x86_64 machine code for `virtio_tx_reclaim_used`
/// (`X86_64VirtioTxSem.virtioTxReclaimUsedBytes`).
pub const VIRTIO_TX_RECLAIM_USED_TEXT_HEX: &str = "0fb74702440fb7024439c074400faee84589c14181e1ff000000468b54cf044181fa000100007328420fb6041683f801752642c604160041ffc04181e0ffff00004c89024c8911b801000000c331c0c348c7c0ffffffffc348c7c0feffffffc3";

/// Canonical proved 84-byte standalone PIC x86_64 machine code for `virtio_tx_submit_avail`
/// (`X86_64VirtioTxSem.virtioTxSubmitAvailBytes`).
pub const VIRTIO_TX_SUBMIT_AVAIL_TEXT_HEX: &str = "4881f900010000733b0fb6040e85c0753bc6040e01440fb7024589c14181e1ff0000006642894c4f040faef841ffc04181e0ffff000066448947024c8902b801000000c348c7c0ffffffffc348c7c0feffffffc3";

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

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_EXEC: u16 = 2;
const EM_X86_64: u16 = 62;
const ELF64_EHDR_SIZE: usize = 64;
const ELF64_PHDR_SIZE: usize = 56;
const ELF64_SHDR_MIN_SIZE: usize = 64;
const PN_XNUM: u16 = 0xffff;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
const SHT_REL: u32 = 9;
const SHT_RELR: u32 = 19;
const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;

/// Compiled-in full transitive closure BLAKE3 pin for `resp_index_lf_avx512`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64Avx2Sem`, `X86_64RespIndexSem`).
pub const PINNED_LEAF_CLOSURE_RESP_INDEX_LF_AVX512: &str =
    "8da60f6fd5be08cd9bdce8e900571855685c60b4d042d34a7c178d98a2e4bf84";

/// Compiled-in full transitive closure BLAKE3 pin for `fnv1a_hash_u8`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64Fnv1aSem`).
pub const PINNED_LEAF_CLOSURE_FNV1A_HASH_U8: &str =
    "1b85418164b59f18ae09956892a461adf59a520bcbae0800111e56ba147857fa";

/// Compiled-in full transitive closure BLAKE3 pin for `bytes_eq_avx512`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64Avx2Sem`, `X86_64MemEqSem`).
pub const PINNED_LEAF_CLOSURE_BYTES_EQ_AVX512: &str =
    "7d0dcc94a89148c331dd1e44c274ef22180f92a482d81771b4493df9b619818c";

/// Compiled-in full transitive closure BLAKE3 pin for `rfc1071_cksum_u8`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64CksumSem`).
pub const PINNED_LEAF_CLOSURE_RFC1071_CKSUM_U8: &str =
    "9fbc26101b05af210acd451532248d15b31a5ae8f20d30f09b9aed59a8aa2e47";

/// Compiled-in full transitive closure BLAKE3 pin for `virtio_rx_consume_validate`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64VirtioDmaSem`).
pub const PINNED_LEAF_CLOSURE_VIRTIO_RX_CONSUME_VALIDATE: &str =
    "a202ff755b970408a7b7f4132eec4bc50fb30a9b3eae21c05f72bdc18ca82611";

/// Compiled-in full transitive closure BLAKE3 pin for `virtio_rx_recycle_avail`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64VirtioDmaSem`).
pub const PINNED_LEAF_CLOSURE_VIRTIO_RX_RECYCLE_AVAIL: &str =
    "a202ff755b970408a7b7f4132eec4bc50fb30a9b3eae21c05f72bdc18ca82611";

/// Compiled-in full transitive closure BLAKE3 pin for `virtio_tx_reclaim_used`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64VirtioDmaSem`, `X86_64VirtioTxSem`).
pub const PINNED_LEAF_CLOSURE_VIRTIO_TX_RECLAIM_USED: &str =
    "b69a1001592375222fa97c32d475f82da983ac3831a01a7330166917f24aeab4";

/// Compiled-in full transitive closure BLAKE3 pin for `virtio_tx_submit_avail`
/// (`NobleMemSem`, `X86_64MemSem`, `X86_64LoopInv`, `X86_64VirtioDmaSem`, `X86_64VirtioTxSem`).
pub const PINNED_LEAF_CLOSURE_VIRTIO_TX_SUBMIT_AVAIL: &str =
    "b69a1001592375222fa97c32d475f82da983ac3831a01a7330166917f24aeab4";

/// Union of all 10 Lean modules appearing across the 8 proved leaf closures.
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
    "X86_64VirtioTxSem",
];

static LEAF_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Consumer-owned selector for the 8 proved standalone PIC leaf kernels (6 HW-56 + 2 NSSA-3B VirtIO TX).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LeafKernel {
    RespIndexLfAvx512,
    Fnv1aHashU8,
    BytesEqAvx512,
    Rfc1071CksumU8,
    VirtioRxConsumeValidate,
    VirtioRxRecycleAvail,
    VirtioTxReclaimUsed,
    VirtioTxSubmitAvail,
}

impl LeafKernel {
    pub const ALL: &'static [Self] = &[
        Self::RespIndexLfAvx512,
        Self::Fnv1aHashU8,
        Self::BytesEqAvx512,
        Self::Rfc1071CksumU8,
        Self::VirtioRxConsumeValidate,
        Self::VirtioRxRecycleAvail,
        Self::VirtioTxReclaimUsed,
        Self::VirtioTxSubmitAvail,
    ];

    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "resp_index_lf_avx512" => Ok(Self::RespIndexLfAvx512),
            "fnv1a_hash_u8" => Ok(Self::Fnv1aHashU8),
            "bytes_eq_avx512" => Ok(Self::BytesEqAvx512),
            "rfc1071_cksum_u8" => Ok(Self::Rfc1071CksumU8),
            "virtio_rx_consume_validate" => Ok(Self::VirtioRxConsumeValidate),
            "virtio_rx_recycle_avail" => Ok(Self::VirtioRxRecycleAvail),
            "virtio_tx_reclaim_used" => Ok(Self::VirtioTxReclaimUsed),
            "virtio_tx_submit_avail" => Ok(Self::VirtioTxSubmitAvail),
            other => Err(PccElfError::new(
                "E_PCC_LEAF_UNKNOWN",
                format!(
                    "unknown --leaf `{other}` (expected one of: resp_index_lf_avx512, fnv1a_hash_u8, bytes_eq_avx512, rfc1071_cksum_u8, virtio_rx_consume_validate, virtio_rx_recycle_avail, virtio_tx_reclaim_used, virtio_tx_submit_avail)"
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
            Self::VirtioTxReclaimUsed => "virtio_tx_reclaim_used",
            Self::VirtioTxSubmitAvail => "virtio_tx_submit_avail",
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
            Self::VirtioTxReclaimUsed => 96,
            Self::VirtioTxSubmitAvail => 84,
        }
    }

    pub const fn lean_module(self) -> &'static str {
        match self {
            Self::RespIndexLfAvx512 => "X86_64RespIndexSem",
            Self::Fnv1aHashU8 => "X86_64Fnv1aSem",
            Self::BytesEqAvx512 => "X86_64MemEqSem",
            Self::Rfc1071CksumU8 => "X86_64CksumSem",
            Self::VirtioRxConsumeValidate | Self::VirtioRxRecycleAvail => "X86_64VirtioDmaSem",
            Self::VirtioTxReclaimUsed | Self::VirtioTxSubmitAvail => "X86_64VirtioTxSem",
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
            Self::VirtioTxReclaimUsed => "X86_64VirtioTxSem.virtioTxReclaimUsedBytes",
            Self::VirtioTxSubmitAvail => "X86_64VirtioTxSem.virtioTxSubmitAvailBytes",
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
            Self::VirtioTxReclaimUsed => "X86_64VirtioTxSem.virtio_tx_reclaim_used_sound",
            Self::VirtioTxSubmitAvail => "X86_64VirtioTxSem.virtio_tx_submit_avail_sound",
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
            Self::VirtioTxReclaimUsed | Self::VirtioTxSubmitAvail => &[
                "NobleMemSem",
                "X86_64MemSem",
                "X86_64LoopInv",
                "X86_64VirtioDmaSem",
                "X86_64VirtioTxSem",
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
            Self::VirtioTxReclaimUsed => PINNED_LEAF_CLOSURE_VIRTIO_TX_RECLAIM_USED,
            Self::VirtioTxSubmitAvail => PINNED_LEAF_CLOSURE_VIRTIO_TX_SUBMIT_AVAIL,
        }
    }

    /// Static stack usage (bytes) for each standalone PIC leaf (zero stack frame, leaf-only).
    pub const fn static_stack_bound_bytes(self) -> u64 {
        0
    }
}

/// Single-source-of-truth canonical proved machine-code hex bytes for ALL 8 proved leaf kernels.
///
/// Exhaustive match over `LeafKernel` so adding any new leaf variant forces explicit handling.
pub const fn canonical_leaf_text_hex(leaf: LeafKernel) -> &'static str {
    match leaf {
        LeafKernel::Fnv1aHashU8 => FNV1A_TEXT_HEX,
        LeafKernel::BytesEqAvx512 => BYTES_EQ_TEXT_HEX,
        LeafKernel::Rfc1071CksumU8 => RFC1071_CKSUM_TEXT_HEX,
        LeafKernel::RespIndexLfAvx512 => RESP_INDEX_LF_TEXT_HEX,
        LeafKernel::VirtioRxConsumeValidate => VIRTIO_RX_CONSUME_VALIDATE_TEXT_HEX,
        LeafKernel::VirtioRxRecycleAvail => VIRTIO_RX_RECYCLE_AVAIL_TEXT_HEX,
        LeafKernel::VirtioTxReclaimUsed => VIRTIO_TX_RECLAIM_USED_TEXT_HEX,
        LeafKernel::VirtioTxSubmitAvail => VIRTIO_TX_SUBMIT_AVAIL_TEXT_HEX,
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
    /// Optional verifier-owned canonical leaf provenance manifest path
    /// (`--write-leaf-manifest <PATH>`, `R35 P1-2`). MUST be paired with
    /// `expected_leaf_manifest_blake3` (`absent|<64-hex>`).
    pub write_leaf_manifest: Option<PathBuf>,
    /// Required predecessor pin (`absent|<64-hex>`) when `write_leaf_manifest` is set (`R35 P1-2`).
    pub expected_leaf_manifest_blake3: Option<String>,
    pub independent_kernel: bool,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Parsed predecessor pin (`absent` or 64-hex lowercase BLAKE3) for locked verifier-owned
/// manifest publication (`R35 P1-1`, `R35 P1-2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExpectedManifestPin {
    /// Destination manifest MUST NOT exist yet on disk.
    Absent,
    /// Destination manifest MUST exist on disk and match this exact raw BLAKE3 digest.
    Digest(Blake3Hex),
}

/// Parse an `absent|<64-hex>` predecessor manifest pin fail-closed.
pub fn parse_expected_manifest_pin(
    raw: &str,
    flag_name: &str,
    mismatch_code: &'static str,
) -> Result<ExpectedManifestPin, PccElfError> {
    let trimmed = raw.trim();
    if trimmed.eq_ignore_ascii_case("absent") {
        return Ok(ExpectedManifestPin::Absent);
    }
    let lower = trimmed.to_ascii_lowercase();
    Blake3Hex::parse(&lower)
        .map(ExpectedManifestPin::Digest)
        .map_err(|_| {
            PccElfError::new(
                mismatch_code,
                format!("invalid {flag_name} `{raw}` (expected `absent` or 64-hex BLAKE3 digest)"),
            )
        })
}

/// Exclusive RAII lockfile guard serializing verifier-owned manifest mutations (`R35 P1-1`, `R35 P1-2`).
///
/// Acquired via exclusive `OpenOptions::create_new(true)` on `<dest_file_name>.noble-store.lock`
/// inside the canonical destination directory (same lockfile mechanism as `StoreWorldStoreLock`)
/// and released unconditionally on `Drop`.
#[derive(Debug)]
pub(crate) struct ManifestFileLock {
    canon_path: PathBuf,
    lock_path: PathBuf,
}

impl ManifestFileLock {
    pub(crate) fn canon_path(&self) -> &Path {
        &self.canon_path
    }

    pub(crate) fn acquire(
        dest_path: &Path,
        max_attempts: usize,
        backoff: Duration,
    ) -> Result<Self, PccElfError> {
        let (canon_path, lock_path) = canonical_store_lock_path(dest_path)
            .map_err(|e| PccElfError::new("E_PCC_TEMP_IO", e.message))?;
        let pid = std::process::id();
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        for attempt in 0..max_attempts {
            match OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&lock_path)
            {
                Ok(mut f) => {
                    let _ = writeln!(f, "pid={pid} ts_ns={nanos}");
                    let _ = f.sync_all();
                    return Ok(Self {
                        canon_path,
                        lock_path,
                    });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    if attempt + 1 < max_attempts {
                        thread::sleep(backoff);
                    }
                }
                Err(e) => {
                    return Err(PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed acquiring manifest lock {}: {e}", lock_path.display()),
                    ));
                }
            }
        }
        Err(PccElfError::new(
            "E_PCC_MANIFEST_LOCK_BUSY",
            format!(
                "manifest lock {} remained busy after {max_attempts} attempts",
                lock_path.display()
            ),
        ))
    }
}

impl Drop for ManifestFileLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.lock_path);
    }
}

/// One hash-pinned canonical leaf provenance entry (`R35 P1-2`).
///
/// Binds a canonical HW-56 proved leaf (`leaf_name`), its consumer-recomputed Lean statement
/// digest (`stmt_blake3`), its compiled-in semantics closure digest (`semantics_blake3`), and its
/// verified dual-kernel provenance (`independent_kernel_verified`, `export_blake3`).
///
/// Note: `export_blake3` intentionally has NO `skip_serializing_if` and NO `#[serde(default)]`,
/// enforcing explicit JSON key presence (`"export_blake3": null` when
/// `independent_kernel_verified=false`) and exact invariant
/// `independent_kernel_verified == export_blake3.is_some()`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedLeafProvenanceEntry {
    pub leaf_name: String,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub independent_kernel_verified: bool,
    pub export_blake3: Option<String>,
}

/// On-disk JSON container for hash-pinned canonical leaf provenance manifests (`R35 P1-2`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedLeafProvenanceManifestFile {
    pub schema: String,
    pub entries: Vec<PinnedLeafProvenanceEntry>,
}

/// Validate a single [`PinnedLeafProvenanceEntry`] fail-closed (`R35 P1-2`).
pub fn validate_leaf_provenance_entry(
    entry: &PinnedLeafProvenanceEntry,
) -> Result<LeafKernel, PccElfError> {
    let PinnedLeafProvenanceEntry {
        leaf_name,
        stmt_blake3,
        semantics_blake3,
        independent_kernel_verified,
        export_blake3,
    } = entry;

    let leaf = LeafKernel::parse_cli(leaf_name)
        .ok()
        .filter(|l| l.canonical_name() == leaf_name)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                format!("leaf provenance manifest entry has invalid leaf_name `{leaf_name}`"),
            )
        })?;
    if semantics_blake3 != leaf.pinned_semantics_blake3() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
            format!(
                "leaf provenance manifest entry `{leaf_name}` semantics_blake3 `{semantics_blake3}` disagrees with pinned `{}`",
                leaf.pinned_semantics_blake3()
            ),
        ));
    }
    let canonical_bytes = hex_to_bytes(canonical_leaf_text_hex(leaf)).map_err(|e| {
        PccElfError::new(
            "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
            format!("internal canonical leaf hex decode error for `{leaf_name}`: {e}"),
        )
    })?;
    let canonical_stmt =
        compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, &canonical_bytes));
    if stmt_blake3 != &canonical_stmt {
        return Err(PccElfError::new(
            "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
            format!(
                "leaf provenance manifest entry `{leaf_name}` stmt_blake3 `{stmt_blake3}` disagrees with canonical `{canonical_stmt}`"
            ),
        ));
    }
    if *independent_kernel_verified != export_blake3.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
            format!(
                "leaf provenance manifest entry `{leaf_name}` violates provenance invariant: independent_kernel_verified ({independent_kernel_verified}) != export_blake3.is_some() ({})",
                export_blake3.is_some()
            ),
        ));
    }
    if let Some(exp) = export_blake3 {
        Blake3Hex::parse(exp).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                format!(
                    "leaf provenance manifest entry `{leaf_name}` has invalid export_blake3 `{exp}` (expected 64-hex lowercase BLAKE3)"
                ),
            )
        })?;
    }
    Ok(leaf)
}

/// Linux `MAXSYMLINKS` symlink traversal ceiling enforced fail-closed during strict POSIX
/// output-path resolution (`R37-P2-1`).
const MAX_OUTPUT_PATH_SYMLINK_HOPS: usize = 40;

/// Verified output destination resolved in strict POSIX filesystem order (`R37-P2-1`).
///
/// Private fields make it a compile error to construct a `ResolvedOutputPath` without passing
/// through [`resolve_output_path_strict`]. Both manifest publication and receipt `fs::write` bind
/// directly to this verified path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ResolvedOutputPath {
    path: PathBuf,
    dev_ino: Option<(u64, u64)>,
}

impl ResolvedOutputPath {
    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    pub(crate) fn aliases(&self, other: &Self) -> bool {
        if self.path == other.path {
            return true;
        }
        match (self.dev_ino, other.dev_ino) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        }
    }
}

enum PathStep {
    RootDir,
    Prefix(OsString),
    CurDir,
    ParentDir,
    Normal(OsString),
    RequireDir,
}

/// Returns `true` when raw path bytes carry POSIX terminal directory semantics
/// (trailing `/`, `/.`, `/..`, or bare `.` / `..`), which `Path::components()` would
/// otherwise silently strip (`R37-P2-1`).
fn has_terminal_dir_semantics(path: &Path) -> bool {
    let bytes = path.as_os_str().as_encoded_bytes();
    bytes.ends_with(b"/")
        || bytes.ends_with(b"/.")
        || bytes.ends_with(b"/..")
        || bytes == b"."
        || bytes == b".."
}

fn push_path_steps_front(queue: &mut VecDeque<PathStep>, path: &Path) {
    let steps: Vec<PathStep> = path
        .components()
        .map(|comp| match comp {
            Component::RootDir => PathStep::RootDir,
            Component::Prefix(prefix) => PathStep::Prefix(prefix.as_os_str().to_os_string()),
            Component::CurDir => PathStep::CurDir,
            Component::ParentDir => PathStep::ParentDir,
            Component::Normal(seg) => PathStep::Normal(seg.to_os_string()),
        })
        .collect();
    for step in steps.into_iter().rev() {
        queue.push_front(step);
    }
}

/// Strict POSIX filesystem-order output-path resolver (`R37-P2-1`):
/// - Starts from `/` (absolute) or canonicalized `current_dir` (relative).
/// - Preserves raw terminal directory semantics (rejecting paths or terminal symlink targets
///   ending with `/`, `/.`, `/..`, or equal to `.` / `..`, and enforcing `is_dir()` when an
///   intermediate symlink target carries directory semantics).
/// - Processes components strictly left-to-right so `..` ALWAYS pops from the ALREADY
///   symlink-resolved path (NEVER collapsing `..` lexically before preceding symlinks!).
/// - Expands every symlink hop (including dangling final symlinks and relative symlink targets
///   containing `..` or further symlinks) by prepending link components to the remaining queue;
///   fails closed with `E_PCC_MANIFEST_PATH_UNRESOLVABLE` if hops exceed `40` (Linux `MAXSYMLINKS`).
/// - Allows a missing final leaf file inside an existing, fully symlink-resolved parent directory,
///   while failing closed with `E_PCC_MANIFEST_PATH_UNRESOLVABLE` on missing parent directories,
///   `..` after missing components, non-directory traversal, existing directory targets, or any I/O error.
/// - Records existing `(dev, ino)` on Unix for hard-link alias detection.
pub(crate) fn resolve_output_path_strict(path: &Path) -> Result<ResolvedOutputPath, PccElfError> {
    if path.as_os_str().is_empty() {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            "output path cannot be empty",
        ));
    }
    if has_terminal_dir_semantics(path) {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!(
                "output path `{}` has terminal directory semantics (trailing `/`, `/.`, `/..`, `.`, or `..`) and cannot name an output file",
                path.display()
            ),
        ));
    }

    let mut cur = if path.is_absolute() {
        PathBuf::new()
    } else {
        let cwd = std::env::current_dir().map_err(|e| {
            PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "failed resolving current working directory for output path `{}`: {e}",
                    path.display()
                ),
            )
        })?;
        fs::canonicalize(&cwd).map_err(|e| {
            PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "failed canonicalizing current working directory `{}` for output path `{}`: {e}",
                    cwd.display(),
                    path.display()
                ),
            )
        })?
    };

    let mut queue: VecDeque<PathStep> = VecDeque::new();
    push_path_steps_front(&mut queue, path);

    let mut symlink_hops: usize = 0;

    while let Some(step) = queue.pop_front() {
        match step {
            PathStep::Prefix(prefix) => cur.push(prefix),
            PathStep::RootDir => cur.push(Component::RootDir.as_os_str()),
            PathStep::CurDir => {}
            PathStep::ParentDir => {
                let _ = cur.pop();
            }
            PathStep::RequireDir => {
                let meta = fs::symlink_metadata(&cur).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                        format!(
                            "intermediate directory target `{}` while resolving output path `{}` is unresolvable: {e}",
                            cur.display(),
                            path.display()
                        ),
                    )
                })?;
                if !meta.is_dir() || queue.is_empty() {
                    return Err(PccElfError::new(
                        "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                        format!(
                            "output path `{}` requires `{}` to be an existing directory with a following file component",
                            path.display(),
                            cur.display()
                        ),
                    ));
                }
            }
            PathStep::Normal(seg) => {
                cur.push(&seg);
                match fs::symlink_metadata(&cur) {
                    Ok(meta) if meta.file_type().is_symlink() => {
                        symlink_hops += 1;
                        if symlink_hops > MAX_OUTPUT_PATH_SYMLINK_HOPS {
                            return Err(PccElfError::new(
                                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                format!(
                                    "output path `{}` exceeded maximum symlink traversal depth ({MAX_OUTPUT_PATH_SYMLINK_HOPS})",
                                    path.display()
                                ),
                            ));
                        }
                        let target = fs::read_link(&cur).map_err(|e| {
                            PccElfError::new(
                                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                format!(
                                    "failed reading symlink `{}` while resolving output path `{}`: {e}",
                                    cur.display(),
                                    path.display()
                                ),
                            )
                        })?;
                        if target.as_os_str().is_empty() {
                            return Err(PccElfError::new(
                                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                format!(
                                    "symlink `{}` while resolving output path `{}` has empty target",
                                    cur.display(),
                                    path.display()
                                ),
                            ));
                        }
                        let target_has_dir_semantics = has_terminal_dir_semantics(&target);
                        if queue.is_empty() && target_has_dir_semantics {
                            return Err(PccElfError::new(
                                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                format!(
                                    "terminal symlink `{}` in output path `{}` targets directory-semantics path `{}`",
                                    cur.display(),
                                    path.display(),
                                    target.display()
                                ),
                            ));
                        }
                        if target.is_absolute() {
                            cur.clear();
                        } else {
                            let _ = cur.pop();
                        }
                        if target_has_dir_semantics {
                            queue.push_front(PathStep::RequireDir);
                        }
                        push_path_steps_front(&mut queue, &target);
                    }
                    Ok(meta) => {
                        if !queue.is_empty() && !meta.is_dir() {
                            return Err(PccElfError::new(
                                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                format!(
                                    "output path `{}` traverses non-directory component `{}`",
                                    path.display(),
                                    cur.display()
                                ),
                            ));
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        if !queue.is_empty() {
                            return Err(PccElfError::new(
                                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                format!(
                                    "output path `{}` has nonexistent parent component `{}`",
                                    path.display(),
                                    cur.display()
                                ),
                            ));
                        }
                    }
                    Err(e) => {
                        return Err(PccElfError::new(
                            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                            format!(
                                "failed inspecting `{}` while resolving output path `{}`: {e}",
                                cur.display(),
                                path.display()
                            ),
                        ));
                    }
                }
            }
        }
    }

    if cur.as_os_str().is_empty() {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!("output path `{}` resolved to an empty path", path.display()),
        ));
    }

    let dev_ino = match fs::symlink_metadata(&cur) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(PccElfError::new(
                    "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                    format!(
                        "output path `{}` resolved to an unexpected symlink `{}`",
                        path.display(),
                        cur.display()
                    ),
                ));
            }
            if meta.is_dir() {
                return Err(PccElfError::new(
                    "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                    format!(
                        "output path `{}` resolved to existing directory `{}`",
                        path.display(),
                        cur.display()
                    ),
                ));
            }
            #[cfg(unix)]
            {
                Some((meta.dev(), meta.ino()))
            }
            #[cfg(not(unix))]
            {
                None
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => {
            return Err(PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "failed inspecting resolved output path `{}` (from `{}`): {e}",
                    cur.display(),
                    path.display()
                ),
            ));
        }
    };

    Ok(ResolvedOutputPath { path: cur, dev_ino })
}

/// Resolve BOTH output paths strictly in POSIX filesystem order and fail closed with
/// `E_PCC_MANIFEST_RECEIPT_PATH_ALIAS` if their resolved paths OR existing `(dev, ino)` match
/// (`R35-P2-2` + `R37-P2-1`), returning the verified [`ResolvedOutputPath`] pair so callers bind
/// publication and writes directly to the resolved destinations.
pub(crate) fn reject_aliased_manifest_output_paths_resolved(
    manifest_path: &Path,
    other_path: &Path,
    manifest_flag: &str,
    other_flag: &str,
) -> Result<(ResolvedOutputPath, ResolvedOutputPath), PccElfError> {
    let resolved_m = resolve_output_path_strict(manifest_path)?;
    let resolved_o = resolve_output_path_strict(other_path)?;
    if resolved_m.aliases(&resolved_o) {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS",
            format!(
                "{manifest_flag} `{}` (resolved `{}`) aliases {other_flag} `{}` (resolved `{}`); manifest and receipt/file paths MUST be distinct to prevent overwriting a published manifest",
                manifest_path.display(),
                resolved_m.path().display(),
                other_path.display(),
                resolved_o.path().display()
            ),
        ));
    }
    Ok((resolved_m, resolved_o))
}

/// Fail closed with `E_PCC_MANIFEST_RECEIPT_PATH_ALIAS` if a manifest destination aliases another
/// output/receipt path (catching identical paths, relative vs absolute, symlinked ancestors + `..`
/// traversal, existing/dangling symlink chains, and Unix hard links) WITHOUT modifying either
/// path (`R35-P2-2` + `R37-P2-1`).
#[cfg(test)]
pub(crate) fn reject_aliased_manifest_output_paths(
    manifest_path: &Path,
    other_path: &Path,
    manifest_flag: &str,
    other_flag: &str,
) -> Result<(), PccElfError> {
    let _ = reject_aliased_manifest_output_paths_resolved(
        manifest_path,
        other_path,
        manifest_flag,
        other_flag,
    )?;
    Ok(())
}

/// Fail-closed pairing and syntax gate for `verify-leaf-pcc --write-leaf-manifest` +
/// `--expected-leaf-manifest-blake3 <HEX|absent>` (`R35 P1-2`).
pub fn validate_leaf_manifest_write_gate(
    write_leaf_manifest: Option<&Path>,
    expected_leaf_manifest_blake3: Option<&str>,
) -> Result<Option<ExpectedManifestPin>, PccElfError> {
    match (write_leaf_manifest, expected_leaf_manifest_blake3) {
        (None, None) => Ok(None),
        (Some(_), None) | (None, Some(_)) => Err(PccElfError::new(
            "E_PCC_LEAF_MANIFEST_PIN_REQUIRED",
            "verify-leaf-pcc requires --write-leaf-manifest <PATH> and --expected-leaf-manifest-blake3 <HEX|absent> to be supplied together",
        )),
        (Some(_), Some(raw)) => Ok(Some(parse_expected_manifest_pin(
            raw,
            "--expected-leaf-manifest-blake3",
            "E_PCC_LEAF_MANIFEST_PIN_MISMATCH",
        )?)),
    }
}

/// Verifier-owned locked writer for `PinnedLeafProvenanceManifestFile` (`R35 P1-2` + `R37-P2-1`).
///
/// Private to `pcc_leaf` and bound to [`ResolvedOutputPath`]: production callers can ONLY publish
/// via verified `run_verify_leaf_pcc` using strict POSIX-resolved output paths.
fn publish_leaf_provenance_manifest(
    manifest_path: &ResolvedOutputPath,
    expected_pin: &ExpectedManifestPin,
    entry: PinnedLeafProvenanceEntry,
) -> Result<String, PccElfError> {
    let _ = validate_leaf_provenance_entry(&entry)?;
    let lock = ManifestFileLock::acquire(manifest_path.path(), 100, Duration::from_millis(20))?;
    let canon_path = lock.canon_path();

    let mut file = match expected_pin {
        ExpectedManifestPin::Absent => match fs::symlink_metadata(canon_path) {
            Ok(_) => {
                return Err(PccElfError::new(
                    "E_PCC_LEAF_MANIFEST_UNEXPECTED_EXISTING",
                    format!(
                        "leaf provenance manifest {} already exists, violating --expected-leaf-manifest-blake3 absent",
                        canon_path.display()
                    ),
                ));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => PinnedLeafProvenanceManifestFile {
                schema: PCC_LEAF_MANIFEST_SCHEMA.to_string(),
                entries: Vec::new(),
            },
            Err(e) => {
                return Err(PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed stat on leaf provenance manifest {}: {e}",
                        canon_path.display()
                    ),
                ));
            }
        },
        ExpectedManifestPin::Digest(expected_hex) => {
            let meta = match fs::symlink_metadata(canon_path) {
                Ok(m) => m,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    return Err(PccElfError::new(
                        "E_PCC_LEAF_MANIFEST_PIN_MISMATCH",
                        format!(
                            "leaf provenance manifest {} does not exist (expected predecessor BLAKE3 `{}`)",
                            canon_path.display(),
                            expected_hex.as_str()
                        ),
                    ));
                }
                Err(e) => {
                    return Err(PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!(
                            "failed stat on leaf provenance manifest {}: {e}",
                            canon_path.display()
                        ),
                    ));
                }
            };
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                    format!(
                        "leaf provenance manifest path {} must be a regular non-symlink file",
                        canon_path.display()
                    ),
                ));
            }
            let existing_raw = fs::read(canon_path).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed reading existing leaf provenance manifest {}: {e}",
                        canon_path.display()
                    ),
                )
            })?;
            let actual_b3 = blake3::hash(&existing_raw).to_hex().to_string();
            if actual_b3 != expected_hex.as_str() {
                return Err(PccElfError::new(
                    "E_PCC_LEAF_MANIFEST_PIN_MISMATCH",
                    format!(
                        "existing leaf provenance manifest {} BLAKE3 `{actual_b3}` disagrees with --expected-leaf-manifest-blake3 `{}`",
                        canon_path.display(),
                        expected_hex.as_str()
                    ),
                ));
            }
            let existing_str = std::str::from_utf8(&existing_raw).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                    format!(
                        "existing leaf provenance manifest {} is not valid UTF-8: {e}",
                        canon_path.display()
                    ),
                )
            })?;
            let existing_val = parse_strict_json_object(existing_str).map_err(|e| match e {
                StrictJsonError::DuplicateKey(k) => PccElfError::new(
                    "E_PCC_DUPLICATE_JSON_KEY",
                    format!(
                        "existing leaf provenance manifest {} contains duplicate JSON key `{k}`",
                        canon_path.display()
                    ),
                ),
                other => PccElfError::new(
                    "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                    format!(
                        "malformed existing leaf provenance manifest {}: {other}",
                        canon_path.display()
                    ),
                ),
            })?;
            validate_strict_json_object_rows(
                &existing_val,
                "entries",
                Some("export_blake3"),
                &format!("existing leaf provenance manifest {}", canon_path.display()),
            )
            .map_err(|msg| PccElfError::new("E_PCC_REPORT_INVALID_LEAF_MANIFEST", msg))?;
            let parsed: PinnedLeafProvenanceManifestFile = serde_json::from_value(existing_val)
                .map_err(|e| {
                    PccElfError::new(
                        "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                        format!(
                            "malformed existing leaf provenance manifest {}: {e}",
                            canon_path.display()
                        ),
                    )
                })?;
            if parsed.schema != PCC_LEAF_MANIFEST_SCHEMA {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                    format!(
                        "existing leaf provenance manifest {} has unsupported schema `{}` (expected `{PCC_LEAF_MANIFEST_SCHEMA}`)",
                        canon_path.display(),
                        parsed.schema
                    ),
                ));
            }
            let mut seen_leaves = BTreeSet::new();
            for existing in &parsed.entries {
                let _ = validate_leaf_provenance_entry(existing)?;
                if !seen_leaves.insert(existing.leaf_name.as_str()) {
                    return Err(PccElfError::new(
                        "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                        format!(
                            "existing leaf provenance manifest {} contains duplicate leaf_name `{}`",
                            canon_path.display(),
                            existing.leaf_name
                        ),
                    ));
                }
            }
            parsed
        }
    };

    if let Some(existing) = file
        .entries
        .iter()
        .find(|e| e.leaf_name == entry.leaf_name)
    {
        if existing != &entry {
            return Err(PccElfError::new(
                "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                format!(
                    "leaf provenance manifest {} already pins conflicting entry for leaf `{}`",
                    canon_path.display(),
                    entry.leaf_name
                ),
            ));
        }
    } else {
        file.entries.push(entry);
    }

    let json = serde_json::to_string_pretty(&file).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing leaf provenance manifest: {e}"),
        )
    })?;
    let payload = format!("{json}\n");
    let manifest_blake3 = blake3::hash(payload.as_bytes()).to_hex().to_string();

    let seq = LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let file_name = canon_path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("leaf-manifest.json");
    let tmp_path = canon_path.with_file_name(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));
    let mut tmp = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)
        .map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!(
                    "failed creating temp leaf provenance manifest {}: {e}",
                    tmp_path.display()
                ),
            )
        })?;
    if let Err(e) = tmp.write_all(payload.as_bytes()).and_then(|()| tmp.sync_all()) {
        let _ = fs::remove_file(&tmp_path);
        return Err(PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed writing temp leaf provenance manifest {}: {e}",
                tmp_path.display()
            ),
        ));
    }
    drop(tmp);

    match expected_pin {
        ExpectedManifestPin::Absent => {
            if let Err(e) = fs::hard_link(&tmp_path, canon_path) {
                let _ = fs::remove_file(&tmp_path);
                if e.kind() == std::io::ErrorKind::AlreadyExists {
                    return Err(PccElfError::new(
                        "E_PCC_LEAF_MANIFEST_UNEXPECTED_EXISTING",
                        format!(
                            "leaf provenance manifest {} appeared concurrently, violating --expected-leaf-manifest-blake3 absent",
                            canon_path.display()
                        ),
                    ));
                }
                return Err(PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed committing new leaf provenance manifest {}: {e}",
                        canon_path.display()
                    ),
                ));
            }
            let _ = fs::remove_file(&tmp_path);
        }
        ExpectedManifestPin::Digest(_) => {
            fs::rename(&tmp_path, canon_path).map_err(|e| {
                let _ = fs::remove_file(&tmp_path);
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed committing leaf provenance manifest {}: {e}",
                        canon_path.display()
                    ),
                )
            })?;
        }
    }
    drop(lock);
    Ok(manifest_blake3)
}

#[cfg(test)]
pub(crate) fn publish_leaf_provenance_manifest_for_test(
    manifest_path: &Path,
    expected_pin: &ExpectedManifestPin,
    entry: PinnedLeafProvenanceEntry,
) -> Result<String, PccElfError> {
    let resolved = resolve_output_path_strict(manifest_path)?;
    publish_leaf_provenance_manifest(&resolved, expected_pin, entry)
}

/// Verifies that both the resolved parent directory and the staged temporary receipt file still
/// have their exact recorded `(dev, ino)` identities and non-symlink file types immediately before
/// `fs::rename` (`R38-P2-2`).
#[cfg(unix)]
fn verify_parent_and_temp_identity_before_rename(
    resolved_parent: &Path,
    expected_parent_dev_ino: (u64, u64),
    tmp_path: &Path,
    expected_tmp_dev_ino: (u64, u64),
) -> Result<(), PccElfError> {
    let parent_meta = fs::symlink_metadata(resolved_parent).map_err(|e| {
        PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!(
                "failed re-statting leaf PCC receipt parent directory `{}` before atomic rename: {e}",
                resolved_parent.display()
            ),
        )
    })?;
    if !parent_meta.file_type().is_dir()
        || (parent_meta.dev(), parent_meta.ino()) != expected_parent_dev_ino
    {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!(
                "leaf PCC receipt parent directory `{}` changed identity before atomic rename",
                resolved_parent.display()
            ),
        ));
    }

    let tmp_meta = fs::symlink_metadata(tmp_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!(
                "failed re-statting temp leaf PCC receipt `{}` before atomic rename: {e}",
                tmp_path.display()
            ),
        )
    })?;
    if !tmp_meta.file_type().is_file()
        || (tmp_meta.dev(), tmp_meta.ino()) != expected_tmp_dev_ino
    {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!(
                "temp leaf PCC receipt `{}` changed identity before atomic rename",
                tmp_path.display()
            ),
        ));
    }

    Ok(())
}

/// Best-effort cleanup of our staged temp file, removing it ONLY if `symlink_metadata` confirms
/// it is still our own regular file with the recorded `(dev, ino)` (`R38-P2-2`).
fn cleanup_staged_temp_if_unchanged(tmp_path: &Path, #[cfg(unix)] expected_tmp_dev_ino: (u64, u64)) {
    #[cfg(unix)]
    {
        if let Ok(meta) = fs::symlink_metadata(tmp_path) {
            if meta.file_type().is_file()
                && (meta.dev(), meta.ino()) == expected_tmp_dev_ino
            {
                let _ = fs::remove_file(tmp_path);
            }
        }
    }
    #[cfg(not(unix))]
    {
        let _ = fs::remove_file(tmp_path);
    }
}

/// Atomically write a leaf PCC verification receipt to a verified [`ResolvedOutputPath`] via
/// `O_CREAT | O_EXCL` mode `0o600` temp file + `write_all` + `sync_all` + destination alias &
/// `(dev, ino)` stability re-verification + `fs::rename` (zero truncating `fs::write` by raw
/// pathname) (`R37-P2-2`, `R38-P2-2`).
///
/// **Trust boundary:** Under `#![forbid(unsafe_code)]`, Rust's safe `std::fs::rename` operates on
/// pathnames rather than directory-descriptor-anchored `renameat2`. Consequently, atomic
/// publication assumes a **trusted, non-concurrently-hostile parent output directory** (not
/// world-writable or actively raced by a local adversary swapping the parent directory in the
/// microsecond window between the pre-rename `(dev, ino)` check and `fs::rename`). Within that
/// trust boundary, mode `0o600` creation plus pre-rename parent and temp `(dev, ino)` identity
/// verification fail closed with `E_PCC_MANIFEST_PATH_UNRESOLVABLE` on any observed replacement.
fn write_leaf_receipt_to_resolved_path(
    resolved_out: &ResolvedOutputPath,
    committed_manifest: Option<&ResolvedOutputPath>,
    receipt: &VerifyLeafPccReceipt,
) -> Result<(), PccElfError> {
    let json = serde_json::to_string_pretty(receipt).map_err(|e| {
        PccElfError::new(
            "E_PCC_REPORT_IO",
            format!("failed serializing leaf PCC receipt: {e}"),
        )
    })?;
    let payload = format!("{json}\n");

    let dest_path = resolved_out.path();
    let resolved_parent = dest_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "verified leaf PCC receipt path `{}` has no parent directory",
                    dest_path.display()
                ),
            )
        })?;
    #[cfg(unix)]
    let expected_parent_dev_ino = {
        let parent_meta = fs::symlink_metadata(resolved_parent).map_err(|e| {
            PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "failed statting leaf PCC receipt parent directory `{}`: {e}",
                    resolved_parent.display()
                ),
            )
        })?;
        if !parent_meta.file_type().is_dir() {
            return Err(PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "leaf PCC receipt parent `{}` is not a real directory",
                    resolved_parent.display()
                ),
            ));
        }
        (parent_meta.dev(), parent_meta.ino())
    };
    let file_name = dest_path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("leaf-receipt.json");
    let seq = LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = resolved_parent.join(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));

    let mut tmp_opts = OpenOptions::new();
    tmp_opts.write(true).create_new(true);
    #[cfg(unix)]
    tmp_opts.mode(0o600);
    let mut tmp = tmp_opts.open(&tmp_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_REPORT_IO",
            format!(
                "failed creating exclusive mode-0600 temp leaf PCC receipt {}: {e}",
                tmp_path.display()
            ),
        )
    })?;
    #[cfg(unix)]
    let expected_tmp_dev_ino = {
        let tmp_meta = tmp.metadata().map_err(|e| {
            let _ = fs::remove_file(&tmp_path);
            PccElfError::new(
                "E_PCC_REPORT_IO",
                format!(
                    "failed statting open temp leaf PCC receipt {}: {e}",
                    tmp_path.display()
                ),
            )
        })?;
        (tmp_meta.dev(), tmp_meta.ino())
    };
    if let Err(e) = tmp
        .write_all(payload.as_bytes())
        .and_then(|()| tmp.sync_all())
    {
        drop(tmp);
        #[cfg(unix)]
        cleanup_staged_temp_if_unchanged(&tmp_path, expected_tmp_dev_ino);
        #[cfg(not(unix))]
        cleanup_staged_temp_if_unchanged(&tmp_path);
        return Err(PccElfError::new(
            "E_PCC_REPORT_IO",
            format!(
                "failed writing/fsyncing temp leaf PCC receipt {}: {e}",
                tmp_path.display()
            ),
        ));
    }
    drop(tmp);

    // Re-verify resolved destination right before atomic rename so a concurrent symlink or hard
    // link at `dest_path` cannot alias the committed manifest (and clean up temp file on error).
    let rechecked_dest = if let Some(resolved_manifest) = committed_manifest {
        match reject_aliased_manifest_output_paths_resolved(
            resolved_manifest.path(),
            dest_path,
            "--write-leaf-manifest",
            "--out",
        ) {
            Ok((_, rechecked_out)) => rechecked_out,
            Err(err) => {
                #[cfg(unix)]
                cleanup_staged_temp_if_unchanged(&tmp_path, expected_tmp_dev_ino);
                #[cfg(not(unix))]
                cleanup_staged_temp_if_unchanged(&tmp_path);
                return Err(err);
            }
        }
    } else {
        match resolve_output_path_strict(dest_path) {
            Ok(rechecked_out) => rechecked_out,
            Err(err) => {
                #[cfg(unix)]
                cleanup_staged_temp_if_unchanged(&tmp_path, expected_tmp_dev_ino);
                #[cfg(not(unix))]
                cleanup_staged_temp_if_unchanged(&tmp_path);
                return Err(err);
            }
        }
    };
    if rechecked_dest.path() != dest_path {
        #[cfg(unix)]
        cleanup_staged_temp_if_unchanged(&tmp_path, expected_tmp_dev_ino);
        #[cfg(not(unix))]
        cleanup_staged_temp_if_unchanged(&tmp_path);
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!(
                "leaf PCC receipt destination `{}` changed concurrently to `{}` before atomic rename",
                dest_path.display(),
                rechecked_dest.path().display()
            ),
        ));
    }

    // Re-verify BOTH parent directory `(dev, ino)` AND temp file `(dev, ino)` stability
    // immediately prior to `fs::rename` (`R38-P2-2`).
    #[cfg(unix)]
    if let Err(err) = verify_parent_and_temp_identity_before_rename(
        resolved_parent,
        expected_parent_dev_ino,
        &tmp_path,
        expected_tmp_dev_ino,
    ) {
        cleanup_staged_temp_if_unchanged(&tmp_path, expected_tmp_dev_ino);
        return Err(err);
    }

    fs::rename(&tmp_path, dest_path).map_err(|e| {
        #[cfg(unix)]
        cleanup_staged_temp_if_unchanged(&tmp_path, expected_tmp_dev_ino);
        #[cfg(not(unix))]
        cleanup_staged_temp_if_unchanged(&tmp_path);
        PccElfError::new(
            "E_PCC_REPORT_IO",
            format!(
                "failed atomically renaming leaf PCC receipt {} -> {}: {e}",
                tmp_path.display(),
                dest_path.display()
            ),
        )
    })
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
    /// Producer ELF extraction mode used by `verify-leaf-pcc`: `"static_pvh_vaddr"` (`--vaddr`)
    /// or `"dynamic_symbol"` (`--symbol`). Re-applied fail-closed during coverage ingestion.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub extraction_mode: Option<String>,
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
    /// Observed per-module BLAKE3 digests of the leaf closure `.olean`s used in this run.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub base_olean_pins: BTreeMap<String, String>,
    /// Authenticated per-module BLAKE3 digests of the leaf closure `.olean`s, populated ONLY
    /// when `base_oleans_authenticated == true`, `semantics_pinned && !allow_unpinned_semantics`,
    /// AND strict pinned release Lean 4.35 trust hold (R11 P1 #2/#3).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub authenticated_base_olean_pins: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<LeafIndependentKernelReport>,
    /// Exact raw BLAKE3 digest of the committed `PinnedLeafProvenanceManifestFile` written when
    /// `--write-leaf-manifest` + `--expected-leaf-manifest-blake3` was supplied (`R35 P1-2`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub leaf_manifest_blake3: Option<String>,
    /// Canonical `ReleaseReceipt::receipt_blake3()` minted ONLY when `ReleaseChecker::certify`
    /// succeeds under pinned triple-kernel release custody (`None` on dev/unpinned/single-kernel runs).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
    /// Full v2 triple-kernel `ReleaseReceipt` minted ONLY when `ReleaseChecker::certify`
    /// succeeds under pinned release custody (`None` on dev/unpinned/single-kernel runs or
    /// when deserialized from untrusted JSON — readers MUST parse `release_receipt` as
    /// `UntrustedReceipt` and revalidate via `UntrustedReceipt::revalidate_against`).
    #[serde(skip_serializing_if = "Option::is_none", skip_deserializing)]
    pub release_receipt: Option<ReleaseReceipt>,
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

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    core_read_u16_le(bytes, off)
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    core_read_u32_le(bytes, off)
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    core_read_u64_le(bytes, off)
}

/// Enforce the explicit static-PVH / no-relocation loader policy required for `--vaddr`:
/// - ELF64 little-endian `EM_X86_64` with `e_type == ET_EXEC` (`E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN`
///   on `ET_DYN` / `ET_REL` / any non-`ET_EXEC` image)
/// - Exact 56-byte program header stride `e_phentsize == 56` (`E_PCC_ELF_BAD_PHENTSIZE`),
///   matching QEMU's fixed `sizeof(Elf64_Phdr)` stride (`include/hw/elf_ops.h.inc`) so Noble and
///   the VMM never read different program headers
/// - Zero `PT_DYNAMIC` (`2`) or `PT_INTERP` (`3`) program headers
///   (`E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN`)
/// - On EVERY `PT_LOAD` segment (executable AND non-executable), `p_paddr == p_vaddr`
///   (`E_PCC_LEAF_PADDR_VADDR_MISMATCH`), `p_paddr + p_memsz` does not overflow, and all
///   `PT_LOAD` segments with `p_memsz > 0` are pairwise disjoint in guest physical address
///   space `[p_paddr, p_paddr + p_memsz)` (`E_PCC_LEAF_PADDR_OVERLAP`)
/// - When section headers are present (`e_shnum > 0` or extended `e_shoff != 0`), zero
///   `SHT_RELA` (`4`), `SHT_REL` (`9`), `SHT_RELR` (`19`), or `SHT_DYNAMIC` (`6`) sections
///   (`E_PCC_LEAF_RELOC_FORBIDDEN`); cleanly stripped static ELFs (`e_shnum == 0 && e_shoff == 0`)
///   are allowed.
pub fn enforce_static_pvh_vaddr_policy(elf_bytes: &[u8]) -> Result<(), PccElfError> {
    if elf_bytes.len() < ELF64_EHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "file too small ({} bytes) to be an ELF64 image",
                elf_bytes.len()
            ),
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC {
        return Err(PccElfError::new("E_PCC_NOT_ELF64", "missing ELF magic bytes"));
    }
    if elf_bytes[4] != ELFCLASS64 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "unsupported ELF class {} (expected ELFCLASS64=2)",
                elf_bytes[4]
            ),
        ));
    }
    if elf_bytes[5] != ELFDATA2LSB {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "unsupported ELF endianness {} (expected ELFDATA2LSB=1)",
                elf_bytes[5]
            ),
        ));
    }
    if elf_bytes[6] != EV_CURRENT {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF ident version {} (expected 1)", elf_bytes[6]),
        ));
    }

    let e_type = read_u16_le(elf_bytes, 16)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_type"))?;
    let e_machine = read_u16_le(elf_bytes, 18)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_machine"))?;
    let e_version = read_u32_le(elf_bytes, 20)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_version"))?;
    let e_phoff = read_u64_le(elf_bytes, 32)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phoff"))?;
    let e_shoff = read_u64_le(elf_bytes, 40)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_shoff"))?;
    let e_ehsize = read_u16_le(elf_bytes, 52)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_ehsize"))?;
    let e_phentsize = read_u16_le(elf_bytes, 54)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phentsize"))?;
    let e_phnum = read_u16_le(elf_bytes, 56)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phnum"))?;
    let e_shentsize = read_u16_le(elf_bytes, 58)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_shentsize"))?;
    let e_shnum = read_u16_le(elf_bytes, 60)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_shnum"))?;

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
    if usize::from(e_ehsize) < ELF64_EHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("invalid e_ehsize {e_ehsize} (expected >= {ELF64_EHDR_SIZE})"),
        ));
    }
    if e_type != ET_EXEC {
        return Err(PccElfError::new(
            "E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN",
            format!(
                "--vaddr requires static ET_EXEC ELF64 (e_type={ET_EXEC}); got e_type={e_type} (ET_DYN/ET_REL are forbidden on --vaddr)"
            ),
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
            "extended PN_XNUM program header count is unsupported in static PVH --vaddr mode",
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
    let ph_table_end = phnum
        .checked_mul(ELF64_PHDR_SIZE)
        .and_then(|sz| phoff.checked_add(sz))
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "program header table overflow"))?;
    if ph_table_end > elf_bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "program header table exceeds file bounds ({ph_table_end} > {})",
                elf_bytes.len()
            ),
        ));
    }

    let mut pt_load_entries: Vec<PtLoadEntry> = Vec::new();
    for i in 0..phnum {
        let base = phoff + i * ELF64_PHDR_SIZE;
        let p_type = read_u32_le(elf_bytes, base)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_type"))?;
        let p_flags = read_u32_le(elf_bytes, base + 4)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_flags"))?;
        let p_offset = read_u64_le(elf_bytes, base + 8)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_offset"))?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_vaddr"))?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_paddr"))?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_filesz"))?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_memsz"))?;
        if matches!(p_type, PT_DYNAMIC | PT_INTERP) {
            return Err(PccElfError::new(
                "E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN",
                format!(
                    "--vaddr forbids dynamic loader program header at index {i} (p_type={p_type}; PT_DYNAMIC/PT_INTERP rejected)"
                ),
            ));
        }
        if p_type == PT_LOAD {
            pt_load_entries.push(PtLoadEntry {
                p_flags,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
            });
        }
    }

    // Delegate static PVH `p_paddr == p_vaddr`, physical range no-overflow, and pairwise
    // physical non-overlap directly to Verus-verified `noble_pcc_core`.
    core_validate_pvh_physical_placement(&pt_load_entries).map_err(|err| match err {
        ElfCoreError::PvhPaddrVaddrMismatch => PccElfError::new(
            "E_PCC_LEAF_PADDR_VADDR_MISMATCH",
            "static PVH --vaddr requires p_paddr == p_vaddr on every PT_LOAD segment",
        ),
        ElfCoreError::SegmentPaddrOverflow => PccElfError::new(
            "E_PCC_LEAF_PADDR_OVERLAP",
            "PT_LOAD segment physical range p_paddr + p_memsz overflows u64",
        ),
        ElfCoreError::PvhPhysicalOverlap => PccElfError::new(
            "E_PCC_LEAF_PADDR_OVERLAP",
            "PT_LOAD segments overlap in guest physical address space",
        ),
        other => PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            format!("PT_LOAD PVH physical placement rejected: {other:?}"),
        ),
    })?;

    if e_shnum > 0 || e_shoff != 0 {
        if e_shoff == 0 {
            return Err(PccElfError::new(
                "E_PCC_NOT_ELF64",
                "ELF64 header has e_shnum > 0 with e_shoff == 0",
            ));
        }
        let shentsize = usize::from(e_shentsize);
        if shentsize < ELF64_SHDR_MIN_SIZE {
            return Err(PccElfError::new(
                "E_PCC_NOT_ELF64",
                format!("invalid e_shentsize {shentsize} (expected >= {ELF64_SHDR_MIN_SIZE})"),
            ));
        }
        let shoff = usize::try_from(e_shoff)
            .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "e_shoff overflows usize"))?;
        let shnum = if e_shnum > 0 {
            usize::from(e_shnum)
        } else {
            let sh0_end = shoff
                .checked_add(shentsize)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "shdr 0 overflow"))?;
            if sh0_end > elf_bytes.len() {
                return Err(PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    "extended section header 0 exceeds file bounds",
                ));
            }
            let ext_shnum = read_u64_le(elf_bytes, shoff + 32)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated shdr[0].sh_size"))?;
            if ext_shnum == 0 {
                return Err(PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    "e_shoff != 0 with e_shnum == 0 and shdr[0].sh_size == 0",
                ));
            }
            usize::try_from(ext_shnum)
                .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "extended shnum overflows usize"))?
        };
        let sh_table_end = shnum
            .checked_mul(shentsize)
            .and_then(|sz| shoff.checked_add(sz))
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "section header table overflow"))?;
        if sh_table_end > elf_bytes.len() {
            return Err(PccElfError::new(
                "E_PCC_NOT_ELF64",
                format!(
                    "section header table exceeds file bounds ({sh_table_end} > {})",
                    elf_bytes.len()
                ),
            ));
        }
        for i in 0..shnum {
            let base = shoff + i * shentsize;
            let sh_type = read_u32_le(elf_bytes, base + 4)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_type"))?;
            if matches!(sh_type, SHT_RELA | SHT_DYNAMIC | SHT_REL | SHT_RELR) {
                return Err(PccElfError::new(
                    "E_PCC_LEAF_RELOC_FORBIDDEN",
                    format!(
                        "--vaddr forbids relocation/dynamic section at index {i} (sh_type={sh_type}; SHT_RELA/SHT_REL/SHT_RELR/SHT_DYNAMIC rejected)"
                    ),
                ));
            }
        }
    }

    Ok(())
}

/// Extract exact loader-view executable bytes at `[vaddr_start, vaddr_start + expected_len)`
/// from a static PVH `ET_EXEC` ELF64, enforcing the full static-PVH policy (`ET_EXEC`, zero
/// `PT_DYNAMIC`/`PT_INTERP`/relocation sections, `p_paddr == p_vaddr` and pairwise physical
/// non-overlap across every `PT_LOAD` segment, `PF_X && !PF_W`, non-executable `PT_GNU_STACK`).
pub(crate) fn extract_static_pvh_vaddr_bytes(
    elf_bytes: &[u8],
    vaddr_start: u64,
    expected_len: usize,
) -> Result<(u64, Vec<u8>), PccElfError> {
    enforce_static_pvh_vaddr_policy(elf_bytes)?;
    let loader_view = parse_elf64_loader_view(elf_bytes)?;
    let (vaddr_end, slice) = slice_wx_clean_exec_vaddr(
        elf_bytes,
        &loader_view.exec_segments,
        vaddr_start,
        expected_len,
    )?;
    Ok((vaddr_end, slice.to_vec()))
}

/// Extract exact loader-view executable bytes for `leaf` from `elf_bytes` via either
/// `--vaddr` (static PVH `ET_EXEC` `PT_LOAD` `PF_X && !PF_W`, zero relocations, `p_paddr == p_vaddr`)
/// or `--symbol` (`extract_elf_symbol_text_with_max_bytes` cross-checked against `PF_X && !PF_W` `PT_LOAD`).
pub fn extract_leaf_bytes_from_elf(
    elf_bytes: &[u8],
    leaf: LeafKernel,
    target: &LeafElfTarget,
) -> Result<(String, u64, u64, Vec<u8>), PccElfError> {
    if matches!(target, LeafElfTarget::Vaddr(_)) {
        enforce_static_pvh_vaddr_policy(elf_bytes)?;
    }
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

/// Read EVERY module in `leaf.closure_modules()` into memory ONCE so hashing, pin checks,
/// cold `.olean` compilation, and staging operate strictly on the exact same in-memory bytes
/// (zero-TOCTOU).
pub fn read_leaf_closure_sources(
    proof_dir: &Path,
    leaf: LeafKernel,
) -> Result<BTreeMap<String, Vec<u8>>, PccElfError> {
    let mut sources = BTreeMap::new();
    for &mod_name in leaf.closure_modules() {
        let path = proof_dir.join(format!("{mod_name}.lean"));
        let bytes = fs::read(&path).map_err(|e| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("failed reading {}: {e}", path.display()),
            )
        })?;
        sources.insert(mod_name.to_string(), bytes);
    }
    Ok(sources)
}

/// Compute the canonical domain-tagged (`noble-pcc-leaf-semantics/v1`) BLAKE3 hash strictly
/// from an in-memory closure source map (`mod_name || NUL || source_bytes || NUL`).
pub fn compute_leaf_semantics_blake3_from_sources(
    leaf: LeafKernel,
    sources: &BTreeMap<String, Vec<u8>>,
) -> Result<String, PccElfError> {
    let mut buf = Vec::new();
    for &mod_name in leaf.closure_modules() {
        let bytes = sources.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!(
                    "in-memory leaf source snapshot missing required closure module `{mod_name}`"
                ),
            )
        })?;
        buf.extend_from_slice(mod_name.as_bytes());
        buf.push(0);
        buf.extend_from_slice(bytes);
        buf.push(0);
    }
    Ok(blake3_domain(PCC_LEAF_SEMANTICS_DOMAIN, &buf))
}

/// Compute the canonical domain-tagged (`noble-pcc-leaf-semantics/v1`) BLAKE3 hash over
/// EVERY module in `leaf.closure_modules()` (`mod_name || NUL || source_bytes || NUL`).
pub fn compute_leaf_semantics_blake3(
    proof_dir: &Path,
    leaf: LeafKernel,
) -> Result<String, PccElfError> {
    let sources = read_leaf_closure_sources(proof_dir, leaf)?;
    compute_leaf_semantics_blake3_from_sources(leaf, &sources)
}

/// Materialize the exact in-memory pinned `sources` for `leaf.closure_modules()` into a
/// private read-only sandbox directory `snapshot_dir` (`0o400` files, `0o500` dir) for
/// zero-TOCTOU cold Lean compilation.
///
/// Refuses to write if `sources` diverges from `expected_semantics_blake3` or contains any
/// unexpected/extra module outside `leaf.closure_modules()`.
pub fn write_pinned_source_snapshot(
    leaf: LeafKernel,
    sources: &BTreeMap<String, Vec<u8>>,
    expected_semantics_blake3: &str,
    snapshot_dir: &Path,
) -> Result<(), PccElfError> {
    let closure = leaf.closure_modules();
    let actual_semantics = compute_leaf_semantics_blake3_from_sources(leaf, sources)?;
    if actual_semantics != expected_semantics_blake3 {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "in-memory source snapshot for `{}` diverged from hashed closure ({actual_semantics} != {expected_semantics_blake3})",
                leaf.canonical_name()
            ),
        ));
    }
    if sources.len() != closure.len() {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "in-memory source snapshot for `{}` has {} modules (expected exact closure of {} modules)",
                leaf.canonical_name(),
                sources.len(),
                closure.len()
            ),
        ));
    }
    set_mode_checked(snapshot_dir, 0o700)?;
    for &mod_name in closure {
        let bytes = sources.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("in-memory source snapshot missing `{mod_name}`"),
            )
        })?;
        let dst = snapshot_dir.join(format!("{mod_name}.lean"));
        fs::write(&dst, bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing pinned source snapshot {}: {e}", dst.display()),
            )
        })?;
        set_mode_checked(&dst, 0o400)?;
    }
    set_mode_checked(snapshot_dir, 0o500)?;
    Ok(())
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

/// Compute honest `trust_model` label unified with `pcc_linked.rs` and `pcc_store_world.rs`,
/// routed through the single release authority `crate::release::check::classify_trust_model`.
pub fn compute_leaf_trust_model_with_pins(
    independent_kernel: bool,
    semantics_pinned: bool,
    base_oleans_authenticated: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    classify_trust_model(
        independent_kernel,
        semantics_pinned,
        base_oleans_authenticated,
        true,
        trust,
        lean_binary_sha256,
    )
}

/// Compute honest `trust_model` label unified with `pcc_linked.rs` and `pcc_store_world.rs`.
///
/// Requires pinned semantics, zero unpinned opt-ins, AND exact `PINNED_LEAN_435_BINARY_SHA256`
/// (so `--expected-lean-sha256 <custom>` honestly downgrades to `"unpinned-dev"`).
pub fn compute_leaf_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    lean_binary_sha256: &str,
    allow_unpinned_semantics: bool,
    allow_unpinned_lean: bool,
) -> String {
    let trust = LeanTrustOptions {
        allow_unpinned_semantics,
        allow_unpinned_lean,
        ..LeanTrustOptions::default()
    };
    compute_leaf_trust_model_with_pins(
        independent_kernel,
        semantics_pinned,
        true,
        &trust,
        lean_binary_sha256,
    )
}

/// Mint release-consumable `authenticated_base_olean_pins` ONLY on release-pinned inputs (R11 P1 #2/#3).
pub fn compute_leaf_authenticated_base_olean_pins(
    base_olean_pins: &BTreeMap<String, String>,
    base_oleans_authenticated: bool,
    semantics_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> Option<BTreeMap<String, String>> {
    if is_release_pinned_trust(
        semantics_pinned,
        base_oleans_authenticated,
        true,
        trust,
        lean_binary_sha256,
    ) {
        Some(base_olean_pins.clone())
    } else {
        None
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

/// Compute canonical domain-tagged (`noble-pcc-leaf-stmt/v1`) BLAKE3 over consumer-rendered
/// leaf verification Lean source (`stmt_blake3`).
pub fn compute_leaf_stmt_blake3(lean_source: &str) -> String {
    blake3_domain(PCC_LEAF_STMT_DOMAIN, lean_source.as_bytes())
}

// ============================================================================
// Private Sandbox, Shared Authenticated `.olean` Cache & Dual-Kernel Replay
// ============================================================================

#[cfg(unix)]
fn set_mode_best_effort(path: &Path, mode: u32) {
    let _ = fs::set_permissions(path, fs::Permissions::from_mode(mode));
}

#[cfg(not(unix))]
fn set_mode_best_effort(_path: &Path, _mode: u32) {}

#[cfg(unix)]
fn set_mode_checked(path: &Path, mode: u32) -> Result<(), PccElfError> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed setting permissions 0o{mode:o} on {}: {e}",
                path.display()
            ),
        )
    })
}

#[cfg(not(unix))]
fn set_mode_checked(_path: &Path, _mode: u32) -> Result<(), PccElfError> {
    Ok(())
}

struct LeafSandbox {
    root: PathBuf,
    cwd: PathBuf,
    home: PathBuf,
    tmp: PathBuf,
    src: PathBuf,
    src_snapshot: PathBuf,
    out_olean: PathBuf,
    staged_base: PathBuf,
    build_stage: PathBuf,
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
        let src_snapshot = root.join("src_snapshot");
        let out_olean = root.join("olean");
        let staged_base = root.join("staged_base");
        let build_stage = root.join("build_stage");
        for dir in [
            &root,
            &cwd,
            &home,
            &tmp,
            &src,
            &src_snapshot,
            &out_olean,
            &staged_base,
            &build_stage,
        ] {
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            builder.mode(0o700);
            builder.create(dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating sandbox dir {}: {e}", dir.display()),
                )
            })?;
            set_mode_checked(dir, 0o700)?;
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
            src,
            src_snapshot,
            out_olean,
            staged_base,
            build_stage,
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
            &self.src_snapshot,
            &self.out_olean,
            &self.staged_base,
            &self.build_stage,
            &self.root,
        ] {
            set_mode_best_effort(dir, 0o700);
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Canonicalize `proof_dir` before switching `cwd` into the isolated sandbox so relative
/// paths (such as default `verification/gpu-lower/proofs`) work cleanly on cold caches.
pub fn canonicalize_leaf_proof_dir(proof_dir: &Path) -> Result<PathBuf, PccElfError> {
    fs::canonicalize(proof_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!(
                "failed canonicalizing proof_dir `{}`: {e}",
                proof_dir.display()
            ),
        )
    })
}

/// Build the strict `LEAN_PATH` search order for leaf verification: freshly compiled consumer
/// module output directory (`out_olean`) FIRST, followed ONLY by the read-only admitted base
/// staging directory (`staged_base`). Raw `--olean-dir` NEVER enters `LEAN_PATH`.
pub fn build_leaf_lean_paths<'a>(out_olean: &'a Path, staged_base: &'a Path) -> [&'a Path; 2] {
    [out_olean, staged_base]
}

/// Stage ONLY the already-verified in-memory closure `.olean` modules (`VerifiedOleanBytes`,
/// either freshly compiled in private `sandbox.build_stage` or manifest-authenticated on warm
/// read) into private `staged_base_dir` (`0o400` files inside `0o500` dir) — ZERO re-read from
/// external `olean_dir`!
pub fn stage_admitted_leaf_base_oleans_from_verified(
    leaf: LeafKernel,
    verified_oleans: &BTreeMap<String, VerifiedOleanBytes>,
    staged_base_dir: &Path,
) -> Result<(), PccElfError> {
    set_mode_checked(staged_base_dir, 0o700)?;
    for &mod_name in leaf.closure_modules() {
        let verified = verified_oleans.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("verified leaf `.olean` map missing required module `{mod_name}`"),
            )
        })?;
        let staged_path = staged_base_dir.join(format!("{mod_name}.olean"));
        fs::write(&staged_path, verified.as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging verified `{mod_name}.olean`: {e}"),
            )
        })?;
        set_mode_checked(&staged_path, 0o400)?;
    }
    set_mode_checked(staged_base_dir, 0o500)?;
    Ok(())
}

/// Copy ONLY the explicitly admitted closure `.olean` modules (`leaf.closure_modules()`, each
/// authenticated against `leaf-base-oleans-manifest.json` using the exact in-memory pinned
/// `closure_sources` + optional `--expected-olean-blake3` pins) from `olean_dir` into private
/// `staged_base_dir`, then lock `staged_base_dir` to `0o500`.
///
/// Any extra/rogue `.olean` files present in `olean_dir` (e.g. `NoblePccLeaf_<tag>.olean`) are
/// NEVER copied and NEVER placed on `LEAN_PATH`. External disk `.lean` files are NEVER re-read.
pub fn stage_admitted_leaf_base_oleans_from_sources(
    olean_dir: &Path,
    closure_sources: &BTreeMap<String, Vec<u8>>,
    leaf: LeafKernel,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
    staged_base_dir: &Path,
) -> Result<(), PccElfError> {
    let manifest = load_and_verify_leaf_oleans_manifest(olean_dir, expected_lean_binary_sha256)?;
    set_mode_checked(staged_base_dir, 0o700)?;

    for &mod_name in leaf.closure_modules() {
        let src_bytes = closure_sources.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("in-memory leaf source snapshot missing required closure module `{mod_name}`"),
            )
        })?;
        let expected_src_hash = compute_single_module_source_hash(mod_name, src_bytes);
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

        let staged_path = staged_base_dir.join(format!("{mod_name}.olean"));
        fs::write(&staged_path, &olean_bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging `{mod_name}.olean`: {e}"),
            )
        })?;
        set_mode_checked(&staged_path, 0o400)?;
    }

    set_mode_checked(staged_base_dir, 0o500)?;
    Ok(())
}

/// Copy ONLY the explicitly admitted closure `.olean` modules (`leaf.closure_modules()`, each
/// authenticated against `leaf-base-oleans-manifest.json` + optional `--expected-olean-blake3`
/// pins) from `olean_dir` into private `staged_base_dir`, then lock `staged_base_dir` to `0o500`.
///
/// Any extra/rogue `.olean` files present in `olean_dir` (e.g. `NoblePccLeaf_<tag>.olean`) are
/// NEVER copied and NEVER placed on `LEAN_PATH`.
pub fn stage_admitted_leaf_base_oleans(
    olean_dir: &Path,
    proof_dir: &Path,
    leaf: LeafKernel,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
    staged_base_dir: &Path,
) -> Result<(), PccElfError> {
    let closure_sources = read_leaf_closure_sources(proof_dir, leaf)?;
    stage_admitted_leaf_base_oleans_from_sources(
        olean_dir,
        &closure_sources,
        leaf,
        expected_lean_binary_sha256,
        trust,
        staged_base_dir,
    )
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

fn compute_shared_leaf_cache_key(
    proof_dir: &Path,
    closure_sources: &BTreeMap<String, Vec<u8>>,
    semantics_blake3: &str,
) -> String {
    let mut buf = Vec::new();
    let mut found_all = true;
    for &mod_name in ALL_LEAF_CACHE_MODULES {
        if let Some(bytes) = closure_sources.get(mod_name) {
            buf.extend_from_slice(mod_name.as_bytes());
            buf.push(0);
            buf.extend_from_slice(bytes);
            buf.push(0);
        } else {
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
    }
    if !found_all {
        // Fallback for minimal synthetic proof dirs containing only this leaf's closure.
        return semantics_blake3.to_string();
    }
    blake3_domain("noble-pcc-leaf-shared-cache/v1", &buf)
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
    let manifest_payload = format!("{manifest_json}\n");
    let tmp_manifest = crate::pcc_store_world::write_unique_exclusive_tmp(
        olean_dir,
        LEAF_BASE_OLEANS_MANIFEST_FILENAME,
        manifest_payload.as_bytes(),
    )?;
    fs::rename(&tmp_manifest, &manifest_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_manifest);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed moving leaf olean manifest into place: {e}"),
        )
    })?;
    Ok(())
}

struct EnsureLeafOleansParams<'a> {
    canon_proof_dir: &'a Path,
    closure_sources: &'a BTreeMap<String, Vec<u8>>,
    semantics_blake3: &'a str,
    leaf: LeafKernel,
    lean_bin: &'a Path,
    lean_binary_sha256: &'a str,
    explicit_olean_dir: Option<&'a Path>,
    sandbox: &'a LeafSandbox,
    trust: &'a LeanTrustOptions,
}

fn ensure_leaf_closure_oleans(
    params: EnsureLeafOleansParams<'_>,
) -> Result<(BTreeMap<String, VerifiedOleanBytes>, bool), PccElfError> {
    let EnsureLeafOleansParams {
        canon_proof_dir,
        closure_sources,
        semantics_blake3,
        leaf,
        lean_bin,
        lean_binary_sha256,
        explicit_olean_dir,
        sandbox,
        trust,
    } = params;
    let olean_dir = match explicit_olean_dir {
        Some(p) => {
            fs::create_dir_all(p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating olean dir {}: {e}", p.display()),
                )
            })?;
            fs::canonicalize(p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed canonicalizing olean dir {}: {e}", p.display()),
                )
            })?
        }
        None => {
            let root = resolve_private_olean_cache_root()?;
            let shared_key =
                compute_shared_leaf_cache_key(canon_proof_dir, closure_sources, semantics_blake3);
            let lean_tag = &lean_binary_sha256[..lean_binary_sha256.len().min(12)];
            let dir = root.join(format!("leaf_v1_{}_{lean_tag}", &shared_key[..16]));
            fs::create_dir_all(&dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating private olean cache dir {}: {e}", dir.display()),
                )
            })?;
            set_mode_checked(&dir, 0o700)?;
            fs::canonicalize(&dir).unwrap_or(dir)
        }
    };

    let manifest_path = olean_dir.join(LEAF_BASE_OLEANS_MANIFEST_FILENAME);
    let has_manifest = fs::symlink_metadata(&manifest_path).is_ok();
    let has_any_existing_olean = leaf
        .closure_modules()
        .iter()
        .any(|m| fs::symlink_metadata(olean_dir.join(format!("{m}.olean"))).is_ok());

    if trust.require_pinned_oleans && trust.expected_olean_blake3.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
            "pinned .olean verification required (--require-pinned-oleans), but no --expected-olean-blake3 pins were supplied",
        ));
    }

    if !has_manifest && has_any_existing_olean {
        if explicit_olean_dir.is_some()
            && !trust.require_pinned_oleans
            && !trust.allow_unpinned_base_cache
        {
            return Err(PccElfError::new(
                "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN",
                format!(
                    "refusing unpinned warm --olean-dir `{}` pre-elaboration; pass an empty --olean-dir for a clean cold build, supply --require-pinned-oleans --expected-olean-blake3 <MOD=HEX,...>, or pass --allow-unpinned-base-cache for downgraded unpinned-dev diagnostics",
                    olean_dir.display()
                ),
            ));
        }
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

    // Pre-elaboration base-cache authentication (R11 P1 #3):
    // Any warm module already present for this leaf MUST have an external pin under
    // `--require-pinned-oleans --expected-olean-blake3`; otherwise refuse explicit `--olean-dir`
    // pre-elaboration (`E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN`) unless `--allow-unpinned-base-cache`
    // diagnostic opt-in is passed (which downgrades `base_oleans_authenticated = false`), or
    // rebuild cold from pinned `sandbox.src_snapshot` on the default private cache.
    let warm_modules_for_leaf: Vec<&str> = leaf
        .closure_modules()
        .iter()
        .copied()
        .filter(|m| module_oleans.contains_key(*m))
        .collect();
    let all_warm_modules_externally_pinned = trust.require_pinned_oleans
        && warm_modules_for_leaf
            .iter()
            .all(|m| trust.expected_olean_blake3.contains_key(*m));
    let mut base_oleans_authenticated = true;
    if !warm_modules_for_leaf.is_empty() && !all_warm_modules_externally_pinned {
        if explicit_olean_dir.is_some() {
            if !trust.allow_unpinned_base_cache {
                return Err(PccElfError::new(
                    "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN",
                    format!(
                        "refusing unpinned warm --olean-dir `{}` pre-elaboration (warm module(s) lack external --require-pinned-oleans --expected-olean-blake3 pins); pass an empty --olean-dir for a clean cold build, carry forward authenticated_base_olean_pins, or pass --allow-unpinned-base-cache for downgraded unpinned-dev diagnostics",
                        olean_dir.display()
                    ),
                ));
            }
            base_oleans_authenticated = false;
        } else if trust.allow_unpinned_base_cache {
            base_oleans_authenticated = false;
        } else {
            // Default private cache without external pins or diagnostic opt-in: force clean cold
            // build of this leaf's closure from pinned `sandbox.src_snapshot`.
            for &m in leaf.closure_modules() {
                module_oleans.remove(m);
                module_sources.remove(m);
            }
        }
    }

    let mut compiled_any = false;
    let mut snapshot_materialized = false;
    let mut verified_map: BTreeMap<String, VerifiedOleanBytes> = BTreeMap::new();
    for &mod_name in leaf.closure_modules() {
        let src_bytes = closure_sources.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("in-memory leaf source snapshot missing required closure module `{mod_name}`"),
            )
        })?;
        let expected_src_hash = compute_single_module_source_hash(mod_name, src_bytes);
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        let build_stage_olean = sandbox.build_stage.join(format!("{mod_name}.olean"));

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
                        "cached `{mod_name}.olean` source digest ({recorded_src}) disagrees with pinned source snapshot ({expected_src_hash})"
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
            let verified = VerifiedOleanBytes::from_authenticated_bytes(
                olean_bytes,
                recorded_olean,
                "E_PCC_OLEAN_CACHE_TAMPERED",
                &format!("tampered cached `{mod_name}.olean`"),
            )?;
            check_leaf_pinned_olean_expectations(mod_name, verified.blake3(), trust)?;
            fs::write(&build_stage_olean, verified.as_bytes()).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed staging build dependency `{mod_name}.olean`: {e}"),
                )
            })?;
            set_mode_checked(&build_stage_olean, 0o400)?;
            verified_map.insert(mod_name.to_string(), verified);
            continue;
        }

        // Module not yet in manifest: refuse bare pre-existing `.olean` on disk when not rebuilding
        // default private cache!
        if explicit_olean_dir.is_some() && fs::symlink_metadata(&olean_path).is_ok() {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!(
                    "unmanifested bare `{mod_name}.olean` present in {}",
                    olean_dir.display()
                ),
            ));
        }

        // Materialize the exact in-memory pinned bytes into read-only `sandbox.src_snapshot`
        // (`0o400` files, `0o500` dir) once before any cold Lean compilation so external disk
        // `.lean` files are NEVER re-opened during compilation (zero-TOCTOU).
        if !snapshot_materialized {
            write_pinned_source_snapshot(
                leaf,
                closure_sources,
                semantics_blake3,
                &sandbox.src_snapshot,
            )?;
            snapshot_materialized = true;
        }
        let snapshot_src_path = sandbox.src_snapshot.join(format!("{mod_name}.lean"));

        // Compile strictly inside private `sandbox.build_stage`, read & hash into
        // `VerifiedOleanBytes` BEFORE atomically publishing a copy into shared `olean_dir`
        // (ZERO compilation inside external `olean_dir` and ZERO re-read from it!).
        let private_tmp_olean = sandbox.build_stage.join(format!(
            ".{mod_name}.olean.compile.{}.{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut cmd = Command::new(lean_bin);
        cmd.arg("-R")
            .arg(&sandbox.src_snapshot)
            .arg("-o")
            .arg(&private_tmp_olean)
            .arg(&snapshot_src_path);
        apply_scrubbed_lean_env_with_paths(
            &mut cmd,
            lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            &[sandbox.build_stage.as_path()],
        );
        let out = run_cmd_timeout(
            cmd,
            LEAF_OLEAN_BUILD_TIMEOUT_MS,
            &format!("lean -o {mod_name}.olean"),
        )?;
        if !out.success || out.exit_code != Some(0) {
            let _ = fs::remove_file(&private_tmp_olean);
            return Err(PccElfError::new(
                "E_PCC_PROOF_LIB_BUILD_FAILED",
                format!(
                    "failed compiling `{mod_name}.lean` into private sandbox build_stage (exit {:?})",
                    out.exit_code
                ),
            )
            .with_lean_details(
                out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", out.stdout, out.stderr)),
            ));
        }
        let verified = VerifiedOleanBytes::from_private_sandbox_build(&private_tmp_olean)?;
        if let Some(expected_hash) = trust
            .expected_olean_blake3
            .get(mod_name)
            .or_else(|| trust.expected_olean_blake3.get(&format!("{mod_name}.olean")))
        {
            if !verified.blake3().eq_ignore_ascii_case(expected_hash.trim()) {
                let _ = fs::remove_file(&private_tmp_olean);
                return Err(PccElfError::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "cold-built module `{mod_name}.olean` BLAKE3 ({}) disagrees with pinned expected BLAKE3 ({})",
                        verified.blake3(),
                        expected_hash.trim()
                    ),
                ));
            }
        }
        fs::rename(&private_tmp_olean, &build_stage_olean).map_err(|e| {
            let _ = fs::remove_file(&private_tmp_olean);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging compiled dependency `{mod_name}.olean`: {e}"),
            )
        })?;
        set_mode_checked(&build_stage_olean, 0o400)?;

        // Atomically publish a COPY of the already-verified private bytes into `olean_dir`
        // via exclusive `create_new(true)` temp file + `sync_all()` + rename (R12 P1 #2).
        let pub_tmp = crate::pcc_store_world::write_unique_exclusive_tmp(
            &olean_dir,
            &format!("{mod_name}.olean"),
            verified.as_bytes(),
        )?;
        fs::rename(&pub_tmp, &olean_path).map_err(|e| {
            let _ = fs::remove_file(&pub_tmp);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed moving `{mod_name}.olean` into place: {e}"),
            )
        })?;
        module_sources.insert(mod_name.to_string(), expected_src_hash);
        module_oleans.insert(mod_name.to_string(), verified.blake3().to_string());
        verified_map.insert(mod_name.to_string(), verified);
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

    Ok((verified_map, base_oleans_authenticated))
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

fn validate_leanchecker_paranoid_output(
    mod_name: &str,
    stdout: &str,
    stderr: &str,
) -> Result<(), String> {
    let expected_sentinel = format!("replaying {mod_name} with --fresh");
    if !stdout.contains(&expected_sentinel) {
        return Err(format!(
            "missing expected leanchecker-paranoid sentinel `{expected_sentinel}`"
        ));
    }
    let combined_lower = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for forbidden in [
        "error:",
        "unknown module",
        "unknown constant",
        "unknown declaration",
        "panic",
    ] {
        if combined_lower.contains(forbidden) {
            return Err(format!(
                "leanchecker-paranoid output contained unexpected diagnostic `{forbidden}`"
            ));
        }
    }
    Ok(())
}

fn classify_leaf_lean_failure(stdout: &str, stderr: &str) -> &'static str {
    let combined = format!("{stdout}\n{stderr}");
    let lower = combined.to_ascii_lowercase();
    let is_non_mismatch_err = lower.contains("unknown module")
        || lower.contains("unknown constant")
        || lower.contains("unknown identifier")
        || lower.contains("object file")
        || lower.contains("corrupt")
        || lower.contains("maximum recursion depth")
        || lower.contains("deterministic timeout")
        || lower.contains("heartbeat");
    let has_mismatch_diag =
        lower.contains("type mismatch") || lower.contains("definitionally equal");
    if !is_non_mismatch_err && has_mismatch_diag {
        "E_PCC_LEAF_BYTES_MISMATCH"
    } else {
        "E_PCC_LEAN_CHECK_FAILED"
    }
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
    if let Err(reason) =
        validate_leanchecker_paranoid_output(mod_name, &par_out.stdout, &par_out.stderr)
    {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "leanchecker-paranoid --fresh sentinel/diagnostic check failed for `{mod_name}`: {reason}"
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
    let expected_leaf_manifest_pin = validate_leaf_manifest_write_gate(
        args.write_leaf_manifest.as_deref(),
        args.expected_leaf_manifest_blake3.as_deref(),
    )?;
    match (
        args.write_leaf_manifest.as_deref(),
        args.out_path.as_deref(),
    ) {
        (Some(manifest_path), Some(out_path)) => {
            let _ = reject_aliased_manifest_output_paths_resolved(
                manifest_path,
                out_path,
                "--write-leaf-manifest",
                "--out",
            )?;
        }
        (Some(manifest_path), None) => {
            let _ = resolve_output_path_strict(manifest_path)?;
        }
        (None, Some(out_path)) => {
            let _ = resolve_output_path_strict(out_path)?;
        }
        (None, None) => {}
    }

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

    // 2. Canonicalize `proof_dir` before switching cwd into sandbox, read EVERY closure module
    //    into memory ONCE (zero-TOCTOU), and verify pinned Lean 4.35 toolchain + full transitive
    //    closure BLAKE3 pin on those exact in-memory bytes.
    let canonical_proof_dir = canonicalize_leaf_proof_dir(&args.proof_dir)?;
    let verified_tc = resolve_and_verify_lean_toolchain(&args.lean_bin, &args.trust)?;
    let closure_sources = read_leaf_closure_sources(&canonical_proof_dir, args.leaf)?;
    let semantics_blake3 =
        compute_leaf_semantics_blake3_from_sources(args.leaf, &closure_sources)?;
    let semantics_pinned = verify_leaf_semantics_pin(args.leaf, &semantics_blake3, &args.trust)?;
    let ssa_blake3 = compute_leaf_ssa_blake3(args.leaf, &semantics_blake3);

    let extraction_mode = Some(match &args.target {
        LeafElfTarget::Vaddr(_) => LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string(),
        LeafElfTarget::Symbol(_) => LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL.to_string(),
    });

    // 3. Execute verification FIRST (ZERO manifest/receipt side effects until AFTER verification succeeds!).
    //    Release-eligible runs execute exclusively through `ReleaseChecker::certify(BoundObligation::for_leaf(...))`.
    let (
        trust_model,
        stmt_blake3,
        lean_ms,
        axioms,
        base_olean_pins,
        authenticated_base_olean_pins,
        independent_kernel_recheck,
        release_receipt_blake3,
        release_receipt,
        release_certified,
    ) = if args.independent_kernel && semantics_pinned {
        if let CustodyMode::PinnedRelease(pinned_tc) =
            PinnedToolchain::classify(&verified_tc.lean_bin, &args.trust)?
        {
            // CLI `--expected-olean-blake3` can NEVER override compiled-in `ReleaseBasePin`.
            if !args.trust.expected_olean_blake3.is_empty() {
                let compiled_pin =
                    ReleaseBasePin::for_approved_closure(ApprovedSourceClosure::Leaf(args.leaf))
                        .ok_or_else(|| {
                            PccElfError::new(
                                "E_RELEASE_BASE_UNAUTHENTICATED",
                                "missing compiled-in ReleaseBasePin for leaf closure",
                            )
                        })?;
                compiled_pin.reject_conflicting_cli_pins(&args.trust.expected_olean_blake3)?;
            }

            let obligation = BoundObligation::for_leaf(
                args.leaf,
                &fn_name,
                &extracted_bytes,
                &canonical_proof_dir,
            )?;
            let checker =
                ReleaseChecker::new(pinned_tc, args.timeout_ms, args.olean_dir.clone());
            let evidence = checker.certify(obligation)?;
            let release_receipt = ReleaseReceipt::from_evidence(&evidence);

            let pins = evidence.base_olean_pins().clone();
            let ind_report = LeafIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: evidence.nanoda_ms(),
                nanoda_declarations_checked: evidence.nanoda_declarations_checked(),
                nanoda_stack_size_bytes: evidence.nanoda_stack_size_bytes(),
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: evidence.leanchecker_paranoid_ms(),
                leanchecker_paranoid_sha256: evidence.leanchecker_paranoid_sha256().to_string(),
                leanexport_ms: evidence.leanexport_ms(),
                exported_bytes: evidence.exported_bytes(),
                export_blake3: evidence.export_blake3_hex(),
                export_format_version: evidence.export_format_version().to_string(),
                axioms: evidence.axioms().to_vec(),
                leanexport_sha256: evidence.leanexport_sha256().to_string(),
                nanoda_sha256: evidence.nanoda_sha256().to_string(),
            };
            let release_trust_model = release_receipt.trust_model().to_string();
            let release_receipt_b3 = release_receipt.receipt_blake3().to_string();
            (
                release_trust_model,
                evidence.stmt_blake3().to_string(),
                evidence.lean_ms(),
                evidence.axioms().to_vec(),
                pins.clone(),
                Some(pins),
                Some(ind_report),
                Some(release_receipt_b3),
                Some(release_receipt),
                true,
            )
        } else {
            // Non-release custody (dev / unpinned flags) -> DevDiagnostic ONLY!
            let sandbox = LeafSandbox::create(args.leaf.canonical_name())?;
            let (verified_base_oleans, base_oleans_authenticated) =
                ensure_leaf_closure_oleans(EnsureLeafOleansParams {
                    canon_proof_dir: &canonical_proof_dir,
                    closure_sources: &closure_sources,
                    semantics_blake3: &semantics_blake3,
                    leaf: args.leaf,
                    lean_bin: &verified_tc.lean_bin,
                    lean_binary_sha256: &verified_tc.lean_binary_sha256,
                    explicit_olean_dir: args.olean_dir.as_deref(),
                    sandbox: &sandbox,
                    trust: &args.trust,
                })?;
            let base_olean_pins: BTreeMap<String, String> = verified_base_oleans
                .iter()
                .map(|(m, v)| (m.clone(), v.blake3().to_string()))
                .collect();
            let authenticated_base_olean_pins = compute_leaf_authenticated_base_olean_pins(
                &base_olean_pins,
                base_oleans_authenticated,
                semantics_pinned,
                &args.trust,
                &verified_tc.lean_binary_sha256,
            );
            stage_admitted_leaf_base_oleans_from_verified(
                args.leaf,
                &verified_base_oleans,
                &sandbox.staged_base,
            )?;

            let lean_source = render_leaf_verification_lean(args.leaf, &extracted_bytes);
            let stmt_blake3 = compute_leaf_stmt_blake3(&lean_source);
            let mod_name = format!("NoblePccLeaf_{}", args.leaf.canonical_name());
            let lean_file = sandbox.src.join(format!("{mod_name}.lean"));
            let mod_olean = sandbox.out_olean.join(format!("{mod_name}.olean"));
            fs::write(&lean_file, &lean_source).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed writing consumer leaf Lean module: {e}"),
                )
            })?;
            set_mode_checked(&lean_file, 0o400)?;

            let olean_paths = build_leaf_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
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
            set_mode_checked(&lean_file, 0o600)?;
            if !lean_out.success || lean_out.exit_code != Some(0) {
                let err_code = classify_leaf_lean_failure(&lean_out.stdout, &lean_out.stderr);
                let msg = if err_code == "E_PCC_LEAF_BYTES_MISMATCH" {
                    format!(
                        "pinned Lean 4.35 rejected leaf `{}` byte equality check (exit {:?})",
                        args.leaf.canonical_name(),
                        lean_out.exit_code
                    )
                } else {
                    format!(
                        "pinned Lean 4.35 failed checking leaf `{}` verification module (exit {:?})",
                        args.leaf.canonical_name(),
                        lean_out.exit_code
                    )
                };
                return Err(PccElfError::new(err_code, msg).with_lean_details(
                    lean_out.elapsed_ms,
                    Vec::new(),
                    Some(format!("{}\n{}", lean_out.stdout, lean_out.stderr)),
                ));
            }
            let thm_axioms = parse_and_validate_pure_kernel_axioms(
                &lean_out.stdout,
                args.leaf.lean_theorem_ident(),
            )?;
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
            let ind_timeout = args.timeout_ms.max(DEFAULT_LEAF_INDEPENDENT_KERNEL_TIMEOUT_MS);
            let required_roots = [args.leaf.lean_theorem_ident(), "emittedBytes_eq_proved"];
            let ind_report = run_leaf_independent_dual_kernel_recheck(
                &verified_tc.lean_bin,
                &olean_paths,
                &mod_name,
                &required_roots,
                &sandbox,
                ind_timeout,
                &args.trust,
            )?;
            let raw_trust = compute_leaf_trust_model_with_pins(
                true,
                semantics_pinned,
                base_oleans_authenticated,
                &args.trust,
                &verified_tc.lean_binary_sha256,
            );
            let honest_trust = if raw_trust == RELEASE_TRUST_MODEL {
                "unpinned-dev".to_string()
            } else {
                raw_trust
            };
            let diag = DevDiagnostic::new(
                honest_trust,
                "non-release custody run",
                "leaf",
                verified_tc.lean_binary_sha256.clone(),
            );
            (
                diag.trust_model,
                stmt_blake3,
                lean_out.elapsed_ms,
                axioms,
                base_olean_pins,
                authenticated_base_olean_pins,
                Some(ind_report),
                None,
                None,
                false,
            )
        }
    } else {
        // Non-release diagnostic path (`!args.independent_kernel` or `!semantics_pinned`):
        let sandbox = LeafSandbox::create(args.leaf.canonical_name())?;
        let (verified_base_oleans, base_oleans_authenticated) =
            ensure_leaf_closure_oleans(EnsureLeafOleansParams {
                canon_proof_dir: &canonical_proof_dir,
                closure_sources: &closure_sources,
                semantics_blake3: &semantics_blake3,
                leaf: args.leaf,
                lean_bin: &verified_tc.lean_bin,
                lean_binary_sha256: &verified_tc.lean_binary_sha256,
                explicit_olean_dir: args.olean_dir.as_deref(),
                sandbox: &sandbox,
                trust: &args.trust,
            })?;
        let base_olean_pins: BTreeMap<String, String> = verified_base_oleans
            .iter()
            .map(|(m, v)| (m.clone(), v.blake3().to_string()))
            .collect();
        let authenticated_base_olean_pins = compute_leaf_authenticated_base_olean_pins(
            &base_olean_pins,
            base_oleans_authenticated,
            semantics_pinned,
            &args.trust,
            &verified_tc.lean_binary_sha256,
        );
        stage_admitted_leaf_base_oleans_from_verified(
            args.leaf,
            &verified_base_oleans,
            &sandbox.staged_base,
        )?;

        let lean_source = render_leaf_verification_lean(args.leaf, &extracted_bytes);
        let stmt_blake3 = compute_leaf_stmt_blake3(&lean_source);
        let mod_name = format!("NoblePccLeaf_{}", args.leaf.canonical_name());
        let lean_file = sandbox.src.join(format!("{mod_name}.lean"));
        let mod_olean = sandbox.out_olean.join(format!("{mod_name}.olean"));
        fs::write(&lean_file, &lean_source).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing consumer leaf Lean module: {e}"),
            )
        })?;
        set_mode_checked(&lean_file, 0o400)?;

        let olean_paths = build_leaf_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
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
        set_mode_checked(&lean_file, 0o600)?;
        if !lean_out.success || lean_out.exit_code != Some(0) {
            let err_code = classify_leaf_lean_failure(&lean_out.stdout, &lean_out.stderr);
            let msg = if err_code == "E_PCC_LEAF_BYTES_MISMATCH" {
                format!(
                    "pinned Lean 4.35 rejected leaf `{}` byte equality check (exit {:?})",
                    args.leaf.canonical_name(),
                    lean_out.exit_code
                )
            } else {
                format!(
                    "pinned Lean 4.35 failed checking leaf `{}` verification module (exit {:?})",
                    args.leaf.canonical_name(),
                    lean_out.exit_code
                )
            };
            return Err(PccElfError::new(err_code, msg).with_lean_details(
                lean_out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", lean_out.stdout, lean_out.stderr)),
            ));
        }

        let thm_axioms = parse_and_validate_pure_kernel_axioms(
            &lean_out.stdout,
            args.leaf.lean_theorem_ident(),
        )?;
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
        let raw_trust = compute_leaf_trust_model_with_pins(
            args.independent_kernel,
            semantics_pinned,
            base_oleans_authenticated,
            &args.trust,
            &verified_tc.lean_binary_sha256,
        );
        let honest_trust = if raw_trust == RELEASE_TRUST_MODEL {
            "unpinned-dev".to_string()
        } else {
            raw_trust
        };
        let diag = DevDiagnostic::new(
            honest_trust,
            "non-release custody or single-kernel run",
            "leaf",
            verified_tc.lean_binary_sha256.clone(),
        );
        (
            diag.trust_model,
            stmt_blake3,
            lean_out.elapsed_ms,
            axioms,
            base_olean_pins,
            authenticated_base_olean_pins,
            independent_kernel_recheck,
            None,
            None,
            false,
        )
    };

    // 4. Side-effect publication (`--write-leaf-manifest` and `--out`) happens STRICTLY AFTER
    //    `ReleaseChecker::certify` (or diagnostic check) has succeeded!
    let mut committed_manifest_path: Option<ResolvedOutputPath> = None;
    let mut verified_out_path: Option<ResolvedOutputPath> = None;
    let leaf_manifest_blake3 = if let (Some(ref manifest_path), Some(ref expected_pin)) =
        (&args.write_leaf_manifest, &expected_leaf_manifest_pin)
    {
        let resolved_manifest = if let Some(ref out_path) = args.out_path {
            let (rm, ro) = reject_aliased_manifest_output_paths_resolved(
                manifest_path,
                out_path,
                "--write-leaf-manifest",
                "--out",
            )?;
            verified_out_path = Some(ro);
            rm
        } else {
            resolve_output_path_strict(manifest_path)?
        };
        let strict_ind_ok = release_certified
            && release_receipt_blake3.is_some()
            && release_receipt.is_some()
            && trust_model == RELEASE_TRUST_MODEL;
        let export_blake3 = if strict_ind_ok {
            independent_kernel_recheck
                .as_ref()
                .map(|ind| ind.export_blake3.clone())
        } else {
            None
        };
        let committed_b3 = publish_leaf_provenance_manifest(
            &resolved_manifest,
            expected_pin,
            PinnedLeafProvenanceEntry {
                leaf_name: args.leaf.canonical_name().to_string(),
                stmt_blake3: stmt_blake3.clone(),
                semantics_blake3: semantics_blake3.clone(),
                independent_kernel_verified: strict_ind_ok,
                export_blake3,
            },
        )?;
        committed_manifest_path = Some(resolved_manifest);
        Some(committed_b3)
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
        extraction_mode,
        vaddr_start,
        vaddr_end,
        text_size_bytes: extracted_bytes.len(),
        text_bytes_hex,
        text_blake3,
        ssa_blake3,
        stmt_blake3,
        semantics_blake3,
        lean_binary_sha256: verified_tc.lean_binary_sha256,
        lean_ms,
        axioms,
        static_stack_bound_bytes: args.leaf.static_stack_bound_bytes(),
        base_olean_pins,
        authenticated_base_olean_pins,
        independent_kernel_recheck,
        leaf_manifest_blake3,
        release_receipt_blake3,
        release_receipt,
    };

    if let Some(ref out_path) = args.out_path {
        let final_out = match (committed_manifest_path.as_ref(), verified_out_path) {
            (Some(resolved_manifest), Some(resolved_out)) => {
                // Re-verify post-publish so a newly created symlink or hard link at `resolved_out`
                // cannot alias the just-committed manifest before writing the receipt.
                let (_, rechecked_out) = reject_aliased_manifest_output_paths_resolved(
                    resolved_manifest.path(),
                    resolved_out.path(),
                    "--write-leaf-manifest",
                    "--out",
                )?;
                rechecked_out
            }
            _ => resolve_output_path_strict(out_path)?,
        };
        write_leaf_receipt_to_resolved_path(&final_out, committed_manifest_path.as_ref(), &receipt)?;
    }

    Ok(receipt)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc_elf::PINNED_LEAN_435_BINARY_SHA256;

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
    fn all_six_canonical_leaf_text_hex_have_exact_expected_lengths() {
        for &leaf in LeafKernel::ALL {
            let hex = canonical_leaf_text_hex(leaf);
            let decoded = noble_ssa::nssa_call_ir::hex_to_bytes(hex)
                .expect("canonical leaf text hex must decode cleanly");
            assert_eq!(
                decoded.len(),
                leaf.expected_len(),
                "canonical_leaf_text_hex length mismatch for `{}`",
                leaf.canonical_name()
            );
            assert!(
                hex.bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
                "canonical_leaf_text_hex for `{}` must be lowercase hex",
                leaf.canonical_name()
            );
        }
        assert_eq!(
            noble_ssa::nssa_call_ir::hex_to_bytes(canonical_leaf_text_hex(
                LeafKernel::VirtioRxConsumeValidate
            ))
            .unwrap()
            .len(),
            119
        );
        assert_eq!(
            noble_ssa::nssa_call_ir::hex_to_bytes(canonical_leaf_text_hex(
                LeafKernel::VirtioRxRecycleAvail
            ))
            .unwrap()
            .len(),
            84
        );
        assert_eq!(
            noble_ssa::nssa_call_ir::hex_to_bytes(canonical_leaf_text_hex(
                LeafKernel::VirtioTxReclaimUsed
            ))
            .unwrap()
            .len(),
            96
        );
        assert_eq!(
            noble_ssa::nssa_call_ir::hex_to_bytes(canonical_leaf_text_hex(
                LeafKernel::VirtioTxSubmitAvail
            ))
            .unwrap()
            .len(),
            84
        );
    }

    #[test]
    fn nssa3c_virtio_tx_leaves_parse_pin_and_render_statements() {
        let proof_dir =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");

        let tx_reclaim =
            LeafKernel::parse_cli("virtio_tx_reclaim_used").expect("parse virtio_tx_reclaim_used");
        assert_eq!(tx_reclaim, LeafKernel::VirtioTxReclaimUsed);
        assert_eq!(tx_reclaim.canonical_name(), "virtio_tx_reclaim_used");
        assert_eq!(tx_reclaim.expected_len(), 96);
        assert_eq!(tx_reclaim.lean_module(), "X86_64VirtioTxSem");
        assert_eq!(
            tx_reclaim.lean_bytes_ident(),
            "X86_64VirtioTxSem.virtioTxReclaimUsedBytes"
        );
        assert_eq!(
            tx_reclaim.lean_theorem_ident(),
            "X86_64VirtioTxSem.virtio_tx_reclaim_used_sound"
        );
        assert_eq!(
            tx_reclaim.closure_modules(),
            &[
                "NobleMemSem",
                "X86_64MemSem",
                "X86_64LoopInv",
                "X86_64VirtioDmaSem",
                "X86_64VirtioTxSem",
            ]
        );
        let reclaim_bytes =
            hex_to_bytes(canonical_leaf_text_hex(tx_reclaim)).expect("reclaim canonical hex");
        assert_eq!(reclaim_bytes.len(), 96);
        let reclaim_sem =
            compute_leaf_semantics_blake3(&proof_dir, tx_reclaim).expect("reclaim closure hash");
        assert_eq!(reclaim_sem, PINNED_LEAF_CLOSURE_VIRTIO_TX_RECLAIM_USED);
        assert!(verify_leaf_semantics_pin(tx_reclaim, &reclaim_sem, &LeanTrustOptions::default()).unwrap());
        let reclaim_lean = render_leaf_verification_lean(tx_reclaim, &reclaim_bytes);
        assert!(reclaim_lean.contains("import X86_64VirtioTxSem"));
        assert!(reclaim_lean.contains("def emittedBytes_virtio_tx_reclaim_used : List UInt8 :="));
        assert!(reclaim_lean.contains(
            "theorem emittedBytes_eq_proved : emittedBytes_virtio_tx_reclaim_used = X86_64VirtioTxSem.virtioTxReclaimUsedBytes := rfl"
        ));
        assert!(reclaim_lean.contains("#print axioms X86_64VirtioTxSem.virtio_tx_reclaim_used_sound"));

        let tx_submit =
            LeafKernel::parse_cli("virtio_tx_submit_avail").expect("parse virtio_tx_submit_avail");
        assert_eq!(tx_submit, LeafKernel::VirtioTxSubmitAvail);
        assert_eq!(tx_submit.canonical_name(), "virtio_tx_submit_avail");
        assert_eq!(tx_submit.expected_len(), 84);
        assert_eq!(tx_submit.lean_module(), "X86_64VirtioTxSem");
        assert_eq!(
            tx_submit.lean_bytes_ident(),
            "X86_64VirtioTxSem.virtioTxSubmitAvailBytes"
        );
        assert_eq!(
            tx_submit.lean_theorem_ident(),
            "X86_64VirtioTxSem.virtio_tx_submit_avail_sound"
        );
        assert_eq!(
            tx_submit.closure_modules(),
            &[
                "NobleMemSem",
                "X86_64MemSem",
                "X86_64LoopInv",
                "X86_64VirtioDmaSem",
                "X86_64VirtioTxSem",
            ]
        );
        let submit_bytes =
            hex_to_bytes(canonical_leaf_text_hex(tx_submit)).expect("submit canonical hex");
        assert_eq!(submit_bytes.len(), 84);
        let submit_sem =
            compute_leaf_semantics_blake3(&proof_dir, tx_submit).expect("submit closure hash");
        assert_eq!(submit_sem, PINNED_LEAF_CLOSURE_VIRTIO_TX_SUBMIT_AVAIL);
        assert!(verify_leaf_semantics_pin(tx_submit, &submit_sem, &LeanTrustOptions::default()).unwrap());
        let submit_lean = render_leaf_verification_lean(tx_submit, &submit_bytes);
        assert!(submit_lean.contains("import X86_64VirtioTxSem"));
        assert!(submit_lean.contains("def emittedBytes_virtio_tx_submit_avail : List UInt8 :="));
        assert!(submit_lean.contains(
            "theorem emittedBytes_eq_proved : emittedBytes_virtio_tx_submit_avail = X86_64VirtioTxSem.virtioTxSubmitAvailBytes := rfl"
        ));
        assert!(submit_lean.contains("#print axioms X86_64VirtioTxSem.virtio_tx_submit_avail_sound"));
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
            compute_leaf_trust_model(true, false, PINNED_LEAN_435_BINARY_SHA256, true, false),
            "unpinned-dev"
        );
        assert_eq!(
            compute_leaf_trust_model(true, true, PINNED_LEAN_435_BINARY_SHA256, false, false),
            RELEASE_TRUST_MODEL
        );
        assert_eq!(
            compute_leaf_trust_model(false, true, PINNED_LEAN_435_BINARY_SHA256, false, false),
            "lean4.35-only"
        );
        // Custom Lean binary SHA-256 (e.g. via --expected-lean-sha256) MUST downgrade honestly to unpinned-dev!
        let custom_lean_sha = blake3::hash(b"custom-lean-binary").to_hex().to_string();
        assert_eq!(
            compute_leaf_trust_model(true, true, &custom_lean_sha, false, false),
            "unpinned-dev"
        );
        assert_eq!(
            compute_leaf_trust_model(false, true, &custom_lean_sha, false, false),
            "unpinned-dev"
        );
        assert_eq!(
            compute_leaf_trust_model(true, true, PINNED_LEAN_435_BINARY_SHA256, false, true),
            "unpinned-dev"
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

        // R11 P1 #3: Pre-elaboration unpinned warm `--olean-dir` enforcement in `ensure_leaf_closure_oleans`!
        let closure_sources = read_leaf_closure_sources(&proof_dir, leaf).unwrap();
        let sem_b3 = compute_leaf_semantics_blake3_from_sources(leaf, &closure_sources).unwrap();
        let sandbox = LeafSandbox::create("r11_leaf_base_cache").unwrap();

        // Restore valid X86_64Fnv1aSem.olean first (we'll test tamper after)
        let err_unpinned = ensure_leaf_closure_oleans(EnsureLeafOleansParams {
            canon_proof_dir: &proof_dir,
            closure_sources: &closure_sources,
            semantics_blake3: &sem_b3,
            leaf,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            explicit_olean_dir: Some(&olean_dir),
            sandbox: &sandbox,
            trust: &LeanTrustOptions::default(),
        })
        .expect_err("unpinned warm --olean-dir MUST fail closed pre-elaboration by default");
        assert_eq!(err_unpinned.code, "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN");

        let diag_trust = LeanTrustOptions {
            allow_unpinned_base_cache: true,
            ..LeanTrustOptions::default()
        };
        let (_hit_map, hit_auth) = ensure_leaf_closure_oleans(EnsureLeafOleansParams {
            canon_proof_dir: &proof_dir,
            closure_sources: &closure_sources,
            semantics_blake3: &sem_b3,
            leaf,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            explicit_olean_dir: Some(&olean_dir),
            sandbox: &sandbox,
            trust: &diag_trust,
        })
        .expect("warm manifested cache hits under --allow-unpinned-base-cache");
        assert!(
            !hit_auth,
            "unpinned warm cache under --allow-unpinned-base-cache MUST report base_oleans_authenticated=false"
        );
        assert_eq!(
            compute_leaf_trust_model_with_pins(
                true,
                true,
                hit_auth,
                &diag_trust,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert!(
            compute_leaf_authenticated_base_olean_pins(
                &mod_oleans,
                hit_auth,
                true,
                &diag_trust,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_none(),
            "unpinned warm leaf cache MUST emit authenticated_base_olean_pins: None"
        );

        let pinned_trust = LeanTrustOptions {
            expected_olean_blake3: mod_oleans.clone(),
            require_pinned_oleans: true,
            ..LeanTrustOptions::default()
        };
        let sandbox_pinned = LeafSandbox::create("r11_leaf_base_cache_pinned").unwrap();
        let (_pinned_map, pinned_auth) = ensure_leaf_closure_oleans(EnsureLeafOleansParams {
            canon_proof_dir: &proof_dir,
            closure_sources: &closure_sources,
            semantics_blake3: &sem_b3,
            leaf,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            explicit_olean_dir: Some(&olean_dir),
            sandbox: &sandbox_pinned,
            trust: &pinned_trust,
        })
        .expect("externally pinned warm leaf cache passes");
        assert!(pinned_auth);
        assert!(
            compute_leaf_authenticated_base_olean_pins(
                &mod_oleans,
                pinned_auth,
                true,
                &pinned_trust,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_some()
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

    #[test]
    fn leaf_staged_base_excludes_rogue_oleans_and_orders_lean_path_out_first() {
        let tmp = std::env::temp_dir().join(format!(
            "noble_leaf_stage_test_{}_{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let proof_dir = tmp.join("proofs");
        let olean_dir = tmp.join("oleans");
        fs::create_dir_all(&proof_dir).unwrap();
        fs::create_dir_all(&olean_dir).unwrap();

        let lean_sha = blake3::hash(b"pinned-lean-sha-stage").to_hex().to_string();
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
        write_leaf_oleans_manifest_atomic(&olean_dir, &lean_sha, mod_sources, mod_oleans).unwrap();

        // Drop a rogue `NoblePccLeaf_fnv1a_hash_u8.olean` + extra `RogueShadow.olean` into `--olean-dir`!
        fs::write(
            olean_dir.join("NoblePccLeaf_fnv1a_hash_u8.olean"),
            b"ROGUE_CONSUMER_SHADOW_OLEAN",
        )
        .unwrap();
        fs::write(olean_dir.join("RogueShadow.olean"), b"ROGUE_EXTRA_OLEAN").unwrap();

        let sandbox = LeafSandbox::create("stage_test").unwrap();
        stage_admitted_leaf_base_oleans(
            &olean_dir,
            &proof_dir,
            leaf,
            &lean_sha,
            &LeanTrustOptions::default(),
            &sandbox.staged_base,
        )
        .expect("stage admitted leaf closure oleans");

        // (a) Rogue `.olean` files MUST NEVER be staged into `staged_base`!
        let mut staged_names: Vec<String> = fs::read_dir(&sandbox.staged_base)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().to_string())
            .collect();
        staged_names.sort();
        let mut expected_names: Vec<String> = leaf
            .closure_modules()
            .iter()
            .map(|m| format!("{m}.olean"))
            .collect();
        expected_names.sort();
        assert_eq!(staged_names, expected_names);
        assert!(!sandbox
            .staged_base
            .join("NoblePccLeaf_fnv1a_hash_u8.olean")
            .exists());
        assert!(!sandbox.staged_base.join("RogueShadow.olean").exists());

        #[cfg(unix)]
        {
            let mode = fs::metadata(&sandbox.staged_base).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o500, "staged_base must be locked 0o500 read-only");
        }

        // (b) `LEAN_PATH` MUST place `sandbox.out_olean` FIRST, followed by `sandbox.staged_base`,
        //     and NEVER include raw `olean_dir`!
        let paths = build_leaf_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
        assert_eq!(paths[0], sandbox.out_olean.as_path());
        assert_eq!(paths[1], sandbox.staged_base.as_path());
        assert!(!paths.contains(&olean_dir.as_path()));

        // (c) Relative `verification/gpu-lower/proofs` resolves cleanly to an absolute canonical path!
        let rel_proof_dir = Path::new("../../verification/gpu-lower/proofs");
        let canon = canonicalize_leaf_proof_dir(rel_proof_dir)
            .expect("relative proof_dir must canonicalize cleanly");
        assert!(canon.is_absolute());
        assert!(canon.join("X86_64Fnv1aSem.lean").is_file());

        // (d) `leanchecker-paranoid` sentinel & Lean failure classification checks:
        validate_leanchecker_paranoid_output(
            "NoblePccLeaf_fnv1a_hash_u8",
            "replaying NoblePccLeaf_fnv1a_hash_u8 with --fresh\n",
            "",
        )
        .expect("valid paranoid sentinel passes");
        assert!(validate_leanchecker_paranoid_output("NoblePccLeaf_fnv1a_hash_u8", "", "").is_err());
        assert!(validate_leanchecker_paranoid_output(
            "NoblePccLeaf_fnv1a_hash_u8",
            "replaying OtherMod with --fresh\n",
            "",
        )
        .is_err());
        assert!(validate_leanchecker_paranoid_output(
            "NoblePccLeaf_fnv1a_hash_u8",
            "replaying NoblePccLeaf_fnv1a_hash_u8 with --fresh\n",
            "error: unknown declaration",
        )
        .is_err());

        assert_eq!(
            classify_leaf_lean_failure(
                "",
                "error: Type mismatch\n  rfl\nhas type ?m = ?m\nbut is expected to have type emittedBytes_fnv1a_hash_u8 = X86_64Fnv1aSem.fnv1aHashU8Bytes",
            ),
            "E_PCC_LEAF_BYTES_MISMATCH"
        );
        assert_eq!(
            classify_leaf_lean_failure(
                "",
                "error: The left-hand side is not definitionally equal to the right-hand side",
            ),
            "E_PCC_LEAF_BYTES_MISMATCH"
        );
        assert_eq!(
            classify_leaf_lean_failure("", "error: unknown module prefix 'X86_64Fnv1aSem'"),
            "E_PCC_LEAN_CHECK_FAILED"
        );
        assert_eq!(
            classify_leaf_lean_failure("", "error: maximum recursion depth reached"),
            "E_PCC_LEAN_CHECK_FAILED"
        );
        // Fable F8: unrelated error (e.g. maximum recursion depth) when stdout prints
        // `'emittedBytes_eq_proved' does not depend on any axioms` MUST stay E_PCC_LEAN_CHECK_FAILED!
        assert_eq!(
            classify_leaf_lean_failure(
                "'emittedBytes_eq_proved' does not depend on any axioms\n",
                "error: maximum recursion depth has been reached",
            ),
            "E_PCC_LEAN_CHECK_FAILED"
        );
        assert_eq!(
            classify_leaf_lean_failure(
                "'emittedBytes_eq_proved' does not depend on any axioms\n",
                "error: deterministic timeout",
            ),
            "E_PCC_LEAN_CHECK_FAILED"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn write_pinned_source_snapshot_writes_exact_bytes_and_refuses_divergence() {
        let leaf = LeafKernel::Fnv1aHashU8;
        let mut sources = BTreeMap::new();
        for &m in leaf.closure_modules() {
            sources.insert(
                m.to_string(),
                format!("-- exact pinned source for {m}\ndef marker_{m} : Nat := 42\n").into_bytes(),
            );
        }
        let expected_hash =
            compute_leaf_semantics_blake3_from_sources(leaf, &sources).expect("hash snapshot");
        let sandbox = LeafSandbox::create("snapshot_test").unwrap();

        write_pinned_source_snapshot(leaf, &sources, &expected_hash, &sandbox.src_snapshot)
            .expect("valid pinned source snapshot must materialize cleanly");

        // Every closure file exists with exact byte equality and 0o400 permissions, dir is 0o500.
        for &m in leaf.closure_modules() {
            let p = sandbox.src_snapshot.join(format!("{m}.lean"));
            let written = fs::read(&p).expect("read snapshotted module");
            assert_eq!(written, sources[m]);
            #[cfg(unix)]
            {
                let mode = fs::metadata(&p).unwrap().permissions().mode() & 0o777;
                assert_eq!(mode, 0o400, "snapshotted `{m}.lean` must be 0o400");
            }
        }
        #[cfg(unix)]
        {
            let dir_mode = fs::metadata(&sandbox.src_snapshot)
                .unwrap()
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(dir_mode, 0o500, "src_snapshot dir must be locked 0o500");
        }

        // Divergent bytes (e.g. 1-byte mutation vs hashed closure) MUST fail closed!
        let mut tampered = sources.clone();
        tampered
            .get_mut("X86_64Fnv1aSem")
            .unwrap()
            .extend_from_slice(b"-- evil\n");
        let sandbox2 = LeafSandbox::create("snapshot_tamper").unwrap();
        let err_div =
            write_pinned_source_snapshot(leaf, &tampered, &expected_hash, &sandbox2.src_snapshot)
                .expect_err("divergent source map must fail closed");
        assert_eq!(err_div.code, "E_PCC_SEMANTICS_PIN_MISMATCH");
        assert!(
            fs::read_dir(&sandbox2.src_snapshot)
                .unwrap()
                .next()
                .is_none(),
            "failed snapshot must not write partial files"
        );

        // Extra rogue module outside closure MUST fail closed!
        let mut with_extra = sources.clone();
        with_extra.insert("RogueExtra".to_string(), b"-- rogue\n".to_vec());
        let err_extra =
            write_pinned_source_snapshot(leaf, &with_extra, &expected_hash, &sandbox2.src_snapshot)
                .expect_err("extra rogue module outside closure must fail closed");
        assert_eq!(err_extra.code, "E_PCC_SEMANTICS_PIN_MISMATCH");
    }

    #[test]
    fn leaf_vaddr_enforces_static_pvh_no_relocation_policy() {
        fn build_custom_elf(
            e_type: u16,
            extra_phdrs: &[(u32, u32)],
            exec_paddr: u64,
            section_types: &[u32],
        ) -> Vec<u8> {
            let vaddr = 0x10_0000u64;
            let payload = vec![0x90u8; 64];
            let phoff = 64u64;
            let phentsize = 56u16;
            let phnum = (1 + extra_phdrs.len()) as u16;
            let payload_off = 0x1000usize;
            let shoff = if section_types.is_empty() {
                0u64
            } else {
                0x2000u64
            };
            let shentsize = if section_types.is_empty() { 0u16 } else { 64u16 };
            let shnum = section_types.len() as u16;
            let total_len = if section_types.is_empty() {
                payload_off + payload.len()
            } else {
                (shoff as usize) + (shnum as usize) * 64
            };
            let mut buf = vec![0u8; total_len];
            buf[0..4].copy_from_slice(&ELF_MAGIC);
            buf[4] = ELFCLASS64;
            buf[5] = ELFDATA2LSB;
            buf[6] = EV_CURRENT;
            buf[16..18].copy_from_slice(&e_type.to_le_bytes());
            buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
            buf[20..24].copy_from_slice(&1u32.to_le_bytes());
            buf[24..32].copy_from_slice(&vaddr.to_le_bytes());
            buf[32..40].copy_from_slice(&phoff.to_le_bytes());
            buf[40..48].copy_from_slice(&shoff.to_le_bytes());
            buf[52..54].copy_from_slice(&64u16.to_le_bytes());
            buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
            buf[56..58].copy_from_slice(&phnum.to_le_bytes());
            buf[58..60].copy_from_slice(&shentsize.to_le_bytes());
            buf[60..62].copy_from_slice(&shnum.to_le_bytes());

            // PHDR 0: executable PT_LOAD
            let base = phoff as usize;
            buf[base..base + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
            buf[base + 4..base + 8].copy_from_slice(&(4u32 | PF_X).to_le_bytes());
            buf[base + 8..base + 16].copy_from_slice(&(payload_off as u64).to_le_bytes());
            buf[base + 16..base + 24].copy_from_slice(&vaddr.to_le_bytes());
            buf[base + 24..base + 32].copy_from_slice(&exec_paddr.to_le_bytes());
            buf[base + 32..base + 40].copy_from_slice(&(payload.len() as u64).to_le_bytes());
            buf[base + 40..base + 48].copy_from_slice(&(payload.len() as u64).to_le_bytes());
            buf[base + 48..base + 56].copy_from_slice(&0x1000u64.to_le_bytes());

            for (idx, &(pt, pf)) in extra_phdrs.iter().enumerate() {
                let pbase = (phoff as usize) + (idx + 1) * (phentsize as usize);
                buf[pbase..pbase + 4].copy_from_slice(&pt.to_le_bytes());
                buf[pbase + 4..pbase + 8].copy_from_slice(&pf.to_le_bytes());
            }

            buf[payload_off..payload_off + payload.len()].copy_from_slice(&payload);

            for (idx, &st) in section_types.iter().enumerate() {
                let sbase = (shoff as usize) + idx * 64;
                buf[sbase + 4..sbase + 8].copy_from_slice(&st.to_le_bytes());
            }
            buf
        }

        // 1. Valid stripped static PVH ET_EXEC (e_shnum == 0, p_paddr == p_vaddr) -> PASS!
        let valid_stripped = build_custom_elf(ET_EXEC, &[], 0x10_0000, &[]);
        extract_leaf_bytes_from_elf(
            &valid_stripped,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0000),
        )
        .expect("valid stripped static PVH ET_EXEC must pass");

        // 2. Valid unstripped static PVH ET_EXEC (benign SHT_NULL + SHT_PROGBITS) -> PASS!
        let valid_unstripped = build_custom_elf(ET_EXEC, &[], 0x10_0000, &[0, 1, 3]);
        extract_leaf_bytes_from_elf(
            &valid_unstripped,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0000),
        )
        .expect("valid unstripped static PVH ET_EXEC without relocs must pass");

        // 3. ET_DYN (3) & ET_REL (1) -> E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN!
        for bad_type in [3u16, 1u16] {
            let elf = build_custom_elf(bad_type, &[], 0x10_0000, &[]);
            let err = extract_leaf_bytes_from_elf(
                &elf,
                LeafKernel::Fnv1aHashU8,
                &LeafElfTarget::Vaddr(0x10_0000),
            )
            .expect_err("ET_DYN/ET_REL must fail closed on --vaddr");
            assert_eq!(err.code, "E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN");
        }

        // 4. PT_DYNAMIC (2) & PT_INTERP (3) -> E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN!
        for bad_ph in [PT_DYNAMIC, PT_INTERP] {
            let elf = build_custom_elf(ET_EXEC, &[(bad_ph, 4)], 0x10_0000, &[]);
            let err = extract_leaf_bytes_from_elf(
                &elf,
                LeafKernel::Fnv1aHashU8,
                &LeafElfTarget::Vaddr(0x10_0000),
            )
            .expect_err("PT_DYNAMIC/PT_INTERP must fail closed on --vaddr");
            assert_eq!(err.code, "E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN");
        }

        // 5. SHT_RELA (4), SHT_DYNAMIC (6), SHT_REL (9), SHT_RELR (19) -> E_PCC_LEAF_RELOC_FORBIDDEN!
        for bad_sh in [SHT_RELA, SHT_DYNAMIC, SHT_REL, SHT_RELR] {
            let elf = build_custom_elf(ET_EXEC, &[], 0x10_0000, &[0, 1, bad_sh]);
            let err = extract_leaf_bytes_from_elf(
                &elf,
                LeafKernel::Fnv1aHashU8,
                &LeafElfTarget::Vaddr(0x10_0000),
            )
            .expect_err("relocation/dynamic section must fail closed on --vaddr");
            assert_eq!(err.code, "E_PCC_LEAF_RELOC_FORBIDDEN");
        }

        // 6. Executable PT_LOAD with p_paddr != p_vaddr -> E_PCC_LEAF_PADDR_VADDR_MISMATCH!
        let elf_paddr_mismatch = build_custom_elf(ET_EXEC, &[], 0x20_0000, &[]);
        let err_paddr = extract_leaf_bytes_from_elf(
            &elf_paddr_mismatch,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0000),
        )
        .expect_err("p_paddr != p_vaddr must fail closed on --vaddr");
        assert_eq!(err_paddr.code, "E_PCC_LEAF_PADDR_VADDR_MISMATCH");
    }

    #[test]
    fn leaf_vaddr_rejects_non_exec_paddr_aliasing_and_accepts_disjoint_3_segment_pvh() {
        struct PtLoadSpec {
            flags: u32,
            offset: u64,
            vaddr: u64,
            paddr: u64,
            filesz: u64,
            memsz: u64,
        }

        fn build_multi_pt_load_elf(segs: &[PtLoadSpec], exec_payload: &[u8]) -> Vec<u8> {
            let phoff = 64u64;
            let phentsize = 56u16;
            let phnum = segs.len() as u16;
            let mut max_end = (phoff as usize) + segs.len() * (phentsize as usize);
            for s in segs {
                if s.filesz > 0 {
                    max_end = max_end.max((s.offset + s.filesz) as usize);
                }
            }
            let mut buf = vec![0u8; max_end.max(0x1000 + exec_payload.len())];
            buf[0..4].copy_from_slice(&ELF_MAGIC);
            buf[4] = ELFCLASS64;
            buf[5] = ELFDATA2LSB;
            buf[6] = EV_CURRENT;
            buf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
            buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
            buf[20..24].copy_from_slice(&1u32.to_le_bytes());
            buf[24..32].copy_from_slice(&segs[0].vaddr.to_le_bytes());
            buf[32..40].copy_from_slice(&phoff.to_le_bytes());
            buf[52..54].copy_from_slice(&64u16.to_le_bytes());
            buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
            buf[56..58].copy_from_slice(&phnum.to_le_bytes());

            for (idx, s) in segs.iter().enumerate() {
                let base = (phoff as usize) + idx * (phentsize as usize);
                buf[base..base + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
                buf[base + 4..base + 8].copy_from_slice(&s.flags.to_le_bytes());
                buf[base + 8..base + 16].copy_from_slice(&s.offset.to_le_bytes());
                buf[base + 16..base + 24].copy_from_slice(&s.vaddr.to_le_bytes());
                buf[base + 24..base + 32].copy_from_slice(&s.paddr.to_le_bytes());
                buf[base + 32..base + 40].copy_from_slice(&s.filesz.to_le_bytes());
                buf[base + 40..base + 48].copy_from_slice(&s.memsz.to_le_bytes());
                buf[base + 48..base + 56].copy_from_slice(&0x1000u64.to_le_bytes());
            }

            let exec_off = segs[0].offset as usize;
            buf[exec_off..exec_off + exec_payload.len()].copy_from_slice(exec_payload);
            buf
        }

        let payload = vec![0x90u8; 64];

        // (a1) Non-exec R / R|W PT_LOAD with disjoint p_vaddr whose p_paddr aliases the verified
        //      PF_X slot MUST fail closed with E_PCC_LEAF_PADDR_VADDR_MISMATCH!
        for non_exec_flags in [4u32, 4u32 | PF_W] {
            let aliasing_elf = build_multi_pt_load_elf(
                &[
                    PtLoadSpec {
                        flags: 4 | PF_X,
                        offset: 0x1000,
                        vaddr: 0x10_0000,
                        paddr: 0x10_0000,
                        filesz: 64,
                        memsz: 64,
                    },
                    PtLoadSpec {
                        flags: non_exec_flags,
                        offset: 0x2000,
                        vaddr: 0x20_0000, // disjoint vaddr
                        paddr: 0x10_0000, // aliases PF_X slot in guest physical memory!
                        filesz: 64,
                        memsz: 64,
                    },
                ],
                &payload,
            );
            let err = extract_leaf_bytes_from_elf(
                &aliasing_elf,
                LeafKernel::Fnv1aHashU8,
                &LeafElfTarget::Vaddr(0x10_0000),
            )
            .expect_err("non-exec PT_LOAD physical aliasing must fail closed");
            assert_eq!(err.code, "E_PCC_LEAF_PADDR_VADDR_MISMATCH");
        }

        // (a2) Non-exec R|W PT_LOAD with p_paddr == p_vaddr overlapping the PF_X physical range
        //      [0x10_0000, 0x10_0040) MUST fail closed with E_PCC_LEAF_PADDR_OVERLAP!
        let overlap_elf = build_multi_pt_load_elf(
            &[
                PtLoadSpec {
                    flags: 4 | PF_X,
                    offset: 0x1000,
                    vaddr: 0x10_0000,
                    paddr: 0x10_0000,
                    filesz: 64,
                    memsz: 64,
                },
                PtLoadSpec {
                    flags: 4 | PF_W,
                    offset: 0x2000,
                    vaddr: 0x10_0020,
                    paddr: 0x10_0020,
                    filesz: 64,
                    memsz: 64,
                },
            ],
            &payload,
        );
        let err_overlap = extract_leaf_bytes_from_elf(
            &overlap_elf,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0000),
        )
        .expect_err("overlapping PT_LOAD physical ranges must fail closed");
        assert_eq!(err_overlap.code, "E_PCC_LEAF_PADDR_OVERLAP");

        // (a3) Non-exec PT_LOAD whose p_paddr + p_memsz overflows u64 -> E_PCC_LEAF_PADDR_OVERLAP!
        let overflow_elf = build_multi_pt_load_elf(
            &[
                PtLoadSpec {
                    flags: 4 | PF_X,
                    offset: 0x1000,
                    vaddr: 0x10_0000,
                    paddr: 0x10_0000,
                    filesz: 64,
                    memsz: 64,
                },
                PtLoadSpec {
                    flags: 4,
                    offset: 0x2000,
                    vaddr: u64::MAX - 16,
                    paddr: u64::MAX - 16,
                    filesz: 0,
                    memsz: 64,
                },
            ],
            &payload,
        );
        let err_ovf = extract_leaf_bytes_from_elf(
            &overflow_elf,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0000),
        )
        .expect_err("overflowing PT_LOAD p_paddr + p_memsz must fail closed");
        assert_eq!(err_ovf.code, "E_PCC_LEAF_PADDR_OVERLAP");

        // (b) Valid 3-segment static PVH ELF (PF_R|PF_X, PF_R, PF_R|PF_W all having
        //     p_paddr == p_vaddr and pairwise disjoint physical ranges) PASSES cleanly!
        let valid_3seg = build_multi_pt_load_elf(
            &[
                PtLoadSpec {
                    flags: 4 | PF_X,
                    offset: 0x1000,
                    vaddr: 0x10_0000,
                    paddr: 0x10_0000,
                    filesz: 64,
                    memsz: 64,
                },
                PtLoadSpec {
                    flags: 4,
                    offset: 0x2000,
                    vaddr: 0x10_1000,
                    paddr: 0x10_1000,
                    filesz: 64,
                    memsz: 64,
                },
                PtLoadSpec {
                    flags: 4 | PF_W,
                    offset: 0x3000,
                    vaddr: 0x10_2000,
                    paddr: 0x10_2000,
                    filesz: 64,
                    memsz: 0x2000, // includes BSS tail still disjoint from 0x10_0000 & 0x10_1000
                },
            ],
            &payload,
        );
        let (name, vs, ve, out) = extract_leaf_bytes_from_elf(
            &valid_3seg,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0000),
        )
        .expect("valid 3-segment static PVH ELF must pass cleanly");
        assert_eq!(name, "fnv1a_hash_u8");
        assert_eq!(vs, 0x10_0000);
        assert_eq!(ve, 0x10_0000 + 47);
        assert_eq!(out.len(), 47);
    }

    #[test]
    fn r33_p0_static_pvh_rejects_oversized_e_phentsize() {
        // Build an otherwise completely valid static PVH ET_EXEC ELF with configurable
        // `e_phentsize` and 2 PT_LOAD segments (so stride > 56 would make QEMU's fixed
        // 56-byte `phdr[1]` read diverge from a stride-aware parser).
        let build_pvh_with_phentsize = |phentsize: u16, phnum: u16| -> Vec<u8> {
            let phoff = 64u64;
            let stride = usize::from(phentsize).max(ELF64_PHDR_SIZE);
            let min_len = (phoff as usize) + usize::from(phnum) * stride;
            let mut buf = vec![0u8; min_len.max(0x3000)];
            buf[0..4].copy_from_slice(&ELF_MAGIC);
            buf[4] = ELFCLASS64;
            buf[5] = ELFDATA2LSB;
            buf[6] = EV_CURRENT;
            buf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
            buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
            buf[20..24].copy_from_slice(&1u32.to_le_bytes());
            buf[24..32].copy_from_slice(&0x10_0000u64.to_le_bytes());
            buf[32..40].copy_from_slice(&phoff.to_le_bytes());
            buf[52..54].copy_from_slice(&64u16.to_le_bytes());
            buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
            buf[56..58].copy_from_slice(&phnum.to_le_bytes());

            // PHDR 0: executable PF_R|PF_X PT_LOAD at 0x10_0000 (file off 0x1000, len 64)
            let p0 = phoff as usize;
            buf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
            buf[p0 + 4..p0 + 8].copy_from_slice(&(4u32 | PF_X).to_le_bytes());
            buf[p0 + 8..p0 + 16].copy_from_slice(&0x1000u64.to_le_bytes());
            buf[p0 + 16..p0 + 24].copy_from_slice(&0x10_0000u64.to_le_bytes());
            buf[p0 + 24..p0 + 32].copy_from_slice(&0x10_0000u64.to_le_bytes());
            buf[p0 + 32..p0 + 40].copy_from_slice(&64u64.to_le_bytes());
            buf[p0 + 40..p0 + 48].copy_from_slice(&64u64.to_le_bytes());
            buf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

            // PHDR 1 (if phnum >= 2): disjoint PF_R|PF_W PT_LOAD at 0x10_1000 placed at stride
            if phnum >= 2 {
                let p1 = (phoff as usize) + stride;
                buf[p1..p1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
                buf[p1 + 4..p1 + 8].copy_from_slice(&(4u32 | PF_W).to_le_bytes());
                buf[p1 + 8..p1 + 16].copy_from_slice(&0x2000u64.to_le_bytes());
                buf[p1 + 16..p1 + 24].copy_from_slice(&0x10_1000u64.to_le_bytes());
                buf[p1 + 24..p1 + 32].copy_from_slice(&0x10_1000u64.to_le_bytes());
                buf[p1 + 32..p1 + 40].copy_from_slice(&64u64.to_le_bytes());
                buf[p1 + 40..p1 + 48].copy_from_slice(&64u64.to_le_bytes());
                buf[p1 + 48..p1 + 56].copy_from_slice(&0x1000u64.to_le_bytes());
            }

            buf[0x1000..0x1040].fill(0x90);
            buf
        };

        // Positive control: exact 56-byte e_phentsize succeeds cleanly.
        let valid_56 = build_pvh_with_phentsize(56, 2);
        enforce_static_pvh_vaddr_policy(&valid_56)
            .expect("exact 56-byte e_phentsize static PVH ELF must pass");
        let (_name, vs, ve, bytes) = extract_leaf_bytes_from_elf(
            &valid_56,
            LeafKernel::Fnv1aHashU8,
            &LeafElfTarget::Vaddr(0x10_0000),
        )
        .expect("exact 56-byte e_phentsize leaf extraction must pass");
        assert_eq!((vs, ve, bytes.len()), (0x10_0000, 0x10_0000 + 47, 47));

        // Negative controls: oversized (64, 128) AND undersized (0, 40, 55) e_phentsize
        // MUST fail closed with E_PCC_ELF_BAD_PHENTSIZE before iterating program headers.
        for phnum in [1u16, 2u16] {
            for bad_phentsize in [64u16, 128u16, 55u16, 40u16, 0u16] {
                let bad_elf = build_pvh_with_phentsize(bad_phentsize, phnum);
                let err_policy = enforce_static_pvh_vaddr_policy(&bad_elf).expect_err(
                    "non-56 e_phentsize must fail closed in enforce_static_pvh_vaddr_policy",
                );
                assert_eq!(
                    err_policy.code, "E_PCC_ELF_BAD_PHENTSIZE",
                    "expected E_PCC_ELF_BAD_PHENTSIZE for e_phentsize={bad_phentsize}, phnum={phnum}"
                );
                let err_extract = extract_leaf_bytes_from_elf(
                    &bad_elf,
                    LeafKernel::Fnv1aHashU8,
                    &LeafElfTarget::Vaddr(0x10_0000),
                )
                .expect_err("non-56 e_phentsize must fail closed in extract_leaf_bytes_from_elf");
                assert_eq!(
                    err_extract.code, "E_PCC_ELF_BAD_PHENTSIZE",
                    "expected E_PCC_ELF_BAD_PHENTSIZE for e_phentsize={bad_phentsize}, phnum={phnum}"
                );
            }
        }
    }

    #[test]
    fn r35_p2_4_static_pvh_rejects_non_current_e_version() {
        let valid_elf = build_minimal_exec_elf(0x10_0000, &[0x90u8; 64], 4 | PF_X);
        enforce_static_pvh_vaddr_policy(&valid_elf)
            .expect("e_version=1 static PVH ELF must pass");
        for bad_ver in [0u32, 2u32, u32::MAX] {
            let mut bad_elf = valid_elf.clone();
            bad_elf[20..24].copy_from_slice(&bad_ver.to_le_bytes());
            let err = enforce_static_pvh_vaddr_policy(&bad_elf)
                .expect_err("non-EV_CURRENT e_version MUST fail closed");
            assert_eq!(
                err.code, "E_PCC_ELF_BAD_VERSION",
                "expected E_PCC_ELF_BAD_VERSION for e_version={bad_ver}"
            );
        }
    }

    #[test]
    fn r35_p1_2_leaf_manifest_publisher_enforces_predecessor_pin_and_chaining() {
        let tmp = std::env::temp_dir().join(format!(
            "noble_r35_leaf_manifest_pub_{}_{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let manifest_path = tmp.join("leaf-manifest.json");

        // 1. Unpaired flags fail closed with `E_PCC_LEAF_MANIFEST_PIN_REQUIRED`.
        assert_eq!(
            validate_leaf_manifest_write_gate(Some(&manifest_path), None)
                .expect_err("write path without pin must fail")
                .code,
            "E_PCC_LEAF_MANIFEST_PIN_REQUIRED"
        );
        assert_eq!(
            validate_leaf_manifest_write_gate(None, Some("absent"))
                .expect_err("pin without write path must fail")
                .code,
            "E_PCC_LEAF_MANIFEST_PIN_REQUIRED"
        );
        assert_eq!(
            validate_leaf_manifest_write_gate(Some(&manifest_path), Some("not-a-hash"))
                .expect_err("malformed pin must fail")
                .code,
            "E_PCC_LEAF_MANIFEST_PIN_MISMATCH"
        );

        let mk_entry = |leaf: LeafKernel, exp_tag: &[u8]| {
            let bytes = hex_to_bytes(canonical_leaf_text_hex(leaf)).unwrap();
            let stmt = compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, &bytes));
            PinnedLeafProvenanceEntry {
                leaf_name: leaf.canonical_name().to_string(),
                stmt_blake3: stmt,
                semantics_blake3: leaf.pinned_semantics_blake3().to_string(),
                independent_kernel_verified: true,
                export_blake3: Some(blake3::hash(exp_tag).to_hex().to_string()),
            }
        };

        let e1 = mk_entry(LeafKernel::Fnv1aHashU8, b"r35:leaf:fnv1a");
        let e2 = mk_entry(LeafKernel::BytesEqAvx512, b"r35:leaf:bytes_eq");
        let wrong_hex = Blake3Hex::parse(&blake3::hash(b"r35:wrong").to_hex()).unwrap();

        // 2. Digest pin on absent file fails closed with `E_PCC_LEAF_MANIFEST_PIN_MISMATCH`.
        assert_eq!(
            publish_leaf_provenance_manifest_for_test(
                &manifest_path,
                &ExpectedManifestPin::Digest(wrong_hex.clone()),
                e1.clone(),
            )
            .expect_err("digest pin on absent file must fail")
            .code,
            "E_PCC_LEAF_MANIFEST_PIN_MISMATCH"
        );

        // 3. `absent` -> `<pin1>` succeeds and matches raw file BLAKE3.
        let pin1 = publish_leaf_provenance_manifest_for_test(
            &manifest_path,
            &ExpectedManifestPin::Absent,
            e1.clone(),
        )
        .expect("absent -> pin1 succeeds");
        let disk1 = blake3::hash(&fs::read(&manifest_path).unwrap())
            .to_hex()
            .to_string();
        assert_eq!(pin1, disk1);

        // 4. `absent` on existing file fails closed with `E_PCC_LEAF_MANIFEST_UNEXPECTED_EXISTING`.
        assert_eq!(
            publish_leaf_provenance_manifest_for_test(
                &manifest_path,
                &ExpectedManifestPin::Absent,
                e2.clone(),
            )
            .expect_err("absent on existing file must fail")
            .code,
            "E_PCC_LEAF_MANIFEST_UNEXPECTED_EXISTING"
        );

        // 5. Wrong prior digest fails closed with `E_PCC_LEAF_MANIFEST_PIN_MISMATCH`.
        assert_eq!(
            publish_leaf_provenance_manifest_for_test(
                &manifest_path,
                &ExpectedManifestPin::Digest(wrong_hex),
                e2.clone(),
            )
            .expect_err("wrong prior pin must fail")
            .code,
            "E_PCC_LEAF_MANIFEST_PIN_MISMATCH"
        );

        // 6. `<pin1>` -> `<pin2>` chains cleanly!
        let pin1_hex = Blake3Hex::parse(&pin1).unwrap();
        let pin2 = publish_leaf_provenance_manifest_for_test(
            &manifest_path,
            &ExpectedManifestPin::Digest(pin1_hex),
            e2,
        )
        .expect("pin1 -> pin2 succeeds");
        let disk2 = blake3::hash(&fs::read(&manifest_path).unwrap())
            .to_hex()
            .to_string();
        assert_eq!(pin2, disk2);
        assert_ne!(pin1, pin2);

        let loaded = crate::pcc_report::PinnedLeafProvenanceManifest::load_pinned(
            &manifest_path,
            &pin2,
        )
        .expect("chained leaf manifest loads cleanly");
        assert_eq!(loaded.entries().len(), 2);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r35_p2_2_rejects_aliased_leaf_manifest_and_out_receipt_preserving_predecessor() {
        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-r35-p2-2-leaf-alias-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        let sub = tmp.join("sub");
        fs::create_dir_all(&sub).unwrap();

        let manifest_path = tmp.join("leaf-manifest.json");
        let pred_bytes = br#"{"schema":"noble-pcc-leaf-manifest/v1","entries":[]}"#;
        fs::write(&manifest_path, pred_bytes).unwrap();
        let pred_pin = blake3::hash(pred_bytes).to_hex().to_string();

        // 1. Exact identical path alias
        let make_args = |m: PathBuf, o: PathBuf| VerifyLeafPccArgs {
            leaf: LeafKernel::Fnv1aHashU8,
            elf_path: tmp.join("nonexistent.elf"),
            target: LeafElfTarget::Symbol("fnv1a_hash_u8".to_string()),
            proof_dir: tmp.clone(),
            olean_dir: None,
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            independent_kernel: false,
            out_path: Some(o),
            write_leaf_manifest: Some(m),
            expected_leaf_manifest_blake3: Some(pred_pin.clone()),
            timeout_ms: DEFAULT_LEAF_LEAN_TIMEOUT_MS,
            trust: LeanTrustOptions::default(),
        };

        let err_same = run_verify_leaf_pcc(&make_args(manifest_path.clone(), manifest_path.clone()))
            .expect_err("identical --write-leaf-manifest and --out MUST fail closed");
        assert_eq!(err_same.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
        assert_eq!(fs::read(&manifest_path).unwrap(), pred_bytes);

        // 2. Lexical `..` alias (`sub/../leaf-manifest.json` vs `leaf-manifest.json`)
        let dotdot_out = sub.join("..").join("leaf-manifest.json");
        let err_dotdot = run_verify_leaf_pcc(&make_args(manifest_path.clone(), dotdot_out))
            .expect_err("dot-dot aliased --out MUST fail closed");
        assert_eq!(err_dotdot.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
        assert_eq!(fs::read(&manifest_path).unwrap(), pred_bytes);

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            // 3. Symlink file pointing to predecessor manifest
            let sym_out = tmp.join("out-symlink.json");
            symlink(&manifest_path, &sym_out).unwrap();
            let err_sym = run_verify_leaf_pcc(&make_args(manifest_path.clone(), sym_out))
                .expect_err("symlinked --out pointing to manifest MUST fail closed");
            assert_eq!(err_sym.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
            assert_eq!(fs::read(&manifest_path).unwrap(), pred_bytes);

            // 4. Symlinked parent directory alias
            let dir_link = tmp.join("dir-link");
            symlink(&tmp, &dir_link).unwrap();
            let err_dir_sym = run_verify_leaf_pcc(&make_args(
                manifest_path.clone(),
                dir_link.join("leaf-manifest.json"),
            ))
            .expect_err("symlinked parent dir alias MUST fail closed");
            assert_eq!(err_dir_sym.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
            assert_eq!(fs::read(&manifest_path).unwrap(), pred_bytes);

            // 5. Hard link alias
            let hard_out = tmp.join("hardlink-out.json");
            fs::hard_link(&manifest_path, &hard_out).unwrap();
            let err_hard = run_verify_leaf_pcc(&make_args(manifest_path.clone(), hard_out))
                .expect_err("hard-linked --out MUST fail closed");
            assert_eq!(err_hard.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
            assert_eq!(fs::read(&manifest_path).unwrap(), pred_bytes);

            // 6. Dangling symlink to non-existent manifest (`absent` pin)
            let fresh_manifest = tmp.join("fresh-manifest.json");
            let dangling_out = tmp.join("dangling-out.json");
            symlink(&fresh_manifest, &dangling_out).unwrap();
            let mut absent_args = make_args(fresh_manifest.clone(), dangling_out);
            absent_args.expected_leaf_manifest_blake3 = Some("absent".to_string());
            let err_dangling = run_verify_leaf_pcc(&absent_args)
                .expect_err("dangling symlink alias to absent manifest MUST fail closed");
            assert_eq!(err_dangling.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
            assert!(!fresh_manifest.exists());
        }

        // 7. Distinct destination passes the alias check cleanly
        reject_aliased_manifest_output_paths(
            &manifest_path,
            &tmp.join("distinct-receipt.json"),
            "--write-leaf-manifest",
            "--out",
        )
        .expect("distinct paths must pass alias check");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r37_p2_1_strict_filesystem_order_path_resolution_rejects_symlink_dotdot_and_loops() {
        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-r37-p2-1-strict-path-{}-{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&tmp);
        let real_dir = tmp.join("real");
        let real_deep = real_dir.join("deep");
        fs::create_dir_all(&real_deep).unwrap();
        let canon_real_dir = fs::canonicalize(&real_dir).unwrap();

        let make_args = |m: PathBuf, o: PathBuf, pin: String| VerifyLeafPccArgs {
            leaf: LeafKernel::Fnv1aHashU8,
            elf_path: tmp.join("nonexistent.elf"),
            target: LeafElfTarget::Symbol("fnv1a_hash_u8".to_string()),
            proof_dir: tmp.clone(),
            olean_dir: None,
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            independent_kernel: false,
            out_path: Some(o),
            write_leaf_manifest: Some(m),
            expected_leaf_manifest_blake3: Some(pin),
            timeout_ms: DEFAULT_LEAF_LEAN_TIMEOUT_MS,
            trust: LeanTrustOptions::default(),
        };

        // Missing parent directory and `..` after a nonexistent directory MUST fail closed.
        let err_missing_parent =
            resolve_output_path_strict(&tmp.join("does-not-exist").join("manifest.json"))
                .expect_err("nonexistent parent directory MUST fail closed");
        assert_eq!(err_missing_parent.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");
        let err_missing_dotdot = resolve_output_path_strict(
            &tmp.join("does-not-exist").join("..").join("manifest.json"),
        )
        .expect_err("`..` after nonexistent directory MUST fail closed");
        assert_eq!(err_missing_dotdot.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;

            // (a) Absent manifest with symlinked ancestor + `..` aliasing absent receipt `--out`.
            // Lexical normalization would collapse `link_to_deep/..` to `tmp/absent-manifest.json`,
            // missing the real POSIX target `tmp/real/absent-manifest.json`!
            let link_to_deep = tmp.join("link_to_deep");
            symlink(&real_deep, &link_to_deep).unwrap();

            let aliased_absent_manifest = link_to_deep.join("..").join("absent-manifest.json");
            let direct_absent_receipt = real_dir.join("absent-manifest.json");
            assert!(!direct_absent_receipt.exists());

            let resolved_m = resolve_output_path_strict(&aliased_absent_manifest)
                .expect("symlinked ancestor + `..` for absent leaf must resolve in POSIX order");
            let resolved_o = resolve_output_path_strict(&direct_absent_receipt)
                .expect("direct absent leaf inside existing dir must resolve");
            assert_eq!(
                resolved_m.path(),
                canon_real_dir.join("absent-manifest.json")
            );
            assert_eq!(resolved_m.path(), resolved_o.path());

            let err_alias_fwd = run_verify_leaf_pcc(&make_args(
                aliased_absent_manifest.clone(),
                direct_absent_receipt.clone(),
                "absent".to_string(),
            ))
            .expect_err("absent manifest via symlinked ancestor + `..` aliasing --out MUST fail");
            assert_eq!(err_alias_fwd.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
            assert!(!direct_absent_receipt.exists());

            let err_alias_rev = run_verify_leaf_pcc(&make_args(
                direct_absent_receipt.clone(),
                aliased_absent_manifest,
                "absent".to_string(),
            ))
            .expect_err("absent --out via symlinked ancestor + `..` aliasing manifest MUST fail");
            assert_eq!(err_alias_rev.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
            assert!(!direct_absent_receipt.exists());

            // Relative symlink target containing `..` pointing to absent manifest MUST also alias!
            let rel_dangling = real_deep.join("rel-dangling.json");
            symlink(Path::new("../absent-manifest.json"), &rel_dangling).unwrap();
            let err_rel_dangling = run_verify_leaf_pcc(&make_args(
                direct_absent_receipt.clone(),
                rel_dangling,
                "absent".to_string(),
            ))
            .expect_err("relative dangling symlink with `..` aliasing manifest MUST fail");
            assert_eq!(err_rel_dangling.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");

            // (b) Long dangling symlink chain (> 40 hops) AND symlink loop MUST fail closed with
            // `E_PCC_MANIFEST_PATH_UNRESOLVABLE`, while an exact 40-hop chain still resolves!
            let chain_dir = tmp.join("chain");
            fs::create_dir_all(&chain_dir).unwrap();
            let chain_leaf = chain_dir.join("target-absent.json");
            // Create 41 symlinks: hop_40 -> target-absent.json, hop_39 -> hop_40, ..., hop_0 -> hop_1.
            // Traversing from hop_1 takes 40 hops (allowed); traversing from hop_0 takes 41 hops (rejected).
            symlink(&chain_leaf, chain_dir.join("hop_40")).unwrap();
            for i in (0..40).rev() {
                symlink(
                    chain_dir.join(format!("hop_{}", i + 1)),
                    chain_dir.join(format!("hop_{i}")),
                )
                .unwrap();
            }
            let ok_40 = resolve_output_path_strict(&chain_dir.join("hop_1"))
                .expect("exact 40-hop dangling symlink chain must resolve cleanly");
            assert_eq!(
                ok_40.path(),
                fs::canonicalize(&chain_dir)
                    .unwrap()
                    .join("target-absent.json")
            );
            let err_41 = run_verify_leaf_pcc(&make_args(
                chain_dir.join("hop_0"),
                tmp.join("distinct-receipt.json"),
                "absent".to_string(),
            ))
            .expect_err("41-hop dangling symlink chain MUST fail closed");
            assert_eq!(err_41.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");

            let loop_a = chain_dir.join("loop_a");
            let loop_b = chain_dir.join("loop_b");
            symlink(&loop_b, &loop_a).unwrap();
            symlink(&loop_a, &loop_b).unwrap();
            let err_loop = run_verify_leaf_pcc(&make_args(
                tmp.join("distinct-manifest.json"),
                loop_a,
                "absent".to_string(),
            ))
            .expect_err("symlink loop in --out MUST fail closed");
            assert_eq!(err_loop.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");

            // (c) Existing predecessor preservation when symlinked ancestor + `..` aliases it.
            let existing_manifest = real_dir.join("existing-manifest.json");
            let pred_bytes = br#"{"schema":"noble-pcc-leaf-manifest/v1","entries":[]}"#;
            fs::write(&existing_manifest, pred_bytes).unwrap();
            let pred_pin = blake3::hash(pred_bytes).to_hex().to_string();

            let err_existing_alias = run_verify_leaf_pcc(&make_args(
                link_to_deep.join("..").join("existing-manifest.json"),
                existing_manifest.clone(),
                pred_pin,
            ))
            .expect_err("existing predecessor aliased via symlinked ancestor + `..` MUST fail");
            assert_eq!(err_existing_alias.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
            assert_eq!(
                fs::read(&existing_manifest).unwrap(),
                pred_bytes,
                "predecessor manifest bytes MUST remain untouched on alias rejection"
            );
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r37_p2_1_rejects_terminal_dir_semantics_and_dir_symlinks() {
        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-r37-p2-1-term-dir-{}-{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();

        let file = tmp.join("receipt.json");
        fs::write(&file, b"existing").unwrap();
        let sub_dir = tmp.join("sub");
        fs::create_dir_all(&sub_dir).unwrap();

        // Raw paths with trailing `/`, `/.`, `/..`, `.`, `..` MUST fail closed with
        // `E_PCC_MANIFEST_PATH_UNRESOLVABLE` (never stripped by `Path::components()`).
        for bad in [
            PathBuf::from(format!("{}/", file.display())),
            PathBuf::from(format!("{}/.", file.display())),
            PathBuf::from(format!("{}/..", file.display())),
            PathBuf::from(format!("{}/", sub_dir.display())),
            PathBuf::from(format!("{}/.", sub_dir.display())),
            PathBuf::from("."),
            PathBuf::from(".."),
            PathBuf::from("/"),
            sub_dir.clone(),
        ] {
            let err = resolve_output_path_strict(&bad).expect_err(&format!(
                "path `{}` with directory semantics MUST fail closed",
                bad.display()
            ));
            assert_eq!(err.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");
        }

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;

            // Terminal symlinks pointing to `file/` or `file/.` MUST fail closed!
            let sym_slash = tmp.join("sym_to_file_slash");
            let sym_dot = tmp.join("sym_to_file_dot");
            let sym_bare_dot = tmp.join("sym_to_dot");
            let sym_dir = tmp.join("sym_to_dir");
            symlink(PathBuf::from(format!("{}/", file.display())), &sym_slash).unwrap();
            symlink(PathBuf::from(format!("{}/.", file.display())), &sym_dot).unwrap();
            symlink(Path::new("."), &sym_bare_dot).unwrap();
            symlink(&sub_dir, &sym_dir).unwrap();

            for bad_sym in [&sym_slash, &sym_dot, &sym_bare_dot, &sym_dir] {
                let err = resolve_output_path_strict(bad_sym).expect_err(&format!(
                    "terminal symlink `{}` pointing to dir-semantics target MUST fail closed",
                    bad_sym.display()
                ));
                assert_eq!(err.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");
            }

            // Intermediate symlink pointing to `file/` followed by `child` or `../other` MUST fail closed!
            let err_mid_child = resolve_output_path_strict(&sym_slash.join("child"))
                .expect_err("intermediate symlink to `file/` + child MUST fail closed");
            assert_eq!(err_mid_child.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");
            let err_mid_dotdot = resolve_output_path_strict(&sym_slash.join("..").join("other.json"))
                .expect_err("intermediate symlink to `file/` + `..` MUST fail closed");
            assert_eq!(err_mid_dotdot.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");

            // Positive control: intermediate symlink pointing to `sub/` (an actual directory) + file passes!
            let sym_dir_slash = tmp.join("sym_to_dir_slash");
            symlink(PathBuf::from(format!("{}/", sub_dir.display())), &sym_dir_slash).unwrap();
            let ok = resolve_output_path_strict(&sym_dir_slash.join("out.json"))
                .expect("intermediate symlink to real directory with trailing `/` + file must resolve");
            assert_eq!(
                ok.path(),
                fs::canonicalize(&sub_dir).unwrap().join("out.json")
            );
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r37_p2_2_atomic_leaf_receipt_write_replaces_without_truncating_hardlink_and_cleans_temp() {
        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-r37-p2-2-atomic-receipt-{}-{}",
            std::process::id(),
            LEAF_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();

        let sample_receipt = VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "ok".to_string(),
            verified: true,
            trust_model: "test".to_string(),
            leaf_name: "fnv1a_hash_u8".to_string(),
            fn_name: "fnv1a_hash_u8".to_string(),
            elf_path: "/tmp/test.elf".to_string(),
            elf_blake3: "0".repeat(64),
            extraction_mode: Some("dynamic_symbol".to_string()),
            vaddr_start: 0x1000,
            vaddr_end: 0x102f,
            text_size_bytes: 47,
            text_bytes_hex: "c3".to_string(),
            text_blake3: "1".repeat(64),
            ssa_blake3: "2".repeat(64),
            stmt_blake3: "3".repeat(64),
            semantics_blake3: "4".repeat(64),
            lean_binary_sha256: "5".repeat(64),
            lean_ms: 1,
            axioms: vec!["propext".to_string()],
            static_stack_bound_bytes: 0,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // 1. Atomic temp+fsync+rename replaces destination directory entry WITHOUT modifying a
        //    pre-existing hard-linked peer inode (proving zero truncating `fs::write`).
        let peer_file = tmp.join("peer-preserved.json");
        let receipt_out = tmp.join("receipt.json");
        let original_bytes = b"ORIGINAL-INODE-MUST-STAY-INTACT";
        fs::write(&peer_file, original_bytes).unwrap();
        #[cfg(unix)]
        fs::hard_link(&peer_file, &receipt_out).unwrap();

        let resolved_out = resolve_output_path_strict(&receipt_out).unwrap();
        write_leaf_receipt_to_resolved_path(&resolved_out, None, &sample_receipt)
            .expect("atomic receipt write must succeed");
        let written: VerifyLeafPccReceipt =
            serde_json::from_str(&fs::read_to_string(&receipt_out).unwrap()).unwrap();
        assert_eq!(written, sample_receipt);
        #[cfg(unix)]
        {
            let out_mode = fs::symlink_metadata(&receipt_out)
                .unwrap()
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(
                out_mode, 0o600,
                "atomic leaf receipt temp+rename MUST publish with mode 0o600"
            );
            assert_eq!(
                fs::read(&peer_file).unwrap(),
                original_bytes,
                "atomic rename MUST NOT truncate or overwrite pre-existing hard-linked inode"
            );
        }

        // 2. Re-verification before rename fails closed on manifest alias AND leaves zero stray `.tmp.*` files!
        let manifest_path = tmp.join("manifest.json");
        let manifest_bytes = b"{\"schema\":\"noble-pcc-leaf-manifest/v1\",\"entries\":[]}";
        fs::write(&manifest_path, manifest_bytes).unwrap();
        let resolved_manifest = resolve_output_path_strict(&manifest_path).unwrap();
        let err_alias =
            write_leaf_receipt_to_resolved_path(&resolved_manifest, Some(&resolved_manifest), &sample_receipt)
                .expect_err("writing receipt to aliased manifest path MUST fail closed");
        assert_eq!(err_alias.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
        assert_eq!(fs::read(&manifest_path).unwrap(), manifest_bytes);

        let stray_tmps: Vec<_> = fs::read_dir(&tmp)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| e.file_name().to_string_lossy().contains(".tmp."))
            .collect();
        assert!(
            stray_tmps.is_empty(),
            "failed atomic receipt write MUST clean up temp file, found: {stray_tmps:?}"
        );

        // 3. R38-P2-2: Pre-rename parent `(dev, ino)` and temp `(dev, ino)` stability checks MUST
        //    succeed when unchanged and fail closed with `E_PCC_MANIFEST_PATH_UNRESOLVABLE` on
        //    any parent or temp identity drift or symlink swap.
        #[cfg(unix)]
        {
            let parent_meta = fs::symlink_metadata(&tmp).unwrap();
            let parent_id = (parent_meta.dev(), parent_meta.ino());
            let staged_tmp = tmp.join(".staged.tmp.test");
            fs::write(&staged_tmp, b"{}").unwrap();
            let tmp_meta = fs::symlink_metadata(&staged_tmp).unwrap();
            let tmp_id = (tmp_meta.dev(), tmp_meta.ino());

            verify_parent_and_temp_identity_before_rename(&tmp, parent_id, &staged_tmp, tmp_id)
                .expect("matching parent and temp (dev, ino) must pass");

            // Parent inode drift -> E_PCC_MANIFEST_PATH_UNRESOLVABLE
            let err_parent = verify_parent_and_temp_identity_before_rename(
                &tmp,
                (parent_id.0, parent_id.1.wrapping_add(1)),
                &staged_tmp,
                tmp_id,
            )
            .expect_err("parent (dev, ino) mismatch MUST fail closed");
            assert_eq!(err_parent.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");

            // Temp inode drift (e.g., replaced file) -> E_PCC_MANIFEST_PATH_UNRESOLVABLE
            let err_tmp = verify_parent_and_temp_identity_before_rename(
                &tmp,
                parent_id,
                &staged_tmp,
                (tmp_id.0, tmp_id.1.wrapping_add(1)),
            )
            .expect_err("temp (dev, ino) mismatch MUST fail closed");
            assert_eq!(err_tmp.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");

            // Symlink swapped in at temp path -> E_PCC_MANIFEST_PATH_UNRESOLVABLE
            let link_tmp = tmp.join(".staged-link.tmp.test");
            std::os::unix::fs::symlink(&staged_tmp, &link_tmp).unwrap();
            let link_meta = fs::symlink_metadata(&link_tmp).unwrap();
            let err_link = verify_parent_and_temp_identity_before_rename(
                &tmp,
                parent_id,
                &link_tmp,
                (link_meta.dev(), link_meta.ino()),
            )
            .expect_err("symlink at temp path MUST fail closed");
            assert_eq!(err_link.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn leaf_release_authority_cutover_downgrades_unpinned_and_binds_approved_closure() {
        use crate::release::custody::SourceSnapshot;

        let custom_sha = "f".repeat(64);
        let dev_trust = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_leaf_trust_model_with_pins(
                true,
                true,
                true,
                &dev_trust,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        let custom_lib = LeanTrustOptions {
            expected_libleanshared_sha256: Some(custom_sha),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_leaf_trust_model_with_pins(
                true,
                true,
                true,
                &custom_lib,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert!(PinnedToolchain::verify(Path::new("/nonexistent/lean"), &dev_trust).is_err());

        // Single-input `BoundObligation::for_leaf` derives subject + Lean module together and
        // `SourceSnapshot::materialize_approved_closure` pins the real Lean proof closure.
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
        let canonical_fnv1a_bytes = hex_to_bytes(FNV1A_TEXT_HEX).expect("valid fnv1a hex");
        let obligation = BoundObligation::for_leaf(
            LeafKernel::Fnv1aHashU8,
            "fnv1a_hash_u8",
            &canonical_fnv1a_bytes,
            &proof_dir,
        )
        .expect("BoundObligation::for_leaf must bind canonical fnv1a_hash_u8");
        assert_eq!(obligation.subject().kind_tag(), "leaf");
        assert_eq!(
            obligation.subject().artifact_blake3(),
            *blake3::hash(&canonical_fnv1a_bytes).as_bytes()
        );

        let sandbox = LeafSandbox::create("release_cutover").expect("sandbox");
        let snap = SourceSnapshot::materialize_approved_closure(
            &sandbox.root.join("approved_snap"),
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
            &proof_dir,
        )
        .expect("real proof_dir must satisfy compiled-in Leaf Fnv1aHashU8 source closure pin");
        assert_eq!(
            snap.source_closure_blake3_hex(),
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8).pinned_source_closure_blake3()
        );
        assert!(ReleaseBasePin::for_approved_closure(ApprovedSourceClosure::Leaf(
            LeafKernel::Fnv1aHashU8
        ))
        .is_some());

        #[cfg(unix)]
        {
            let _ = fs::set_permissions(
                sandbox.root.join("approved_snap"),
                fs::Permissions::from_mode(0o700),
            );
        }
    }
}
