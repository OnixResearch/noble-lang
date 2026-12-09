#![forbid(unsafe_code)]
//! Consumer-Owned Leaf-Kernel Core Primitives (`noble-pcc`).
//!
//! Core `LeafKernel` metadata, statement rendering (`render_leaf_verification_lean`), static-PVH
//! `--vaddr` policy/extraction (`enforce_static_pvh_vaddr_policy`, `extract_static_pvh_vaddr_bytes`),
//! and fail-closed manifest/path locking (`ExpectedManifestPin`, `ManifestFileLock`,
//! `ResolvedOutputPath`). The legacy `verify-leaf-pcc` CLI runner and manifest publication live in
//! `noble-pcc-legacy::pcc_leaf`.

use std::collections::VecDeque;
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
#[cfg(unix)]
use std::os::unix::fs::MetadataExt as _;
#[cfg(all(test, unix))]
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Component, Path, PathBuf};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use noble_pcc_core::elf64_loader::{
    validate_pvh_physical_placement as core_validate_pvh_physical_placement, ElfCoreError,
    PtLoadEntry,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    canonical_store_lock_path, Blake3Hex, BYTES_EQ_TEXT_HEX, FNV1A_TEXT_HEX,
    RESP_INDEX_LF_TEXT_HEX, RFC1071_CKSUM_TEXT_HEX,
};
use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_elf::{emit_lean_byte_list, read_u16_le, read_u32_le, read_u64_le};
pub use crate::pcc_elf::inspect_pure_export_closure as inspect_leaf_export_closure;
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
pub const ALL_LEAF_CACHE_MODULES: &[&str] = &[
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
pub struct ManifestFileLock {
    canon_path: PathBuf,
    lock_path: PathBuf,
}

impl ManifestFileLock {
    pub fn canon_path(&self) -> &Path {
        &self.canon_path
    }

    pub fn acquire(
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

/// Linux `MAXSYMLINKS` symlink traversal ceiling enforced fail-closed during strict POSIX
/// output-path resolution (`R37-P2-1`).
const MAX_OUTPUT_PATH_SYMLINK_HOPS: usize = 40;

/// Verified output destination resolved in strict POSIX filesystem order (`R37-P2-1`).
///
/// Private fields make it a compile error to construct a `ResolvedOutputPath` without passing
/// through [`resolve_output_path_strict`]. Both manifest publication and receipt `fs::write` bind
/// directly to this verified path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedOutputPath {
    path: PathBuf,
    dev_ino: Option<(u64, u64)>,
}

impl ResolvedOutputPath {
    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn aliases(&self, other: &Self) -> bool {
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
pub fn resolve_output_path_strict(path: &Path) -> Result<ResolvedOutputPath, PccElfError> {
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
pub fn reject_aliased_manifest_output_paths_resolved(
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
pub fn reject_aliased_manifest_output_paths(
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

pub fn slice_wx_clean_exec_vaddr<'a>(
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
pub fn extract_static_pvh_vaddr_bytes(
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




#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc_elf::{LeanSandbox, LeanTrustOptions, PINNED_LEAN_435_BINARY_SHA256};
    use crate::release::check::{classify_trust_model, BoundObligation};
    use crate::release::custody::{
        ApprovedSourceClosure, PinnedToolchain, ReleaseBasePin, SourceSnapshot,
    };
    use crate::pqc_lms::decode_hex as hex_to_bytes;

    #[test]
    fn leaf_release_authority_cutover_downgrades_unpinned_and_binds_approved_closure() {
        let custom_sha = "f".repeat(64);
        let dev_trust = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            classify_trust_model(true, true, true, true, &dev_trust, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
        let custom_lib = LeanTrustOptions {
            expected_libleanshared_sha256: Some(custom_sha),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            classify_trust_model(
                true,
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

        let sandbox = LeanSandbox::create("release_cutover").expect("sandbox");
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
