#![forbid(unsafe_code)]
//! Consumer-Owned Leaf-Kernel Core Primitives (`noble-pcc`).
//!
//! Core `LeafKernel` metadata, statement rendering (`render_leaf_verification_lean`), static-PVH
//! `--vaddr` policy/extraction (`enforce_static_pvh_vaddr_policy`, `extract_static_pvh_vaddr_bytes`),
//! and fail-closed manifest/path locking (`ExpectedManifestPin`, `ManifestFileLock`,
//! `ResolvedOutputPath`). The legacy `verify-leaf-pcc` CLI runner and manifest publication live in
//! `noble-pcc-legacy::pcc_leaf`.

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    BYTES_EQ_TEXT_HEX, FNV1A_TEXT_HEX, RESP_INDEX_LF_TEXT_HEX, RFC1071_CKSUM_TEXT_HEX,
};
use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_elf::emit_lean_byte_list;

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
    use std::fs;
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt as _;
    use std::path::Path;
    use crate::pcc_elf::{
        create_unique_private_sandbox_root, LeanTrustOptions, PINNED_LEAN_435_BINARY_SHA256,
    };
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

        let root = create_unique_private_sandbox_root(&std::env::temp_dir(), "leaf_cutover")
            .expect("sandbox root");
        let snap_dir = root.join("approved_snap");
        let snap = SourceSnapshot::materialize_approved_closure(
            &snap_dir,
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
            let _ = fs::set_permissions(&snap_dir, fs::Permissions::from_mode(0o700));
        }
        let _ = fs::remove_dir_all(&root);
    }
}
