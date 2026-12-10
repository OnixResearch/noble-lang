#![forbid(unsafe_code)]
//! Consumer-owned leaf-kernel core primitives (`noble-pcc`).
//! Legacy `verify-leaf-pcc` CLI runner, hex tables, and manifest publication live in `noble-pcc-legacy::pcc_leaf`.

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_elf::emit_lean_byte_list;

pub const PCC_LEAF_RECEIPT_SCHEMA: &str = "noble-pcc-leaf-verify/v1";
const PCC_LEAF_STMT_DOMAIN: &str = "noble-pcc-leaf-stmt/v1";
const PCC_LEAF_SPEC_DOMAIN: &str = "noble-pcc-leaf-spec/v1";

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

struct LeafMeta {
    name: &'static str,
    len: usize,
    lean_module: &'static str,
    bytes_ident: &'static str,
    theorem_ident: &'static str,
    closure_modules: &'static [&'static str],
    pinned_semantics_blake3: &'static str,
}

const LEAF_META: [LeafMeta; 8] = [
    LeafMeta {
        name: "resp_index_lf_avx512", len: 191, lean_module: "X86_64RespIndexSem",
        bytes_ident: "X86_64RespIndexSem.respIndexLfAvx512Bytes",
        theorem_ident: "X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines",
        closure_modules: &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem", "X86_64RespIndexSem"],
        pinned_semantics_blake3: "0e5a3ea55022ec0787c3ed464c1aacd74f28c648c8c10169302d8a6f0766134e",
    },
    LeafMeta {
        name: "fnv1a_hash_u8", len: 47, lean_module: "X86_64Fnv1aSem",
        bytes_ident: "X86_64Fnv1aSem.fnv1aHashU8Bytes",
        theorem_ident: "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
        closure_modules: &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Fnv1aSem"],
        pinned_semantics_blake3: "5328307e8ea5c00471b81ca2f74f9b17885ecd0ef479ab4f7728958c65689573",
    },
    LeafMeta {
        name: "bytes_eq_avx512", len: 134, lean_module: "X86_64MemEqSem",
        bytes_ident: "X86_64MemEqSem.bytesEqAvx512Bytes",
        theorem_ident: "X86_64MemEqSem.bytes_eq_avx512_unbounded_refines",
        closure_modules: &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem", "X86_64MemEqSem"],
        pinned_semantics_blake3: "55a1756c6ea7e1e7d3102b936138826ab2ebeaf3437d5c042134c5dadf92b0de",
    },
    LeafMeta {
        name: "rfc1071_cksum_u8", len: 215, lean_module: "X86_64CksumSem",
        bytes_ident: "X86_64CksumSem.rfc1071CksumBytes",
        theorem_ident: "X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines",
        closure_modules: &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64CksumSem"],
        pinned_semantics_blake3: "83f2644a5a55fd65d8b5c533cdd1349ea9891bc673e78445006b57e4d7fe992d",
    },
    LeafMeta {
        name: "virtio_rx_consume_validate", len: 119, lean_module: "X86_64VirtioDmaSem",
        bytes_ident: "X86_64VirtioDmaSem.virtioRxConsumeValidateBytes",
        theorem_ident: "X86_64VirtioDmaSem.virtio_rx_consume_validate_sound",
        closure_modules: &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64VirtioDmaSem"],
        pinned_semantics_blake3: "f37bb8961c6458126a217f1f4c300a4d02155cfe6d360fccaa6c6f84779cd26b",
    },
    LeafMeta {
        name: "virtio_rx_recycle_avail", len: 84, lean_module: "X86_64VirtioDmaSem",
        bytes_ident: "X86_64VirtioDmaSem.virtioRxRecycleAvailBytes",
        theorem_ident: "X86_64VirtioDmaSem.virtio_rx_recycle_avail_sound",
        closure_modules: &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64VirtioDmaSem"],
        pinned_semantics_blake3: "f37bb8961c6458126a217f1f4c300a4d02155cfe6d360fccaa6c6f84779cd26b",
    },
    LeafMeta {
        name: "virtio_tx_reclaim_used", len: 96, lean_module: "X86_64VirtioTxSem",
        bytes_ident: "X86_64VirtioTxSem.virtioTxReclaimUsedBytes",
        theorem_ident: "X86_64VirtioTxSem.virtio_tx_reclaim_used_sound",
        closure_modules: &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64VirtioDmaSem", "X86_64VirtioTxSem"],
        pinned_semantics_blake3: "3b886ecfe1ff214820a10c90f178fa98fb8e9fe3e8f1bc3e9d441b43e95add5c",
    },
    LeafMeta {
        name: "virtio_tx_submit_avail", len: 84, lean_module: "X86_64VirtioTxSem",
        bytes_ident: "X86_64VirtioTxSem.virtioTxSubmitAvailBytes",
        theorem_ident: "X86_64VirtioTxSem.virtio_tx_submit_avail_sound",
        closure_modules: &["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64VirtioDmaSem", "X86_64VirtioTxSem"],
        pinned_semantics_blake3: "3b886ecfe1ff214820a10c90f178fa98fb8e9fe3e8f1bc3e9d441b43e95add5c",
    },
];

impl LeafKernel {
    pub const ALL: &'static [Self] = &[
        Self::RespIndexLfAvx512, Self::Fnv1aHashU8, Self::BytesEqAvx512, Self::Rfc1071CksumU8,
        Self::VirtioRxConsumeValidate, Self::VirtioRxRecycleAvail,
        Self::VirtioTxReclaimUsed, Self::VirtioTxSubmitAvail,
    ];

    const fn meta(self) -> &'static LeafMeta {
        &LEAF_META[match self {
            Self::RespIndexLfAvx512 => 0, Self::Fnv1aHashU8 => 1,
            Self::BytesEqAvx512 => 2, Self::Rfc1071CksumU8 => 3,
            Self::VirtioRxConsumeValidate => 4, Self::VirtioRxRecycleAvail => 5,
            Self::VirtioTxReclaimUsed => 6, Self::VirtioTxSubmitAvail => 7,
        }]
    }

    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        let trimmed = raw.trim();
        Self::ALL.iter().copied().find(|k| k.canonical_name() == trimmed).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LEAF_UNKNOWN",
                format!("unknown --leaf `{trimmed}` (expected one of: resp_index_lf_avx512, fnv1a_hash_u8, bytes_eq_avx512, rfc1071_cksum_u8, virtio_rx_consume_validate, virtio_rx_recycle_avail, virtio_tx_reclaim_used, virtio_tx_submit_avail)"),
            )
        })
    }

    pub const fn canonical_name(self) -> &'static str { self.meta().name }
    pub const fn expected_len(self) -> usize { self.meta().len }
    pub const fn lean_module(self) -> &'static str { self.meta().lean_module }
    pub const fn lean_bytes_ident(self) -> &'static str { self.meta().bytes_ident }
    pub const fn lean_theorem_ident(self) -> &'static str { self.meta().theorem_ident }
    pub const fn closure_modules(self) -> &'static [&'static str] { self.meta().closure_modules }
    pub const fn pinned_semantics_blake3(self) -> &'static str { self.meta().pinned_semantics_blake3 }
    pub const fn static_stack_bound_bytes(self) -> u64 { 0 }
}

pub fn parse_vaddr_dec_or_hex(raw: &str) -> Result<u64, PccElfError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(PccElfError::new("E_USAGE", "--vaddr must be non-empty"));
    }
    let parsed = match trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => trimmed.parse::<u64>(),
    };
    parsed.map_err(|_| PccElfError::new("E_USAGE", format!("invalid --vaddr `{raw}` (expected decimal or 0x... hexadecimal u64)")))
}

pub fn compute_leaf_ssa_blake3(leaf: LeafKernel, semantics_blake3: &str) -> String {
    let payload = format!(
        "{}\0{}\0{}\0{}\0{}",
        leaf.canonical_name(), leaf.lean_module(), leaf.lean_bytes_ident(), leaf.lean_theorem_ident(), semantics_blake3
    );
    blake3_domain(PCC_LEAF_SPEC_DOMAIN, payload.as_bytes())
}

pub fn render_leaf_verification_lean(leaf: LeafKernel, extracted_bytes: &[u8]) -> String {
    let tag = leaf.canonical_name();
    let byte_list = emit_lean_byte_list(extracted_bytes);
    format!(
        "import {}\n\nset_option maxRecDepth 4096 in\ndef emittedBytes_{tag} : List UInt8 := {byte_list}\n\n\
         set_option maxRecDepth 4096 in\ntheorem emittedBytes_eq_proved : emittedBytes_{tag} = {} := rfl\n\n\
         #print axioms {}\n#print axioms emittedBytes_eq_proved\n",
        leaf.lean_module(), leaf.lean_bytes_ident(), leaf.lean_theorem_ident()
    )
}

pub fn compute_leaf_stmt_blake3(lean_source: &str) -> String {
    blake3_domain(PCC_LEAF_STMT_DOMAIN, lean_source.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::nssa_call_ir::FNV1A_TEXT_HEX;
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
