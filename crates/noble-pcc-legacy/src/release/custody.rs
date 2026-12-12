#![forbid(unsafe_code)]
//! Release Custody: `PinnedToolchain`, `ApprovedSourceClosure`, `SourceSnapshot`,
//! `ReleaseBasePin`, and `AdmittedBaseClosure`.
//!
//! All release custody types keep their fields private, NEVER derive `Deserialize` or `Default`,
//! and enforce fail-closed construction with ZERO `..` struct wildcards and ZERO `#[allow(...)]`
//! attributes:
//! - `SourceSnapshot::materialize_approved_closure` pins the Lean semantics source closure against
//!   compiled-in approved BLAKE3 hashes (`E_RELEASE_UNAPPROVED_SOURCE_CLOSURE`), reading each file
//!   ONCE into memory and materializing `0o400` files inside a fresh empty `0o500` directory.
//! - `AdmittedBaseClosure` has ZERO public constructors accepting raw caller bytes or caller CLI
//!   `--expected-olean-blake3` pins. Release base closures are obtained EXCLUSIVELY via:
//!   1. `AdmittedBaseClosure::compile_from_snapshot` (private cold compilation of ordered modules
//!      inside a checker-owned fresh writable build directory with pinned sysroot and zero ambient
//!      search paths, sealed into a fresh empty `0o500`/`0o400` `staged_base/`), OR
//!   2. `AdmittedBaseClosure::stage_from_release_pin` (warm cache admission strictly matching a
//!      compiled-in `ReleaseBasePin` tuple binding source closure, toolchain SHA-256s, build
//!      configuration, and ordered module `.olean` BLAKE3 digests).

use std::collections::BTreeMap;
pub use noble_pcc::release::custody::{
    CustodyMode, PinnedToolchain, ReleaseDenial, BASE_CLOSURE_DOMAIN,
    LEGACY_DUAL_KERNEL_TRUST_MODEL, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD,
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC, RELEASE_NANODA_STACK_BYTES,
    RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL, SOURCE_CLOSURE_DOMAIN,
};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};

use noble_pcc::pcc_elf::{
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LIBINIT_SHARED_435_SHA256,
    PINNED_LIBLEANSHARED_435_SHA256,
};
use crate::pcc_leaf_core::LeafKernel;
use crate::pcc_linked_core::{CALL_LINK_LEAN_MODULES, PINNED_CALL_LINK_SEMANTICS_BLAKE3};
use crate::pcc_store_world::{PINNED_STORE_WORLD_SEMANTICS_BLAKE3, STORE_WORLD_LEAN_MODULES};
use crate::pcc_store_world_regalloc::{
    PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3, PINNED_REGALLOC_SEMANTICS_BLAKE3,
};

use super::runner::compile_ordered_base_modules;

/// Canonical build-configuration tag bound into every compiled-in `ReleaseBasePin`.
pub const RELEASE_BASE_BUILD_CONFIG_TAG: &str = "lean4.35.0-scrubbed-env-R-src-snapshot-v1";

// ============================================================================
// Compiled-In Approved Lean Semantics Source Closures (`SOURCE_CLOSURE_DOMAIN`)
// ============================================================================

pub const PINNED_RELEASE_SOURCE_CLOSURE_LEAF_RESP_INDEX_LF_AVX512: &str =
    "dc35bc753982dd3a868b533a43765e5a65f0977ca82cfc22a510981c3a85925b";
pub const PINNED_RELEASE_SOURCE_CLOSURE_LEAF_FNV1A_HASH_U8: &str =
    "1f722bd6dc86ade7458057daa5e7c2e7620a20708c60fbf36865d5b938a6b6ed";
pub const PINNED_RELEASE_SOURCE_CLOSURE_LEAF_BYTES_EQ_AVX512: &str =
    "687cb735b9d0543d8bd711b8b64f6a372471d6b0f1bf4d7fae7cf4986b95eaac";
pub const PINNED_RELEASE_SOURCE_CLOSURE_LEAF_RFC1071_CKSUM_U8: &str =
    "1db80470570b5588159183ccc61549102fc82470de0dcad236a70eb7069ee75f";
pub const PINNED_RELEASE_SOURCE_CLOSURE_LEAF_VIRTIO_RX: &str =
    "bff7157f90f4bcac125d2ba0b5f73c6de5e2ba92cb196085d968b13959bb85da";
pub const PINNED_RELEASE_SOURCE_CLOSURE_LEAF_VIRTIO_TX: &str =
    "967a253adc1d4d6579a487359a2057c47c5010cbabad5e470a9f46fc8ea66292";
pub const PINNED_RELEASE_SOURCE_CLOSURE_LINKED: &str =
    "c49347360cb597f481bf408b2aeecc5b429308b59ce0e6b2d17aed0315eed2e3";
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_CONNECTED_NVME: &str =
    "22b4fe16aea58a85dc7a1077f02353b1517a001ab3f336ca70ef82937aee2cff";
pub const PINNED_RELEASE_SOURCE_CLOSURE_GPU_CONNECTED_E2E: &str =
    "db91dd0cb17772200a25b6be8ea2a7c3c5397662bd17dd160bb99e8f0877d7fd";
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED: &str =
    "acc817bc34a4112b238571e6d2a0a26245368a2b25d637ba0b50ca26b7a6caff";
pub const PINNED_RELEASE_SOURCE_CLOSURE_COMPOSED_NVME_AUTH_E2E: &str =
    "306c64c9e15189c0525132d8f6276addf0997b6e3ae7d95ec05e3688bdb9e128";
pub const PINNED_RELEASE_SOURCE_CLOSURE_COMPOSED_NVME_AUTH_PARAMETRIC: &str =
    "8da3e81ce4673bf10ea2b7e4ee3074f578509d3dbf5ce27be587a52e0682aaab";
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_SUPEROPT: &str =
    "093f76e2ee21785d666424a50ee8c5a5232b4eb51529e8e16e0744c7f5f0aca4";

/// Compiled-in exact per-file BLAKE3 pins for the Step 2, Step 3, R5-HW GPU, and Wave-2 Superopt
/// Lean semantics & E2E proof modules (checked in-memory BEFORE materializing `0o500`/`0o400`
/// `src_snapshot/` — ZERO disk TOCTOU!).
pub const PINNED_NOBLE_AUTHORITY_INTERFACE_SEM_LEAN_BLAKE3: &str =
    "c204e45b380e706afaa45a7347975047463d9514fda477f87554a32945421409";
pub const PINNED_NOBLE_REGALLOC_TRACE_SEM_LEAN_BLAKE3: &str =
    "63b8a27f8aa6480d35d391df300cd28acfe0ec8a856c0d865ad462198857b66e";
pub const PINNED_NOBLE_COMPOSED_NVME_AUTH_E2E_LEAN_BLAKE3: &str =
    "b87eb5618d054db38216fae17e38538063a04e6314ea4871e2c927349c22ac5d";
pub const PINNED_NOBLE_NVME_QUEUE_REFLECTIVE_SEM_LEAN_BLAKE3: &str =
    "f99122f9664d1ec57ca1ca33047e0338c69a5ec933d2679ba0ac85bf4cc9810e";
pub const PINNED_NOBLE_GPU_CONNECTED_E2E_LEAN_BLAKE3: &str =
    "e6cf1ca98a7a7f199b1a90efc9456a607cbdd298bdad8685d1aaa47d8f387802";
pub const PINNED_X86_64_REGALLOC_SUPEROPT_SEM_LEAN_BLAKE3: &str =
    "3d7e6306af6f712b291aba98b643e2d54cffb096d6cc9f6a79cad98e0b25dc00";

const STORE_WORLD_CONNECTED_NVME_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "NobleNvmeConnectedE2E",
];

const GPU_CONNECTED_E2E_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "NobleGpuConnectedE2E",
];

const REGALLOC_LEAN_MODULES: &[&str] = &["X86_64RegAllocSem"];

pub const REGALLOC_LINKED_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
];

pub const COMPOSED_NVME_AUTH_E2E_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
    "NobleAuthorityInterfaceSem",
    "NobleRegAllocTraceSem",
    "NobleComposedNvmeAuthE2E",
];

pub const COMPOSED_NVME_AUTH_PARAMETRIC_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
    "NobleAuthorityInterfaceSem",
    "NobleRegAllocTraceSem",
    "NobleComposedNvmeAuthE2E",
    "NobleNvmeQueueReflectiveSem",
];

pub const STORE_WORLD_SUPEROPT_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
    "X86_64RegAllocSuperoptSem",
];

// ============================================================================
// Compiled-In Independently Cold-Built `.olean` BLAKE3 Digests (Lean 4.35.0)
// ============================================================================

const PIN_OLEAN_NOBLE_MEM_SEM: &str =
    "6e09f9c8c39ad907f1a072eee527434177f49fbab8461c084321face56f000c7";
const PIN_OLEAN_X86_64_MEM_SEM: &str =
    "16da8b1e515a9f21303a9eaeb72c7d44f9f76cd1e6d15e202b2f355319c4dfb8";
const PIN_OLEAN_X86_64_LOOP_INV: &str =
    "c91b4d8e95adb7980787bed9c4eb0ddcb94873f66e22316dea31a513c4a08e91";
const PIN_OLEAN_X86_64_AVX2_SEM: &str =
    "aefd9741535c2a39b982790833fd33e32fc4063be82c9ef3cd5bf9e0cf2e0224";
const PIN_OLEAN_X86_64_FNV1A_SEM: &str =
    "2e8d68e5c3d8b653f9e4f96b24058d6a52f04c8d8e2c474df7b69cf2143edff3";
const PIN_OLEAN_X86_64_MEM_EQ_SEM: &str =
    "b04c30c47c950216e584c7363d42f2253642c749cdb04d2c51c4ca769462dfad";
const PIN_OLEAN_X86_64_CKSUM_SEM: &str =
    "c887c993303a3cc0e5adbcefa4e2980bb1e72878b681d192a8c2170a8829d32b";
const PIN_OLEAN_X86_64_RESP_INDEX_SEM: &str =
    "face9e08227e5b5cd615f559aefa01fdfed633cca4aeeda3849ab3bf8ef22b5d";
const PIN_OLEAN_X86_64_VIRTIO_DMA_SEM: &str =
    "34cfe81dcc44b304cbea15ed9d0fec9dcaedc35c8fefa6b67d15c6489dc86550";
const PIN_OLEAN_X86_64_VIRTIO_TX_SEM: &str =
    "deed1c6adcb0f6cff816e0e2e9c896f82e87eb04bb94182763deb7243114a655";
const PIN_OLEAN_X86_64_CALL_LINK_SEM: &str =
    "3bd6327a78c6839cb8dfcf3c4c88043978d7650d62102bfeeb8a664d2d2b28f8";
const PIN_OLEAN_X86_64_CONTRACT_SWAP_SEM: &str =
    "44c164b87a32df24b1510509dbc07c81faa32d660fd770c151af452121749c10";
const PIN_OLEAN_X86_64_STORE_WORLD_SEM: &str =
    "6db1df11512b64a888cc5be1ad76676ff5a1dc134bf3a3c506e4ff2a1d503dfa";
const PIN_OLEAN_NOBLE_NVME_CONNECTED_E2E: &str =
    "02b7b9a3ba5cbdb993ba88ee7ffdf986ed063b75ad82dd38c63801615d398596";
const PIN_OLEAN_NOBLE_GPU_CONNECTED_E2E: &str =
    "292fbd776415cf66c980702098499105befa4417cd7d548b8af7ecff1cf9615a";
const PIN_OLEAN_X86_64_REGALLOC_SEM: &str =
    "21d1c916304c6b1cb7984615740bd04b1c4e5299ebf591cd53bd970d2f4da66b";
const PIN_OLEAN_X86_64_REGALLOC_LINKED_SEM: &str =
    "4dc3ff02447067020e4bb916b2576af59c5cce9feba6a71cde2b0f83588121d3";
const PIN_OLEAN_NOBLE_AUTHORITY_INTERFACE_SEM: &str =
    "2c81deb15ab6280a103ae67becc05a99821c058b5087df18d2ce82551633f890";
const PIN_OLEAN_NOBLE_REGALLOC_TRACE_SEM: &str =
    "d6182defd3ad13122282a43cab68088041425ae19e0fb83193b86998707033ce";
const PIN_OLEAN_NOBLE_COMPOSED_NVME_AUTH_E2E: &str =
    "07f2d2b328218e626891f4ef103e40cca65067e4d2a33b5f490c9010f8e1b08c";
const PIN_OLEAN_NOBLE_NVME_QUEUE_REFLECTIVE_SEM: &str =
    "e15fdd18e01f7599b2347d2c64658486ba633adb8281ebfa3163e31af00cc94e";
const PIN_OLEAN_X86_64_REGALLOC_SUPEROPT_SEM: &str =
    "3d8c99e0acb4512d3582f9adcbc14b0d54048c042f3ed7dfc5064e973fe1d363";

/// Closed enum of approved Lean semantics source closures permitted for release custody.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApprovedSourceClosure {
    Leaf(LeafKernel),
    Linked,
    StoreWorld,
    StoreWorldConnectedNvme,
    GpuConnectedE2E,
    StoreWorldRegalloc,
    StoreWorldRegallocLinked,
    StoreWorldSuperopt,
    ComposedNvmeAuthE2E,
    ComposedNvmeAuthParametric,
}

impl ApprovedSourceClosure {
    /// Exact ordered module roster (topological import order) for this approved closure.
    pub const fn ordered_modules(self) -> &'static [&'static str] {
        match self {
            Self::Leaf(leaf) => leaf.closure_modules(),
            Self::Linked => CALL_LINK_LEAN_MODULES,
            Self::StoreWorld => STORE_WORLD_LEAN_MODULES,
            Self::StoreWorldConnectedNvme => STORE_WORLD_CONNECTED_NVME_LEAN_MODULES,
            Self::GpuConnectedE2E => GPU_CONNECTED_E2E_LEAN_MODULES,
            Self::StoreWorldRegalloc => REGALLOC_LEAN_MODULES,
            Self::StoreWorldRegallocLinked => REGALLOC_LINKED_LEAN_MODULES,
            Self::StoreWorldSuperopt => STORE_WORLD_SUPEROPT_LEAN_MODULES,
            Self::ComposedNvmeAuthE2E => COMPOSED_NVME_AUTH_E2E_LEAN_MODULES,
            Self::ComposedNvmeAuthParametric => COMPOSED_NVME_AUTH_PARAMETRIC_LEAN_MODULES,
        }
    }

    /// Compiled-in approved `SourceSnapshot::source_closure_blake3` hex digest.
    pub const fn pinned_source_closure_blake3(self) -> &'static str {
        match self {
            Self::Leaf(LeafKernel::RespIndexLfAvx512) => {
                PINNED_RELEASE_SOURCE_CLOSURE_LEAF_RESP_INDEX_LF_AVX512
            }
            Self::Leaf(LeafKernel::Fnv1aHashU8) => PINNED_RELEASE_SOURCE_CLOSURE_LEAF_FNV1A_HASH_U8,
            Self::Leaf(LeafKernel::BytesEqAvx512) => {
                PINNED_RELEASE_SOURCE_CLOSURE_LEAF_BYTES_EQ_AVX512
            }
            Self::Leaf(LeafKernel::Rfc1071CksumU8) => {
                PINNED_RELEASE_SOURCE_CLOSURE_LEAF_RFC1071_CKSUM_U8
            }
            Self::Leaf(LeafKernel::VirtioRxConsumeValidate | LeafKernel::VirtioRxRecycleAvail) => {
                PINNED_RELEASE_SOURCE_CLOSURE_LEAF_VIRTIO_RX
            }
            Self::Leaf(LeafKernel::VirtioTxReclaimUsed | LeafKernel::VirtioTxSubmitAvail) => {
                PINNED_RELEASE_SOURCE_CLOSURE_LEAF_VIRTIO_TX
            }
            Self::Linked => PINNED_RELEASE_SOURCE_CLOSURE_LINKED,
            Self::StoreWorld => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD,
            Self::StoreWorldConnectedNvme => {
                PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_CONNECTED_NVME
            }
            Self::GpuConnectedE2E => PINNED_RELEASE_SOURCE_CLOSURE_GPU_CONNECTED_E2E,
            Self::StoreWorldRegalloc => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC,
            Self::StoreWorldRegallocLinked => {
                PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED
            }
            Self::StoreWorldSuperopt => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_SUPEROPT,
            Self::ComposedNvmeAuthE2E => PINNED_RELEASE_SOURCE_CLOSURE_COMPOSED_NVME_AUTH_E2E,
            Self::ComposedNvmeAuthParametric => {
                PINNED_RELEASE_SOURCE_CLOSURE_COMPOSED_NVME_AUTH_PARAMETRIC
            }
        }
    }

    /// Family-specific legacy semantics closure BLAKE3 pin (retained in family receipts).
    pub const fn pinned_family_semantics_blake3(self) -> &'static str {
        match self {
            Self::Leaf(leaf) => leaf.pinned_semantics_blake3(),
            Self::Linked => PINNED_CALL_LINK_SEMANTICS_BLAKE3,
            Self::StoreWorld => PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            Self::StoreWorldConnectedNvme => {
                PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_CONNECTED_NVME
            }
            Self::GpuConnectedE2E => PINNED_RELEASE_SOURCE_CLOSURE_GPU_CONNECTED_E2E,
            Self::StoreWorldRegalloc => PINNED_REGALLOC_SEMANTICS_BLAKE3,
            Self::StoreWorldRegallocLinked => PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3,
            Self::StoreWorldSuperopt => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_SUPEROPT,
            Self::ComposedNvmeAuthE2E => PINNED_RELEASE_SOURCE_CLOSURE_COMPOSED_NVME_AUTH_E2E,
            Self::ComposedNvmeAuthParametric => {
                PINNED_RELEASE_SOURCE_CLOSURE_COMPOSED_NVME_AUTH_PARAMETRIC
            }
        }
    }
}

/// Reviewed, compiled-in warm-cache release pin binding `(source_closure_blake3, toolchain_sha256,
/// libleanshared_sha256, libinit_shared_sha256, build_config_tag, ordered_module_olean_blake3s)`
/// as ONE immutable tuple.
///
/// - Private fields, NO `Deserialize`, NO `Default`
/// - ZERO constructors accepting caller strings or CLI `--expected-olean-blake3` flags!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReleaseBasePin {
    closure: ApprovedSourceClosure,
    source_closure_blake3: &'static str,
    lean_binary_sha256: &'static str,
    libleanshared_sha256: &'static str,
    libinit_shared_sha256: &'static str,
    build_config_tag: &'static str,
    module_olean_blake3s: &'static [(&'static str, &'static str)],
}

const fn make_base_pin(
    closure: ApprovedSourceClosure,
    module_olean_blake3s: &'static [(&'static str, &'static str)],
) -> ReleaseBasePin {
    ReleaseBasePin {
        closure,
        source_closure_blake3: closure.pinned_source_closure_blake3(),
        lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256,
        libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256,
        libinit_shared_sha256: PINNED_LIBINIT_SHARED_435_SHA256,
        build_config_tag: RELEASE_BASE_BUILD_CONFIG_TAG,
        module_olean_blake3s,
    }
}

const OLEANS_VIRTIO_RX: &[(&str, &str)] = &[
    ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
    ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
    ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
    ("X86_64VirtioDmaSem", PIN_OLEAN_X86_64_VIRTIO_DMA_SEM),
];
const OLEANS_VIRTIO_TX: &[(&str, &str)] = &[
    ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
    ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
    ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
    ("X86_64VirtioDmaSem", PIN_OLEAN_X86_64_VIRTIO_DMA_SEM),
    ("X86_64VirtioTxSem", PIN_OLEAN_X86_64_VIRTIO_TX_SEM),
];
const OLEANS_COMPOSED_PARAMETRIC: &[(&str, &str)] = &[
    ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
    ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
    ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
    ("X86_64Avx2Sem", PIN_OLEAN_X86_64_AVX2_SEM),
    ("X86_64Fnv1aSem", PIN_OLEAN_X86_64_FNV1A_SEM),
    ("X86_64MemEqSem", PIN_OLEAN_X86_64_MEM_EQ_SEM),
    ("X86_64CksumSem", PIN_OLEAN_X86_64_CKSUM_SEM),
    ("X86_64RespIndexSem", PIN_OLEAN_X86_64_RESP_INDEX_SEM),
    ("X86_64CallLinkSem", PIN_OLEAN_X86_64_CALL_LINK_SEM),
    ("X86_64StoreWorldSem", PIN_OLEAN_X86_64_STORE_WORLD_SEM),
    ("X86_64RegAllocSem", PIN_OLEAN_X86_64_REGALLOC_SEM),
    ("X86_64RegAllocLinkedSem", PIN_OLEAN_X86_64_REGALLOC_LINKED_SEM),
    ("NobleAuthorityInterfaceSem", PIN_OLEAN_NOBLE_AUTHORITY_INTERFACE_SEM),
    ("NobleRegAllocTraceSem", PIN_OLEAN_NOBLE_REGALLOC_TRACE_SEM),
    ("NobleComposedNvmeAuthE2E", PIN_OLEAN_NOBLE_COMPOSED_NVME_AUTH_E2E),
    ("NobleNvmeQueueReflectiveSem", PIN_OLEAN_NOBLE_NVME_QUEUE_REFLECTIVE_SEM),
];

const RELEASE_BASE_PIN_LEAF_RESP_INDEX: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::Leaf(LeafKernel::RespIndexLfAvx512),
    &[
        ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
        ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
        ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
        ("X86_64Avx2Sem", PIN_OLEAN_X86_64_AVX2_SEM),
        ("X86_64RespIndexSem", PIN_OLEAN_X86_64_RESP_INDEX_SEM),
    ],
);
const RELEASE_BASE_PIN_LEAF_FNV1A: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
    &[
        ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
        ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
        ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
        ("X86_64Fnv1aSem", PIN_OLEAN_X86_64_FNV1A_SEM),
    ],
);
const RELEASE_BASE_PIN_LEAF_BYTES_EQ: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::Leaf(LeafKernel::BytesEqAvx512),
    &[
        ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
        ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
        ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
        ("X86_64Avx2Sem", PIN_OLEAN_X86_64_AVX2_SEM),
        ("X86_64MemEqSem", PIN_OLEAN_X86_64_MEM_EQ_SEM),
    ],
);
const RELEASE_BASE_PIN_LEAF_CKSUM: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::Leaf(LeafKernel::Rfc1071CksumU8),
    &[
        ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
        ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
        ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
        ("X86_64CksumSem", PIN_OLEAN_X86_64_CKSUM_SEM),
    ],
);
const RELEASE_BASE_PIN_LEAF_VIRTIO_RX_CONSUME: ReleaseBasePin =
    make_base_pin(ApprovedSourceClosure::Leaf(LeafKernel::VirtioRxConsumeValidate), OLEANS_VIRTIO_RX);
const RELEASE_BASE_PIN_LEAF_VIRTIO_RX_RECYCLE: ReleaseBasePin =
    make_base_pin(ApprovedSourceClosure::Leaf(LeafKernel::VirtioRxRecycleAvail), OLEANS_VIRTIO_RX);
const RELEASE_BASE_PIN_LEAF_VIRTIO_TX_RECLAIM: ReleaseBasePin =
    make_base_pin(ApprovedSourceClosure::Leaf(LeafKernel::VirtioTxReclaimUsed), OLEANS_VIRTIO_TX);
const RELEASE_BASE_PIN_LEAF_VIRTIO_TX_SUBMIT: ReleaseBasePin =
    make_base_pin(ApprovedSourceClosure::Leaf(LeafKernel::VirtioTxSubmitAvail), OLEANS_VIRTIO_TX);
const RELEASE_BASE_PIN_LINKED: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::Linked,
    &[
        ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
        ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
        ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
        ("X86_64Avx2Sem", PIN_OLEAN_X86_64_AVX2_SEM),
        ("X86_64Fnv1aSem", PIN_OLEAN_X86_64_FNV1A_SEM),
        ("X86_64MemEqSem", PIN_OLEAN_X86_64_MEM_EQ_SEM),
        ("X86_64CksumSem", PIN_OLEAN_X86_64_CKSUM_SEM),
        ("X86_64RespIndexSem", PIN_OLEAN_X86_64_RESP_INDEX_SEM),
        ("X86_64CallLinkSem", PIN_OLEAN_X86_64_CALL_LINK_SEM),
        ("X86_64ContractSwapSem", PIN_OLEAN_X86_64_CONTRACT_SWAP_SEM),
    ],
);
const RELEASE_BASE_PIN_STORE_WORLD: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::StoreWorld,
    OLEANS_COMPOSED_PARAMETRIC.split_at(10).0,
);
const RELEASE_BASE_PIN_STORE_WORLD_CONNECTED_NVME: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::StoreWorldConnectedNvme,
    &[
        ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
        ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
        ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
        ("X86_64Avx2Sem", PIN_OLEAN_X86_64_AVX2_SEM),
        ("X86_64Fnv1aSem", PIN_OLEAN_X86_64_FNV1A_SEM),
        ("X86_64MemEqSem", PIN_OLEAN_X86_64_MEM_EQ_SEM),
        ("X86_64CksumSem", PIN_OLEAN_X86_64_CKSUM_SEM),
        ("X86_64RespIndexSem", PIN_OLEAN_X86_64_RESP_INDEX_SEM),
        ("X86_64CallLinkSem", PIN_OLEAN_X86_64_CALL_LINK_SEM),
        ("X86_64StoreWorldSem", PIN_OLEAN_X86_64_STORE_WORLD_SEM),
        ("NobleNvmeConnectedE2E", PIN_OLEAN_NOBLE_NVME_CONNECTED_E2E),
    ],
);
const RELEASE_BASE_PIN_GPU_CONNECTED_E2E: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::GpuConnectedE2E,
    &[
        ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
        ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
        ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
        ("X86_64Avx2Sem", PIN_OLEAN_X86_64_AVX2_SEM),
        ("X86_64Fnv1aSem", PIN_OLEAN_X86_64_FNV1A_SEM),
        ("X86_64MemEqSem", PIN_OLEAN_X86_64_MEM_EQ_SEM),
        ("X86_64CksumSem", PIN_OLEAN_X86_64_CKSUM_SEM),
        ("X86_64RespIndexSem", PIN_OLEAN_X86_64_RESP_INDEX_SEM),
        ("X86_64CallLinkSem", PIN_OLEAN_X86_64_CALL_LINK_SEM),
        ("X86_64StoreWorldSem", PIN_OLEAN_X86_64_STORE_WORLD_SEM),
        ("NobleGpuConnectedE2E", PIN_OLEAN_NOBLE_GPU_CONNECTED_E2E),
    ],
);
const RELEASE_BASE_PIN_STORE_WORLD_REGALLOC: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::StoreWorldRegalloc,
    &[("X86_64RegAllocSem", PIN_OLEAN_X86_64_REGALLOC_SEM)],
);
const RELEASE_BASE_PIN_STORE_WORLD_REGALLOC_LINKED: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::StoreWorldRegallocLinked,
    OLEANS_COMPOSED_PARAMETRIC.split_at(12).0,
);
const RELEASE_BASE_PIN_COMPOSED_NVME_AUTH_E2E: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::ComposedNvmeAuthE2E,
    OLEANS_COMPOSED_PARAMETRIC.split_at(15).0,
);
const RELEASE_BASE_PIN_COMPOSED_NVME_AUTH_PARAMETRIC: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::ComposedNvmeAuthParametric,
    OLEANS_COMPOSED_PARAMETRIC,
);
const RELEASE_BASE_PIN_STORE_WORLD_SUPEROPT: ReleaseBasePin = make_base_pin(
    ApprovedSourceClosure::StoreWorldSuperopt,
    &[
        ("NobleMemSem", PIN_OLEAN_NOBLE_MEM_SEM),
        ("X86_64MemSem", PIN_OLEAN_X86_64_MEM_SEM),
        ("X86_64LoopInv", PIN_OLEAN_X86_64_LOOP_INV),
        ("X86_64Avx2Sem", PIN_OLEAN_X86_64_AVX2_SEM),
        ("X86_64Fnv1aSem", PIN_OLEAN_X86_64_FNV1A_SEM),
        ("X86_64MemEqSem", PIN_OLEAN_X86_64_MEM_EQ_SEM),
        ("X86_64CksumSem", PIN_OLEAN_X86_64_CKSUM_SEM),
        ("X86_64RespIndexSem", PIN_OLEAN_X86_64_RESP_INDEX_SEM),
        ("X86_64CallLinkSem", PIN_OLEAN_X86_64_CALL_LINK_SEM),
        ("X86_64StoreWorldSem", PIN_OLEAN_X86_64_STORE_WORLD_SEM),
        ("X86_64RegAllocSem", PIN_OLEAN_X86_64_REGALLOC_SEM),
        ("X86_64RegAllocLinkedSem", PIN_OLEAN_X86_64_REGALLOC_LINKED_SEM),
        ("X86_64RegAllocSuperoptSem", PIN_OLEAN_X86_64_REGALLOC_SUPEROPT_SEM),
    ],
);

impl ReleaseBasePin {
    /// Return the compiled-in reviewed warm-cache `ReleaseBasePin` tuple for `closure`.
    pub const fn for_approved_closure(closure: ApprovedSourceClosure) -> Option<&'static Self> {
        use ApprovedSourceClosure as C;
        use LeafKernel as L;
        Some(match closure {
            C::Leaf(L::RespIndexLfAvx512) => &RELEASE_BASE_PIN_LEAF_RESP_INDEX,
            C::Leaf(L::Fnv1aHashU8) => &RELEASE_BASE_PIN_LEAF_FNV1A,
            C::Leaf(L::BytesEqAvx512) => &RELEASE_BASE_PIN_LEAF_BYTES_EQ,
            C::Leaf(L::Rfc1071CksumU8) => &RELEASE_BASE_PIN_LEAF_CKSUM,
            C::Leaf(L::VirtioRxConsumeValidate) => &RELEASE_BASE_PIN_LEAF_VIRTIO_RX_CONSUME,
            C::Leaf(L::VirtioRxRecycleAvail) => &RELEASE_BASE_PIN_LEAF_VIRTIO_RX_RECYCLE,
            C::Leaf(L::VirtioTxReclaimUsed) => &RELEASE_BASE_PIN_LEAF_VIRTIO_TX_RECLAIM,
            C::Leaf(L::VirtioTxSubmitAvail) => &RELEASE_BASE_PIN_LEAF_VIRTIO_TX_SUBMIT,
            C::Linked => &RELEASE_BASE_PIN_LINKED,
            C::StoreWorld => &RELEASE_BASE_PIN_STORE_WORLD,
            C::StoreWorldConnectedNvme => &RELEASE_BASE_PIN_STORE_WORLD_CONNECTED_NVME,
            C::GpuConnectedE2E => &RELEASE_BASE_PIN_GPU_CONNECTED_E2E,
            C::StoreWorldRegalloc => &RELEASE_BASE_PIN_STORE_WORLD_REGALLOC,
            C::StoreWorldRegallocLinked => &RELEASE_BASE_PIN_STORE_WORLD_REGALLOC_LINKED,
            C::StoreWorldSuperopt => &RELEASE_BASE_PIN_STORE_WORLD_SUPEROPT,
            C::ComposedNvmeAuthE2E => &RELEASE_BASE_PIN_COMPOSED_NVME_AUTH_E2E,
            C::ComposedNvmeAuthParametric => &RELEASE_BASE_PIN_COMPOSED_NVME_AUTH_PARAMETRIC,
        })
    }

    pub const fn closure(&self) -> ApprovedSourceClosure {
        self.closure
    }

    pub const fn source_closure_blake3(&self) -> &'static str {
        self.source_closure_blake3
    }

    pub const fn lean_binary_sha256(&self) -> &'static str {
        self.lean_binary_sha256
    }

    pub const fn libleanshared_sha256(&self) -> &'static str {
        self.libleanshared_sha256
    }

    pub const fn libinit_shared_sha256(&self) -> &'static str {
        self.libinit_shared_sha256
    }

    pub const fn build_config_tag(&self) -> &'static str {
        self.build_config_tag
    }

    pub const fn module_olean_blake3s(&self) -> &'static [(&'static str, &'static str)] {
        self.module_olean_blake3s
    }

    /// Reject any caller-supplied CLI `--expected-olean-blake3` override that disagrees with or
    /// introduces modules outside this compiled-in `ReleaseBasePin`.
    ///
    /// CLI flags can NEVER substitute for or override the compiled-in `ReleaseBasePin`.
    pub fn reject_conflicting_cli_pins(
        &self,
        cli_pins: &BTreeMap<String, String>,
    ) -> Result<(), ReleaseDenial> {
        if cli_pins.is_empty() {
            return Ok(());
        }
        let compiled_map: BTreeMap<&str, &str> =
            self.module_olean_blake3s.iter().copied().collect();
        for (raw_mod, cli_hex) in cli_pins {
            let key = raw_mod.strip_suffix(".olean").unwrap_or(raw_mod.as_str());
            let Some(expected_hex) = compiled_map.get(key) else {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "CLI --expected-olean-blake3 names unapproved module `{key}` outside compiled-in ReleaseBasePin"
                    ),
                ));
            };
            if !cli_hex.trim().eq_ignore_ascii_case(expected_hex) {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "CLI --expected-olean-blake3 for `{key}` (`{}`) disagrees with compiled-in ReleaseBasePin (`{expected_hex}`)",
                        cli_hex.trim()
                    ),
                ));
            }
        }
        Ok(())
    }
}

fn validate_safe_filename(name: &str) -> Result<(), ReleaseDenial> {
    if name.is_empty()
        || name.contains('/')
        || name.contains('\\')
        || name.contains("..")
        || name.starts_with('.')
    {
        return Err(ReleaseDenial::new(
            "E_RELEASE_INVALID_MODULE_NAME",
            format!("unsafe module/file name `{name}`"),
        ));
    }
    Ok(())
}

fn blake3_domain_bytes(domain: &str, payload: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    h.update(payload);
    *h.finalize().as_bytes()
}

fn ensure_private_dir_writable(dir: &Path) -> Result<(), ReleaseDenial> {
    if dir.exists() {
        if !dir.is_dir() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STAGING_NOT_EMPTY",
                format!(
                    "staging target `{}` exists and is not a directory",
                    dir.display()
                ),
            ));
        }
        #[cfg(unix)]
        fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!("failed setting 0o700 on `{}`: {e}", dir.display()),
            )
        })?;
        let mut entries = fs::read_dir(dir).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!("failed reading staging dir `{}`: {e}", dir.display()),
            )
        })?;
        if entries.next().is_some() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STAGING_NOT_EMPTY",
                format!(
                    "refusing non-empty staging directory `{}`: release custody requires a fresh empty directory",
                    dir.display()
                ),
            ));
        }
        return Ok(());
    }
    let mut b = fs::DirBuilder::new();
    b.recursive(true);
    #[cfg(unix)]
    b.mode(0o700);
    b.create(dir).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed creating private dir `{}`: {e}", dir.display()),
        )
    })
}

fn lock_private_dir_ro(dir: &Path) -> Result<(), ReleaseDenial> {
    #[cfg(unix)]
    fs::set_permissions(dir, fs::Permissions::from_mode(0o500)).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed locking private dir `{}` to 0o500: {e}", dir.display()),
        )
    })?;
    #[cfg(not(unix))]
    let _ = dir;
    Ok(())
}

fn write_readonly_file(path: &Path, bytes: &[u8]) -> Result<(), ReleaseDenial> {
    if path.exists() {
        #[cfg(unix)]
        fs::set_permissions(path, fs::Permissions::from_mode(0o600)).map_err(|e| ReleaseDenial::new("E_RELEASE_SNAPSHOT_IO", format!("failed unlocking `{}`: {e}", path.display())))?;
    }
    fs::write(path, bytes).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed writing `{}`: {e}", path.display()),
        )
    })?;
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o400)).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed locking `{}` to 0o400: {e}", path.display()),
        )
    })?;
    Ok(())
}

fn read_regular_file_no_symlink(
    path: &Path,
    missing_code: &'static str,
    symlink_code: &'static str,
) -> Result<Vec<u8>, ReleaseDenial> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        ReleaseDenial::new(
            missing_code,
            format!("failed stat `{}`: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(ReleaseDenial::new(
            symlink_code,
            format!(
                "refusing non-regular or symlink file `{}` under release custody",
                path.display()
            ),
        ));
    }
    fs::read(path).map_err(|e| {
        ReleaseDenial::new(
            missing_code,
            format!("failed reading `{}`: {e}", path.display()),
        )
    })
}

/// Immutable, TOCTOU-free, compiled-in-pin-verified snapshot of an approved Lean semantics source
/// closure materialized into a fresh empty private `0o500` directory with `0o400` files.
///
/// Private fields, NO `Deserialize`, NO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceSnapshot {
    approved_closure: ApprovedSourceClosure,
    snapshot_dir: PathBuf,
    file_digests: BTreeMap<String, ([u8; 32], usize)>,
    source_closure_blake3: [u8; 32],
}

impl SourceSnapshot {
    /// Read ONLY the approved closure's `.lean` modules ONCE from `source_dir` into memory,
    /// verify the computed `source_closure_blake3` strictly matches the compiled-in approved pin
    /// (`E_RELEASE_UNAPPROVED_SOURCE_CLOSURE`), and materialize those exact bytes into a fresh
    /// empty `0o500` `snapshot_dir` (`0o400` files).
    pub fn materialize_approved_closure(
        snapshot_dir: &Path,
        approved_closure: ApprovedSourceClosure,
        source_dir: &Path,
    ) -> Result<Self, ReleaseDenial> {
        let canonical_src = fs::canonicalize(source_dir).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SOURCE_MISSING",
                format!(
                    "failed canonicalizing proof source dir `{}`: {e}",
                    source_dir.display()
                ),
            )
        })?;
        let modules = approved_closure.ordered_modules();
        if modules.is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_EMPTY_SOURCE_SNAPSHOT",
                "approved source closure contains zero Lean modules",
            ));
        }

        let mut owned: Vec<(String, Vec<u8>)> = Vec::with_capacity(modules.len());
        let mut file_digests_vec: Vec<(String, ([u8; 32], usize))> = Vec::with_capacity(modules.len());
        for &mod_name in modules {
            validate_safe_filename(mod_name)?;
            let fname = format!("{mod_name}.lean");
            if file_digests_vec.iter().any(|(n, _)| n == &fname) {
                return Err(ReleaseDenial::new("E_RELEASE_DUPLICATE_SOURCE_FILE", format!("duplicate module `{fname}` in approved closure")));
            }
            let src_path = canonical_src.join(&fname);
            let bytes = read_regular_file_no_symlink(&src_path, "E_RELEASE_SOURCE_MISSING", "E_RELEASE_SYMLINK_FORBIDDEN")?;
            let digest = *blake3::hash(&bytes).as_bytes();
            file_digests_vec.push((fname.clone(), (digest, bytes.len())));
            owned.push((fname, bytes));
        }
        let file_digests: BTreeMap<String, ([u8; 32], usize)> = file_digests_vec.into_iter().collect();

        let mut closure_buf = Vec::with_capacity(file_digests.len().saturating_mul(64));
        for (name, (digest, len)) in &file_digests {
            closure_buf.extend_from_slice(name.as_bytes());
            closure_buf.push(0);
            closure_buf.extend_from_slice(&(*len as u64).to_le_bytes());
            closure_buf.extend_from_slice(digest);
        }
        let source_closure_blake3 = blake3_domain_bytes(SOURCE_CLOSURE_DOMAIN, &closure_buf);
        let actual_hex = blake3::Hash::from_bytes(source_closure_blake3)
            .to_hex()
            .to_string();
        let expected_hex = approved_closure.pinned_source_closure_blake3();
        if actual_hex != expected_hex {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNAPPROVED_SOURCE_CLOSURE",
                format!(
                    "Lean semantics source closure BLAKE3 `{actual_hex}` disagrees with compiled-in approved pin `{expected_hex}`"
                ),
            ));
        }

        // Explicit per-file in-memory digest verification for Step 2, Step 3, and R5-HW GPU Lean
        // modules BEFORE materializing `0o500`/`0o400` `src_snapshot/` (zero disk TOCTOU).
        let per_file_pins: &[(&str, &str)] = match approved_closure {
            ApprovedSourceClosure::ComposedNvmeAuthE2E => &[
                ("NobleAuthorityInterfaceSem.lean", PINNED_NOBLE_AUTHORITY_INTERFACE_SEM_LEAN_BLAKE3),
                ("NobleRegAllocTraceSem.lean", PINNED_NOBLE_REGALLOC_TRACE_SEM_LEAN_BLAKE3),
                ("NobleComposedNvmeAuthE2E.lean", PINNED_NOBLE_COMPOSED_NVME_AUTH_E2E_LEAN_BLAKE3),
            ],
            ApprovedSourceClosure::ComposedNvmeAuthParametric => &[
                ("NobleAuthorityInterfaceSem.lean", PINNED_NOBLE_AUTHORITY_INTERFACE_SEM_LEAN_BLAKE3),
                ("NobleRegAllocTraceSem.lean", PINNED_NOBLE_REGALLOC_TRACE_SEM_LEAN_BLAKE3),
                ("NobleComposedNvmeAuthE2E.lean", PINNED_NOBLE_COMPOSED_NVME_AUTH_E2E_LEAN_BLAKE3),
                ("NobleNvmeQueueReflectiveSem.lean", PINNED_NOBLE_NVME_QUEUE_REFLECTIVE_SEM_LEAN_BLAKE3),
            ],
            ApprovedSourceClosure::GpuConnectedE2E => &[
                ("NobleGpuConnectedE2E.lean", PINNED_NOBLE_GPU_CONNECTED_E2E_LEAN_BLAKE3),
            ],
            ApprovedSourceClosure::StoreWorldSuperopt => &[
                ("X86_64RegAllocSuperoptSem.lean", PINNED_X86_64_REGALLOC_SUPEROPT_SEM_LEAN_BLAKE3),
            ],
            ApprovedSourceClosure::Leaf(_)
            | ApprovedSourceClosure::Linked
            | ApprovedSourceClosure::StoreWorld
            | ApprovedSourceClosure::StoreWorldConnectedNvme
            | ApprovedSourceClosure::StoreWorldRegalloc
            | ApprovedSourceClosure::StoreWorldRegallocLinked => &[],
        };
        for &(fname, expected_file_hex) in per_file_pins {
            let Some((file_digest, _)) = file_digests.get(fname) else {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_SOURCE_MISSING",
                    format!("missing required pinned Lean source `{fname}` in closure"),
                ));
            };
            let got_hex = blake3::Hash::from_bytes(*file_digest).to_hex().to_string();
            if got_hex != expected_file_hex {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_UNAPPROVED_SOURCE_CLOSURE",
                    format!(
                        "pinned Lean module `{fname}` BLAKE3 `{got_hex}` disagrees with compiled-in pin `{expected_file_hex}`"
                    ),
                ));
            }
        }

        // Materialize ONLY AFTER the approved pin passes!
        ensure_private_dir_writable(snapshot_dir)?;
        for (fname, bytes) in &owned {
            let dst = snapshot_dir.join(fname);
            write_readonly_file(&dst, bytes)?;
        }
        lock_private_dir_ro(snapshot_dir)?;

        Ok(Self {
            approved_closure,
            snapshot_dir: snapshot_dir.to_path_buf(),
            file_digests,
            source_closure_blake3,
        })
    }

    pub const fn approved_closure(&self) -> ApprovedSourceClosure {
        self.approved_closure
    }

    pub fn snapshot_dir(&self) -> &Path {
        &self.snapshot_dir
    }

    pub fn source_closure_blake3(&self) -> &[u8; 32] {
        &self.source_closure_blake3
    }

    pub fn source_closure_blake3_hex(&self) -> String {
        blake3::Hash::from_bytes(self.source_closure_blake3)
            .to_hex()
            .to_string()
    }

    pub fn file_digests(&self) -> &BTreeMap<String, ([u8; 32], usize)> {
        &self.file_digests
    }
}

fn reject_nonempty_or_symlink_staging_dir(staged_base_dir: &Path) -> Result<(), ReleaseDenial> {
    if let Ok(meta) = fs::symlink_metadata(staged_base_dir) {
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STAGING_NOT_DIR",
                format!(
                    "staged base path `{}` exists as non-directory or symlink",
                    staged_base_dir.display()
                ),
            ));
        }
        if let Ok(mut rd) = fs::read_dir(staged_base_dir) {
            if rd.next().is_some() {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_STAGING_NOT_EMPTY",
                    format!(
                        "staged base dir `{}` is not empty; refusing pre-populated staging directory",
                        staged_base_dir.display()
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// Private `0o500` `staged_base/` directory containing ONLY privately cold-compiled or
/// compiled-in-`ReleaseBasePin`-authenticated `.olean` modules (`0o400` files).
///
/// - Private fields, NO `Deserialize`, NO `Default`
/// - ZERO public constructors taking raw caller bytes or caller CLI `--expected-olean-blake3`!
/// - Raw caller cache directories NEVER enter `LEAN_PATH`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedBaseClosure {
    staged_base_dir: PathBuf,
    module_digests: BTreeMap<String, [u8; 32]>,
    base_closure_blake3: [u8; 32],
    source_closure_blake3: [u8; 32],
}

impl AdmittedBaseClosure {
    fn compute_base_closure(
        source_closure_blake3: &[u8; 32],
        module_digests: &BTreeMap<String, [u8; 32]>,
    ) -> [u8; 32] {
        let mut buf = Vec::with_capacity(module_digests.len().saturating_mul(64).saturating_add(32));
        buf.extend_from_slice(source_closure_blake3);
        for (module, digest) in module_digests {
            buf.extend_from_slice(module.as_bytes());
            buf.push(0);
            buf.extend_from_slice(digest);
        }
        blake3_domain_bytes(BASE_CLOSURE_DOMAIN, &buf)
    }

    /// Strictly private helper that seals verified/privately-compiled `(module_name, olean_bytes)`
    /// into a fresh empty `0o500` `staged_base_dir` (`0o400` files).
    fn seal_private_modules(
        staged_base_dir: &Path,
        source_snapshot: &SourceSnapshot,
        modules: &[(String, Vec<u8>)],
    ) -> Result<Self, ReleaseDenial> {
        if modules.is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_EMPTY_BASE_CLOSURE",
                "AdmittedBaseClosure requires at least one compiled .olean module",
            ));
        }
        ensure_private_dir_writable(staged_base_dir)?;

        let mut module_digests_vec: Vec<(String, [u8; 32])> = Vec::with_capacity(modules.len());
        for (module_name, bytes) in modules {
            validate_safe_filename(module_name)?;
            if module_digests_vec.iter().any(|(n, _)| n == module_name) {
                return Err(ReleaseDenial::new("E_RELEASE_DUPLICATE_BASE_MODULE", format!("duplicate base module `{module_name}`")));
            }
            let digest = *blake3::hash(bytes).as_bytes();
            let dst = staged_base_dir.join(format!("{module_name}.olean"));
            write_readonly_file(&dst, bytes)?;
            module_digests_vec.push((module_name.clone(), digest));
        }
        let module_digests: BTreeMap<String, [u8; 32]> = module_digests_vec.into_iter().collect();
        lock_private_dir_ro(staged_base_dir)?;

        let source_closure_blake3 = *source_snapshot.source_closure_blake3();
        let base_closure_blake3 =
            Self::compute_base_closure(&source_closure_blake3, &module_digests);

        Ok(Self {
            staged_base_dir: staged_base_dir.to_path_buf(),
            module_digests,
            base_closure_blake3,
            source_closure_blake3,
        })
    }

    /// Cold-compile `ordered_modules` from an approved `SourceSnapshot` inside a checker-owned
    /// fresh empty writable build directory under `work_root` using `toolchain` (pinned sysroot,
    /// scrubbed env, zero ambient search paths), then seal ONLY the privately compiled outputs
    /// into a fresh empty `0o500` `staged_base_dir` (`0o400` files).
    pub fn compile_from_snapshot(
        toolchain: &PinnedToolchain,
        snapshot: &SourceSnapshot,
        work_root: &Path,
        staged_base_dir: &Path,
        ordered_modules: &[&str],
        timeout_ms: u64,
    ) -> Result<Self, ReleaseDenial> {
        if ordered_modules != snapshot.approved_closure().ordered_modules() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BASE_ROSTER_MISMATCH",
                "ordered_modules disagrees with approved SourceSnapshot module roster/order",
            ));
        }
        let compiled = compile_ordered_base_modules(
            toolchain,
            snapshot,
            work_root,
            ordered_modules,
            timeout_ms,
        )?;
        Self::seal_private_modules(staged_base_dir, snapshot, &compiled)
    }

    /// Admit a warm `.olean` cache directory ONLY against a compiled-in reviewed `ReleaseBasePin`
    /// tuple binding `(source_closure_blake3, lean_binary_sha256, libleanshared_sha256,
    /// libinit_shared_sha256, build_config_tag, ordered_module_olean_blake3s)`.
    ///
    /// NEVER accepts a caller-supplied CLI `--expected-olean-blake3`. `cache_dir` is NEVER stored
    /// in `AdmittedBaseClosure` and NEVER enters `LEAN_PATH`.
    pub fn stage_from_release_pin(
        toolchain: &PinnedToolchain,
        snapshot: &SourceSnapshot,
        staged_base_dir: &Path,
        cache_dir: &Path,
        pin: &ReleaseBasePin,
    ) -> Result<Self, ReleaseDenial> {
        // Exhaustive destructuring of `ReleaseBasePin` — ZERO `..` wildcards!
        let ReleaseBasePin {
            closure,
            source_closure_blake3,
            lean_binary_sha256,
            libleanshared_sha256,
            libinit_shared_sha256,
            build_config_tag,
            module_olean_blake3s,
        } = *pin;

        if closure != snapshot.approved_closure()
            || source_closure_blake3 != snapshot.source_closure_blake3_hex()
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BASE_PIN_MISMATCH",
                "ReleaseBasePin source closure disagrees with approved SourceSnapshot",
            ));
        }
        if lean_binary_sha256 != toolchain.lean_binary_sha256()
            || libleanshared_sha256 != toolchain.libleanshared_sha256()
            || libinit_shared_sha256 != toolchain.libinit_shared_sha256()
            || build_config_tag != RELEASE_BASE_BUILD_CONFIG_TAG
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BASE_PIN_MISMATCH",
                "ReleaseBasePin toolchain/build tuple disagrees with PinnedToolchain",
            ));
        }

        let expected_roster = snapshot.approved_closure().ordered_modules();
        if module_olean_blake3s.len() != expected_roster.len()
            || module_olean_blake3s
                .iter()
                .zip(expected_roster.iter())
                .any(|((m, _), exp)| m != exp)
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BASE_ROSTER_MISMATCH",
                "ReleaseBasePin module roster disagrees with approved SourceSnapshot order",
            ));
        }

        // Fail closed immediately if the staging dir already contains pre-existing files or is a symlink!
        reject_nonempty_or_symlink_staging_dir(staged_base_dir)?;

        let mut verified_owned: Vec<(String, Vec<u8>)> =
            Vec::with_capacity(module_olean_blake3s.len());
        for &(module_name, expected_blake3) in module_olean_blake3s {
            validate_safe_filename(module_name)?;
            let candidate = cache_dir.join(format!("{module_name}.olean"));
            let cached_bytes = read_regular_file_no_symlink(
                &candidate,
                "E_RELEASE_BASE_UNAUTHENTICATED",
                "E_RELEASE_SYMLINK_FORBIDDEN",
            )?;
            let actual_hex = blake3::hash(&cached_bytes).to_hex().to_string();
            if actual_hex != expected_blake3 {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "cached `{module_name}.olean` BLAKE3 `{actual_hex}` disagrees with compiled-in ReleaseBasePin `{expected_blake3}`"
                    ),
                ));
            }
            verified_owned.push((module_name.to_string(), cached_bytes));
        }

        Self::seal_private_modules(staged_base_dir, snapshot, &verified_owned)
    }

    /// Derive a subset [`AdmittedBaseClosure`] directly from an already-authenticated superset
    /// [`AdmittedBaseClosure`] (e.g., freshly cold-compiled inside `certify_batch_sharing_cold_base`).
    ///
    /// Strictly `pub(super)`: requires an existing `&AdmittedBaseClosure` minted inside this module,
    /// re-hashes every subset `.olean` from `self.staged_base_dir` against `self.module_digests`
    /// with `read_regular_file_no_symlink`, and seals a fresh `0o500`/`0o400` `staged_base_dir`.
    pub(super) fn stage_subset_from_admitted(
        &self,
        snapshot: &SourceSnapshot,
        staged_base_dir: &Path,
    ) -> Result<Self, ReleaseDenial> {
        reject_nonempty_or_symlink_staging_dir(staged_base_dir)?;

        let ordered_modules = snapshot.approved_closure().ordered_modules();
        let mut verified_owned: Vec<(String, Vec<u8>)> =
            Vec::with_capacity(ordered_modules.len());
        for &module_name in ordered_modules {
            validate_safe_filename(module_name)?;
            let Some(expected_digest) = self.module_digests.get(module_name) else {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_BASE_ROSTER_MISMATCH",
                    format!(
                        "module `{module_name}` absent from authenticated superset AdmittedBaseClosure"
                    ),
                ));
            };
            let candidate = self.staged_base_dir.join(format!("{module_name}.olean"));
            let bytes = read_regular_file_no_symlink(
                &candidate,
                "E_RELEASE_BASE_UNAUTHENTICATED",
                "E_RELEASE_SYMLINK_FORBIDDEN",
            )?;
            let actual_digest = *blake3::hash(&bytes).as_bytes();
            if &actual_digest != expected_digest {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "superset staged `{module_name}.olean` digest changed before subset staging"
                    ),
                ));
            }
            verified_owned.push((module_name.to_string(), bytes));
        }

        Self::seal_private_modules(staged_base_dir, snapshot, &verified_owned)
    }

    /// Strict `LEAN_PATH` entries: returns ONLY `[fresh_out_dir, staged_base]`.
    /// Raw cache directories NEVER enter `LEAN_PATH`.
    pub fn lean_path_entries(&self, fresh_out_dir: &Path) -> Vec<PathBuf> {
        vec![fresh_out_dir.to_path_buf(), self.staged_base_dir.clone()]
    }

    /// Strict `LEAN_PATH` entries with authenticated certified callees: returns ONLY
    /// `[fresh_out_dir, staged_base, staged_callees]`.
    pub fn lean_path_entries_with_callees(
        &self,
        fresh_out_dir: &Path,
        staged_callees_dir: &Path,
    ) -> Vec<PathBuf> {
        vec![
            fresh_out_dir.to_path_buf(),
            self.staged_base_dir.clone(),
            staged_callees_dir.to_path_buf(),
        ]
    }

    pub fn staged_base_dir(&self) -> &Path {
        &self.staged_base_dir
    }

    pub fn base_closure_blake3(&self) -> &[u8; 32] {
        &self.base_closure_blake3
    }

    pub fn source_closure_blake3(&self) -> &[u8; 32] {
        &self.source_closure_blake3
    }

    pub fn module_digests(&self) -> &BTreeMap<String, [u8; 32]> {
        &self.module_digests
    }

    pub fn module_digests_hex(&self) -> BTreeMap<String, String> {
        self.module_digests
            .iter()
            .map(|(m, b)| (m.clone(), blake3::Hash::from_bytes(*b).to_hex().to_string()))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static CUSTODY_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

    fn make_temp_dir(label: &str) -> PathBuf {
        let seq = CUSTODY_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-custody-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn cleanup_ro_dir(dir: &Path) {
        #[cfg(unix)]
        {
            let _ = fs::set_permissions(dir, fs::Permissions::from_mode(0o700));
            if let Ok(rd) = fs::read_dir(dir) {
                for entry in rd.flatten() {
                    let p = entry.path();
                    if p.is_dir() {
                        cleanup_ro_dir(&p);
                    } else {
                        let _ = fs::set_permissions(&p, fs::Permissions::from_mode(0o600));
                    }
                }
            }
        }
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn composed_nvme_auth_parametric_source_closure_and_release_pin_custody() {
        let closure = ApprovedSourceClosure::ComposedNvmeAuthParametric;
        assert_eq!(closure.ordered_modules().len(), 16);
        assert_eq!(
            closure.ordered_modules().last().copied(),
            Some("NobleNvmeQueueReflectiveSem")
        );
        assert_eq!(
            closure.pinned_source_closure_blake3(),
            PINNED_RELEASE_SOURCE_CLOSURE_COMPOSED_NVME_AUTH_PARAMETRIC
        );

        let pin = ReleaseBasePin::for_approved_closure(closure)
            .expect("ComposedNvmeAuthParametric MUST have a compiled-in ReleaseBasePin");
        assert_eq!(pin.closure, closure);
        assert_eq!(pin.module_olean_blake3s.len(), 16);
        assert_eq!(
            pin.module_olean_blake3s.last().copied(),
            Some((
                "NobleNvmeQueueReflectiveSem",
                PIN_OLEAN_NOBLE_NVME_QUEUE_REFLECTIVE_SEM
            ))
        );

        // Positive: real `verification/gpu-lower/proofs` matches the exact 16-module source
        // closure digest AND per-file `NobleNvmeQueueReflectiveSem.lean` pin.
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");
        let tmp = make_temp_dir("parametric-closure");
        let snap_dir = tmp.join("src_snapshot");
        let snap = SourceSnapshot::materialize_approved_closure(&snap_dir, closure, &proof_dir)
            .expect("real proof_dir MUST pass ComposedNvmeAuthParametric closure pin");
        assert_eq!(
            snap.source_closure_blake3_hex(),
            PINNED_RELEASE_SOURCE_CLOSURE_COMPOSED_NVME_AUTH_PARAMETRIC
        );
        assert_eq!(snap.approved_closure(), closure);

        // Negative: 1-byte tamper in `NobleNvmeQueueReflectiveSem.lean` MUST fail closed!
        let fake_proof_dir = tmp.join("tampered_proofs");
        fs::create_dir_all(&fake_proof_dir).expect("create fake proof dir");
        for &m in closure.ordered_modules() {
            let fname = format!("{m}.lean");
            let mut bytes = fs::read(proof_dir.join(&fname)).expect("read real lean file");
            if m == "NobleNvmeQueueReflectiveSem" {
                bytes.extend_from_slice(b"\n-- tampered\n");
            }
            fs::write(fake_proof_dir.join(&fname), bytes).expect("write copied lean file");
        }
        let tampered_snap_dir = tmp.join("tampered_snapshot");
        let err = SourceSnapshot::materialize_approved_closure(
            &tampered_snap_dir,
            closure,
            &fake_proof_dir,
        )
        .expect_err("tampered NobleNvmeQueueReflectiveSem.lean MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_UNAPPROVED_SOURCE_CLOSURE");

        cleanup_ro_dir(&tmp);
    }

    #[test]
    fn all_approved_source_closures_match_head_proof_dir() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");
        let closures = [
            ApprovedSourceClosure::Leaf(LeafKernel::RespIndexLfAvx512),
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
            ApprovedSourceClosure::Leaf(LeafKernel::BytesEqAvx512),
            ApprovedSourceClosure::Leaf(LeafKernel::Rfc1071CksumU8),
            ApprovedSourceClosure::Leaf(LeafKernel::VirtioRxConsumeValidate),
            ApprovedSourceClosure::Leaf(LeafKernel::VirtioTxReclaimUsed),
            ApprovedSourceClosure::Linked,
            ApprovedSourceClosure::StoreWorld,
            ApprovedSourceClosure::StoreWorldConnectedNvme,
            ApprovedSourceClosure::GpuConnectedE2E,
            ApprovedSourceClosure::StoreWorldRegalloc,
            ApprovedSourceClosure::StoreWorldRegallocLinked,
            ApprovedSourceClosure::StoreWorldSuperopt,
            ApprovedSourceClosure::ComposedNvmeAuthE2E,
            ApprovedSourceClosure::ComposedNvmeAuthParametric,
        ];
        for (idx, closure) in closures.into_iter().enumerate() {
            let tmp = make_temp_dir(&format!("all-closures-{idx}"));
            let snap_dir = tmp.join("snap");
            let res = SourceSnapshot::materialize_approved_closure(&snap_dir, closure, &proof_dir);
            cleanup_ro_dir(&tmp);
            res.unwrap_or_else(|e| panic!("closure {closure:?} failed HEAD pin: {e:?}"));
        }
    }

    #[test]
    fn gpu_connected_e2e_source_closure_and_release_pin_custody() {
        let closure = ApprovedSourceClosure::GpuConnectedE2E;
        assert_eq!(closure.ordered_modules().len(), 11);
        assert_eq!(
            closure.ordered_modules().last().copied(),
            Some("NobleGpuConnectedE2E")
        );
        assert_eq!(
            closure.pinned_source_closure_blake3(),
            PINNED_RELEASE_SOURCE_CLOSURE_GPU_CONNECTED_E2E
        );

        let pin = ReleaseBasePin::for_approved_closure(closure)
            .expect("GpuConnectedE2E MUST have a compiled-in ReleaseBasePin");
        assert_eq!(pin.closure, closure);
        assert_eq!(pin.module_olean_blake3s.len(), 11);
        assert_eq!(
            pin.module_olean_blake3s.last().copied(),
            Some(("NobleGpuConnectedE2E", PIN_OLEAN_NOBLE_GPU_CONNECTED_E2E))
        );

        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");
        let tmp = make_temp_dir("gpu-connected-closure");
        let snap_dir = tmp.join("src_snapshot");
        let snap = SourceSnapshot::materialize_approved_closure(&snap_dir, closure, &proof_dir)
            .expect("real proof_dir MUST pass GpuConnectedE2E closure pin");
        assert_eq!(
            snap.source_closure_blake3_hex(),
            PINNED_RELEASE_SOURCE_CLOSURE_GPU_CONNECTED_E2E
        );

        // Negative: 1-byte tamper in `NobleGpuConnectedE2E.lean` MUST fail closed!
        let fake_proof_dir = tmp.join("tampered_proofs");
        fs::create_dir_all(&fake_proof_dir).expect("create fake proof dir");
        for &m in closure.ordered_modules() {
            let fname = format!("{m}.lean");
            let mut bytes = fs::read(proof_dir.join(&fname)).expect("read real lean file");
            if m == "NobleGpuConnectedE2E" {
                bytes.extend_from_slice(b"\n-- tampered\n");
            }
            fs::write(fake_proof_dir.join(&fname), bytes).expect("write copied lean file");
        }
        let err = SourceSnapshot::materialize_approved_closure(
            &tmp.join("tampered_snap"),
            closure,
            &fake_proof_dir,
        )
        .expect_err("tampered NobleGpuConnectedE2E.lean MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_UNAPPROVED_SOURCE_CLOSURE");

        cleanup_ro_dir(&tmp);
    }

    #[test]
    fn stage_subset_from_admitted_rejects_tampered_olean_and_wrong_module_set() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");
        let tmp = make_temp_dir("stage-subset-neg");

        let superset_snap = SourceSnapshot::materialize_approved_closure(
            &tmp.join("superset_snap"),
            ApprovedSourceClosure::StoreWorld,
            &proof_dir,
        )
        .expect("materialize StoreWorld superset snapshot");

        let fake_modules: Vec<(String, Vec<u8>)> = ApprovedSourceClosure::StoreWorld
            .ordered_modules()
            .iter()
            .map(|&m| (m.to_string(), format!("fake-olean-bytes-{m}").into_bytes()))
            .collect();
        let superset_dir = tmp.join("superset_base");
        let superset =
            AdmittedBaseClosure::seal_private_modules(&superset_dir, &superset_snap, &fake_modules)
                .expect("seal superset AdmittedBaseClosure");

        // Positive control: subset Leaf(Fnv1aHashU8) succeeds and preserves exact module digests.
        let subset_snap = SourceSnapshot::materialize_approved_closure(
            &tmp.join("subset_snap"),
            ApprovedSourceClosure::Leaf(LeafKernel::Fnv1aHashU8),
            &proof_dir,
        )
        .expect("materialize Fnv1a subset snapshot");
        let subset_ok_dir = tmp.join("subset_ok");
        let subset_ok = superset
            .stage_subset_from_admitted(&subset_snap, &subset_ok_dir)
            .expect("valid subset MUST stage cleanly");
        assert_eq!(subset_ok.module_digests().len(), 4);

        // Negative 1: wrong module set (GpuConnectedE2E requires NobleGpuConnectedE2E absent from StoreWorld).
        let gpu_snap = SourceSnapshot::materialize_approved_closure(
            &tmp.join("gpu_snap"),
            ApprovedSourceClosure::GpuConnectedE2E,
            &proof_dir,
        )
        .expect("materialize GpuConnectedE2E snapshot");
        let err_roster = superset
            .stage_subset_from_admitted(&gpu_snap, &tmp.join("subset_wrong_roster"))
            .expect_err("missing superset module MUST fail closed");
        assert_eq!(err_roster.code, "E_RELEASE_BASE_ROSTER_MISMATCH");

        // Negative 2: non-empty staging directory MUST fail closed.
        let err_non_empty = superset
            .stage_subset_from_admitted(&subset_snap, &subset_ok_dir)
            .expect_err("pre-populated staging dir MUST fail closed");
        assert_eq!(err_non_empty.code, "E_RELEASE_STAGING_NOT_EMPTY");

        // Negative 3: 1-byte tamper in superset staged `.olean` MUST fail closed (`E_RELEASE_BASE_TAMPERED`).
        let target_olean = superset_dir.join("NobleMemSem.olean");
        #[cfg(unix)]
        {
            fs::set_permissions(&superset_dir, fs::Permissions::from_mode(0o700))
                .expect("unlock superset dir");
            fs::set_permissions(&target_olean, fs::Permissions::from_mode(0o600))
                .expect("unlock target olean");
        }
        let mut tampered = fs::read(&target_olean).expect("read target olean");
        tampered[0] ^= 0x01;
        fs::write(&target_olean, tampered).expect("write tampered olean");
        let err_tamper = superset
            .stage_subset_from_admitted(&subset_snap, &tmp.join("subset_tampered"))
            .expect_err("tampered superset .olean MUST fail closed");
        assert_eq!(err_tamper.code, "E_RELEASE_BASE_TAMPERED");

        cleanup_ro_dir(&tmp);
    }
}
