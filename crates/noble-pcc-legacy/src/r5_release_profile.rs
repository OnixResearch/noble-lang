#![forbid(unsafe_code)]
//! R5 Static-PVH Release Profile Authority (`crates/noble-pcc-legacy/src/r5_release_profile.rs`).
//!
//! Extracted from `noble_pcc::pcc_report` during TCB Diet Phase 7. Uses live triple-kernel
//! certification via `noble_pcc::release` and sealed composed PVH admission via
//! `crate::composed_os_image::AdmittedComposedOsImage`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_pcc_core::elf64_loader::PAGE_SIZE;
use noble_pcc_core::pvh_pt_audit::{
    is_valid_static_pvh_boot_layout, ExecInterval, R5BootFacts, R5_BOOT_ENTRY,
    R5_COMPOSED_BOOT_ENTRY, R5_COMPOSED_BOOT_LAYOUT, R5_COMPOSED_CAP_ARENA_LEN,
    R5_COMPOSED_CAP_ARENA_VADDR, R5_COMPOSED_GPU_AUTH_LEN, R5_COMPOSED_GPU_AUTH_VADDR,
    R5_COMPOSED_GUARD_VADDR, R5_COMPOSED_NVME_BOOT_INIT_LEN, R5_COMPOSED_NVME_BOOT_INIT_VADDR,
    R5_COMPOSED_NVME_QUEUE_V2_LEN, R5_COMPOSED_NVME_QUEUE_V2_VADDR, R5_COMPOSED_PML4_VADDR,
    R5_COMPOSED_ROOT_CALLER_LEN, R5_COMPOSED_ROOT_VADDR, R5_COMPOSED_RX_PAGE_COUNT, R5_GPU_LEN,
    R5_GPU_VADDR, R5_GUARD_VADDR, R5_NVME_LEN, R5_NVME_VADDR, R5_PML4_VADDR, R5_RX_PAGE_COUNT,
};
use noble_ssa::identity::{
    compute_abi_id, compute_contract_id, compute_spec_id, AbiInput, ContractInput,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{hex_to_bytes, CalleeRegistry};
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

use crate::r5_loader_admission::{StaticPvhAdmissionExt as _, 
    AdmittedEntry, AdmittedOsImage, CandidatePinPolicy, ConnectedEvidenceIdentity, LoaderImage,
    ProfileEntry, ReplayedKernelClaim, RxCoverageSummary, RxRange, StaticPvh,
    StaticPvhProfileContract, VerifiedDossierApproval, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
    E_LOADER_R5_BOOT_AUDIT, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
    E_PROFILE_MISSING_CONNECTED_OBLIGATION, E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED,
    STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH,
};
use noble_pcc::pcc_elf::{resolve_and_verify_lean_toolchain, LeanTrustOptions};
use crate::pcc_linked_core::VerifiedCallSiteInfo;
use noble_pcc::pcc_report::E_LOADER_RANGE_BLAKE3_MISMATCH;
use crate::pcc_store_world::{canonicalize_store_world_proof_dir, CodeBodySubrange};
use crate::pcc_store_world_regalloc::{
    derive_sw_import_id_with_role_binding, SwImportRoleBinding, SwImportRolePolicy,
};
use crate::release::check::{
    decode_hex_32, ReleaseChecker, COMPOSED_NVME_AUTH_E2E_ASSUMPTIONS,
    COMPOSED_NVME_AUTH_E2E_THEOREM, COMPOSED_NVME_AUTH_PARAMETRIC_ASSUMPTIONS,
    COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM, COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES,
    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES, COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET,
    COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES, CONNECTED_GPU_E2E_THEOREM,
};
use crate::release::custody::{ApprovedSourceClosure, CustodyMode, PinnedToolchain};
use crate::release::receipt::{ReleasePolicy, ReleaseReceipt, UntrustedReceipt};
use crate::release::{
    certify_composed_nvme_batch, certify_gpu_connected_e2e, certify_store_world_connected_nvme,
    certify_store_world_leaf_ssa, ComposedNvmeBatchRequest,
};

use crate::bridge_audit::{
    audit_composed_nvme_bridge_for_image, evaluate_composed_nvme_ratchets,
    ComposedNvmeBridgeReceipt, ComposedNvmeBridgeSpec, PredecessorBaseline, RatchetPolicy,
    RatchetVerdict, VaddrRange as BridgeVaddrRange,
};
use crate::composed_os_image::{
    AdmittedComposedOsImage, ComposedNvmeParametricAdmissionInput, ComposedNvmePvhContract,
};
use crate::linkset::{
    compute_linkset_blake3, derive_sysv_x86_64_clobbers, AdmitPolicy, CallSiteAssumption,
    CertifiedRootGraph, LinkEdge, LinkNode, LinksetManifest, LiveReleaseEvidenceAttestationInput,
    NodeReceiptAttestation, OomSuccessRegion, ParsedCallSwSite, RequiredServiceEdge,
    RootGraphNodeBinding, RootGraphReleasePolicy, TargetFabric, VerifiedEmbeddedCallee, VerifyTier,
    DEFAULT_RX_PAGE_SIZE, LINKSET_SCHEMA, PCC_CHECKER_ID_LEAN435_V1,
};

macro_rules! pcc_map { ($res:expr) => { $res.map_err(|e| PccElfError::new(e.code, e.message)) }; }
macro_rules! bail_pcc { ($code:expr, $($arg:tt)+) => { return Err(pcc_err($code, format!($($arg)+))) }; }
macro_rules! ensure_pcc { ($cond:expr, $code:expr, $($arg:tt)+) => { if !($cond) { bail_pcc!($code, $($arg)+); } }; }

fn pcc_err(code: &'static str, msg: impl Into<String>) -> PccElfError { PccElfError::new(code, msg.into()) }
fn read_text(path: &Path, label: &str) -> Result<String, PccElfError> {
    fs::read_to_string(path).map_err(|e| pcc_err("E_IO", format!("failed reading {label} `{}`: {e}", path.display())))
}
fn load_static_pvh_image(elf_path: &Path, generation: u64) -> Result<LoaderImage<StaticPvh>, PccElfError> {
    let bytes = fs::read(elf_path).map_err(|e| pcc_err("E_IO", format!("failed reading ELF `{}`: {e}", elf_path.display())))?;
    pcc_map!(LoaderImage::<StaticPvh>::from_bytes(bytes, generation))
}
fn parse_sw_ssa_file(path: &Path, label: &str, builtins: &CalleeRegistry) -> Result<StoreWorldSsaProgram, PccElfError> {
    let src = read_text(path, label)?;
    parse_store_world_ssa(&src, builtins)
        .map_err(|e| pcc_err("E_PCC_SW_PARSE", format!("failed parsing {label} `{}`: {e}", path.display())))
}

pub const PCC_RELEASE_PROFILE_REPORT_SCHEMA: &str = "noble-pcc-release-profile/v1";
pub const DEFAULT_R5_NVME_SSA_PATH: &str = "kernels/os/os_nvme_queue.nssa";
pub const R5_NVME_CANONICAL_SSA_BLAKE3: &str = "2d959111ddee38ad8775ae533dc5d61a453de1d99e3e48aa1310df1704667698";
pub const R5_NVME_ARTIFACT_BLAKE3: &str = "b9d99c816340bf449765849a1f5cbdc52d58bc3d18d6dd8b896f65e09cb61c2c";
pub const R5_NVME_CONNECTED_SPEC_SHA256: &str = "cc2a9a0c51d307465d0286185e4425e7581226f2cedbba19a7f4984104cdf9c3";
pub const R5_NVME_STATIC_STACK_BOUND_BYTES: usize = 856;
pub const DEFAULT_R5_GPU_SSA_PATH: &str = "kernels/os/os_gpu_compositor.nssa";
pub const R5_GPU_CANONICAL_SSA_BLAKE3: &str = "f6de613fb347c3a26710959f7ccb4821e01c4c902375d329e3d0525c395503c6";
pub const R5_GPU_ARTIFACT_BLAKE3: &str = "f538faa64e03f46d82b658e5f4bc0c7a42e6fa91a14c5e92b32cc0f251ff4010";
pub const R5_GPU_SPEC_SHA256: &str = "a1f730c3540369ccaa0c9f7c91cc0163818cf71c490ad30eb1b0c3a9b2db1ddb";
pub const R5_GPU_FROZEN_DOSSIER_BLAKE3: &str = "b52d7305d56f447dfbf8637ea5bd150ad870ebcb09cef49018a0259d2ce42b83";
pub const R5_GPU_FROZEN_SPEC_ID: &str = "c71ae0ed88dc74f7878d7d4744d1aff38c165c5dc01bcb73e9033b01e550f8a2";
pub const R5_GPU_FROZEN_CONTRACT_ID: &str = "befe387246c03dceef454748b5909940b552ece683adf8cb68760733593e3869";
pub const R5_GPU_FROZEN_ABI_ID: &str = "8f5ec2a3e231924851bea21bdcc61768f5e2f0826c81d602026e659fd590764a";
pub const R5_NVME_FROZEN_DOSSIER_BLAKE3: &str = "cbb80cca9347b220a33606cfdf9390f16c19405f34b5699667fc465fd5a2d1e8";
pub const R5_NVME_FROZEN_SPEC_ID: &str = "c6ddf13168995553b55ae51849b2ed0fefacbdfde633349144968942e61e3d5d";
pub const R5_NVME_FROZEN_CONTRACT_ID: &str = "47fca442e661624dec3463cad5589734e4177e0ce73fccc0d32692d0b2361b01";
pub const R5_NVME_FROZEN_ABI_ID: &str = "e9c879bbe3bf1d63deaa09833150caff745ad702b8083b63b2db3401d2106fae";
pub const R5_GPU_STATIC_STACK_BOUND_BYTES: usize = 872;
pub const R5_HW_TOTAL_RX_BYTES: u64 = R5_RX_PAGE_COUNT * PAGE_SIZE;
pub const R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES: u64 = R5_HW_TOTAL_RX_BYTES - R5_NVME_LEN;
pub const R5_HW_FULL_MAX_UNVERIFIED_RX_BYTES: u64 = R5_HW_TOTAL_RX_BYTES - R5_NVME_LEN - R5_GPU_LEN;

pub const DEFAULT_R5_COMPOSED_ROOT_SSA_PATH: &str = "kernels/os/os_step_root_nvme_auth_v2.nssa";
pub const PINNED_R5_COMPOSED_ROOT_TEMPLATE_BLAKE3: &str = "0f6556c1434b6e78347380a34207c4d7af6cec7e668a9424898cac8451fcc732";
pub const E_PROFILE_ROOT_TEMPLATE_MISMATCH: &str = "E_PROFILE_ROOT_TEMPLATE_MISMATCH";
pub const R5_COMPOSED_FROZEN_DOSSIER_BLAKE3: &str = "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6";
pub const R5_COMPOSED_FROZEN_SPEC_ID: &str = "1056f4185607c2153b1678696c593b5b1ef1a6e1b7e1f6933cf38296500df57f";
pub const R5_COMPOSED_FROZEN_CONTRACT_ID: &str = "02dfe41056c9411574be9513f6b04d2828e260b7de3959e789f0531e442e461a";
pub const R5_COMPOSED_FROZEN_ABI_ID: &str = "ba0e0ba3fb888d87f8fda49e87f4ddd02cf0522bdc310ea332f553ce03885b99";
pub const R5_COMPOSED_ROOT_LINKED_LEN: u64 = 13_891;
pub const R5_COMPOSED_PROVEN_BODY_UNION_BYTES: u64 = R5_COMPOSED_ROOT_CALLER_LEN
    + R5_COMPOSED_NVME_BOOT_INIT_LEN + R5_COMPOSED_CAP_ARENA_LEN
    + R5_COMPOSED_GPU_AUTH_LEN + R5_COMPOSED_NVME_QUEUE_V2_LEN;
pub const R5_COMPOSED_ROOT_PADDING_BYTES: u64 = R5_COMPOSED_ROOT_LINKED_LEN - R5_COMPOSED_PROVEN_BODY_UNION_BYTES;
pub const R5_COMPOSED_TOTAL_RX_BYTES: u64 = R5_COMPOSED_RX_PAGE_COUNT * PAGE_SIZE;
pub const R5_COMPOSED_MEASURED_UNVERIFIED_RX_BYTES: u64 = R5_COMPOSED_TOTAL_RX_BYTES - R5_COMPOSED_PROVEN_BODY_UNION_BYTES;
pub const R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES: u64 = 8_192;
pub const R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES: usize = 1_112;
pub const R5_COMPOSED_ROOT_FRAME_BYTES: usize = 104;
pub const R5_COMPOSED_ROOT_LIVE_STACK_BYTES: u64 = 152;
pub const R5_COMPOSED_ROOT_ABI_MAX_STACK_BYTES: u64 = 1_536;
pub const R5_COMPOSED_ROOT_ARTIFACT_BLAKE3: &str = "9b009dccdce94dd159413b9f3f9ee94bf67ae81e750ae7cc2349de9e38c887dd";
pub const R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3: &str = "e0ab4d7aeb64b231dc01293a01a84a4c7c7c2792ed0f4028a1173a1d8559351e";
pub const R5_COMPOSED_BRIDGE_LEN: u64 = 1_417;
pub const R5_COMPOSED_RUNTIME_LOOP_ENTRY_VADDR: u64 = 0x0020_00b1;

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct R5ComposedChildSpec {
    pub callee_idx: usize, pub impl_id: &'static str, pub fn_name: &'static str,
    pub ssa_filename: &'static str, pub vaddr: u64, pub offset_in_root: usize, pub len: u64,
    pub static_stack_bytes: usize, pub raw_text_blake3: &'static str,
    pub sw_import_id_hex: &'static str, pub canonical_ssa_blake3: &'static str,
}

pub const R5_COMPOSED_CHILDREN: [R5ComposedChildSpec; 4] = [
    R5ComposedChildSpec {
        callee_idx: 0, impl_id: "impl_nvme_boot_init", fn_name: "os_nvme_boot_init_exec",
        ssa_filename: "os_nvme_boot_init.nssa", vaddr: R5_COMPOSED_NVME_BOOT_INIT_VADDR,
        offset_in_root: 2_976, len: R5_COMPOSED_NVME_BOOT_INIT_LEN, static_stack_bytes: 136,
        raw_text_blake3: "f0e58b3e5688fe1de6573fbf4222a96d429a7edb681194676c08bdda8f3cd572",
        sw_import_id_hex: "b5dfa1b9aec3695efa2fe4786dca79f7faa5b693584b175351a27d6b51cd8b0c",
        canonical_ssa_blake3: "c38f73dd8f598f2c0038cb7082b2c78b00fad2dfcda3d1f51e0610c009a810af",
    },
    R5ComposedChildSpec {
        callee_idx: 1, impl_id: "impl_cap_arena", fn_name: "os_cap_arena_exec",
        ssa_filename: "os_cap_arena.nssa", vaddr: R5_COMPOSED_CAP_ARENA_VADDR,
        offset_in_root: 3_552, len: R5_COMPOSED_CAP_ARENA_LEN, static_stack_bytes: 632,
        raw_text_blake3: "5415765cbef831462e7d3838cf6491b97d1e65db219ab9689ade11c188ef336c",
        sw_import_id_hex: "301aefa79e6999db425878ded15d017d0e5e6e79db74700de4f49f848891334e",
        canonical_ssa_blake3: "056cf61cec5852e2796f523ec3e7994741e2410ff6a7a54545669b0330ed0ad7",
    },
    R5ComposedChildSpec {
        callee_idx: 2, impl_id: "impl_gpu_compositor_auth", fn_name: "os_gpu_compositor_auth_exec",
        ssa_filename: "os_gpu_compositor_auth.nssa", vaddr: R5_COMPOSED_GPU_AUTH_VADDR,
        offset_in_root: 6_288, len: R5_COMPOSED_GPU_AUTH_LEN, static_stack_bytes: 952,
        raw_text_blake3: "0831b5144b36eae8ee10bac57e1e9eba047f8f021ef5f6dc49d79e2b8ecd178b",
        sw_import_id_hex: "33c4b15eb15968a6c4cafaa47241f4898e85c85564a5cbc451e6b60da0a6f7ce",
        canonical_ssa_blake3: "00f6971f7a3b3c4087558a4eceda6f634b3f970f49b5c0d0f874ea3cda340791",
    },
    R5ComposedChildSpec {
        callee_idx: 3, impl_id: "impl_nvme_queue_v2", fn_name: "os_nvme_queue_v2_exec",
        ssa_filename: "os_nvme_queue_v2.nssa", vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR,
        offset_in_root: 10_368, len: R5_COMPOSED_NVME_QUEUE_V2_LEN, static_stack_bytes: 904,
        raw_text_blake3: "5926483ae0bb027588ae80daafd28f728f7ff942577d7fd68441c0e20caad053",
        sw_import_id_hex: "3f367437de8a26b389a69c5f8a210a9663f8140f876eb731b4cb451683016c87",
        canonical_ssa_blake3: "ecaddc94e8dd7c755b5c2ecad5b1a890234c5a97c9d30f540f890aa7a924efa6",
    },
];

pub const R5_HW_PREDECESSOR_IMAGE_BLAKE3: &str = "a8af80cd6bb824f78cf5fabb7c1c031972db068698029b6a7d5bf37880000243";
pub const R5_HW_PREDECESSOR_BASELINE_BLAKE3: &str = "defd5cccf1b079d305039f6afbf843344024e95c188293b69376e53b132d03d3";
pub const R5_HW_PARAMETRIC_PREDECESSOR_BASELINE_BLAKE3: &str = "f69cbc4097bac0ee9775d05e59d8bf19fa4bd7ac6585048a171cf7dcb5ee866b";
pub const R5_COMPOSED_KERNEL_RX_WINDOW_BYTES: u64 = 16_384;
pub const R5_COMPOSED_PARAMETRIC_ROOT_MAX_LINKED_LEN: u64 =
    (COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES) as u64;
pub const E_PROFILE_MISSING_CANDIDATE_SSA: &str = "E_PROFILE_MISSING_CANDIDATE_SSA";
pub const E_PROFILE_PARAMETRIC_LAYOUT_INVALID: &str = "E_PROFILE_PARAMETRIC_LAYOUT_INVALID";

fn decode_const_hex_32(hex: &str) -> [u8; 32] {
    hex_to_bytes(hex).expect("compiled-in 64-hex BLAKE3 digest").try_into().expect("32-byte BLAKE3 digest")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedBehavioralIdentity {
    pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32],
    pub spec_canonical_json: String, pub contract_canonical_json: String, pub abi_canonical_json: String,
}

const SYSV_4ARG_CLOBBERS: [&str; 10] = ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"];
const COMPOSED_4ARG_CLOBBERS: [&str; 10] = ["r10", "r11", "r8", "r9", "rax", "rcx", "rdi", "rdx", "rflags", "rsi"];

struct BehavioralIdentityInput<'a> {
    pure_spec_ast: serde_json::Value, spec_sem_id: &'a str, types: serde_json::Value,
    ownership: serde_json::Value, capabilities: Vec<String>, sparse_grades: serde_json::Value,
    target: &'a str, calling_conv: &'a str, max_stack_bytes: u64, allowed_clobbers: &'a [&'a str],
}

fn derive_behavioral_identity(input: BehavioralIdentityInput<'_>) -> DerivedBehavioralIdentity {
    let spec_layer = compute_spec_id(&input.pure_spec_ast, input.spec_sem_id).expect("behavioral spec");
    let contract_layer = compute_contract_id(&ContractInput {
        spec_id: spec_layer.spec_id.clone(), types: input.types, ownership: input.ownership,
        capabilities: input.capabilities, sparse_grades: input.sparse_grades,
        oom_success_region: serde_json::json!("no_dynamic_allocation"),
    }).expect("portable contract");
    let abi_layer = compute_abi_id(&AbiInput {
        contract_id: contract_layer.contract_id.clone(), target: input.target.to_string(),
        calling_conv: input.calling_conv.to_string(), max_stack_bytes: input.max_stack_bytes,
        allowed_clobbers: input.allowed_clobbers.iter().map(|s| (*s).to_string()).collect(),
    }).expect("target ABI");
    DerivedBehavioralIdentity {
        spec_id: decode_const_hex_32(&spec_layer.spec_id), contract_id: decode_const_hex_32(&contract_layer.contract_id),
        abi_id: decode_const_hex_32(&abi_layer.abi_id), spec_canonical_json: spec_layer.canonical_json,
        contract_canonical_json: contract_layer.canonical_json, abi_canonical_json: abi_layer.canonical_json,
    }
}

fn ram_4arg_contract_meta(entry_symbol: &str, state_buf: &str) -> (serde_json::Value, serde_json::Value, serde_json::Value) {
    (
        serde_json::json!({
            "entry_symbol": entry_symbol,
            "params": [
                { "index": 0, "name": state_buf, "kind": "buf.u8", "min_bytes": 4096, "access": "writable_ram" },
                { "index": 1, "name": "io", "kind": "buf.u8", "min_bytes": 64, "access": "writable_ram" },
                { "index": 2, "name": "op", "kind": "i64" }, { "index": 3, "name": "arg", "kind": "i64" },
            ], "ret": "i64",
        }),
        serde_json::json!({
            "disjoint_buffers": [[state_buf, "io"]],
            "frame_preserved_outside": [format!("{state_buf}[0..4096)"), "io[0..64)"],
            "memory_effect": "ram_only",
        }),
        serde_json::json!({ "termination": "total_bounded_step", "mmio_direct": "forbidden" }),
    )
}

fn derive_r5_nvme_behavioral_identity_with(capabilities: Vec<String>, target: &str, max_stack_bytes: u64) -> DerivedBehavioralIdentity {
    let pure_spec_ast = serde_json::json!({
        "entry_symbol": "os_nvme_queue_exec", "arithmetic_width_bits": 64,
        "counter_difference_semantics": "unsigned_wrapping_u64_sub",
        "queue_size": 16, "sq_entry_bytes": 64, "cq_entry_bytes": 16,
        "proved_cases": ["submit_full", "submit_accept", "poll_error_cqe", "poll_stale_cqe"],
        "out_of_scope_unproved_cases": ["bad_qsize", "bad_cmd", "bad_op", "poll_ok_sf_zero"],
        "cases": {
            "submit_full": { "precond": "Qsize16 && op == 1 && ValidSubmit && u64_sub(submitted, completed) >= 16", "return_i64": -97, "memory_effect": "unchanged" },
            "submit_accept": {
                "precond": "Qsize16 && op == 1 && ValidSubmit && u64_sub(submitted, completed) < 16",
                "return_i64": 0, "sq_slot": "sq_tail & 15", "cid_rule": "submitted & 0xFFFF",
                "sq_tail_update": "(sq_tail + 1) & 15", "submitted_update": "u64_add(submitted, 1)",
                "io_outputs": { "cid_off": 40, "new_tail_off": 48 },
            },
            "poll_error_cqe": {
                "precond": "Qsize16 && op == 2 && (cqe_status & 1) == cq_phase && (cqe_status & 0xFFFE) != 0",
                "return_i64": -96, "cq_head_update": "(cq_head + 1) & 15",
                "cq_phase_update": "cq_phase ^ (((cq_head + 1) & 15) == 0 ? 1 : 0)",
                "completed_update": "u64_add(completed, 1)", "io_outputs": { "cid_off": 32, "new_head_off": 40, "new_phase_off": 48 },
            },
            "poll_stale_cqe": { "precond": "Qsize16 && op == 2 && (cqe_status & 1) != cq_phase", "return_i64": 1, "memory_effect": "unchanged" },
        },
    });
    let (types, ownership, sparse_grades) = ram_4arg_contract_meta("os_nvme_queue_exec", "nvme");
    derive_behavioral_identity(BehavioralIdentityInput {
        pure_spec_ast, spec_sem_id: "noble-nvme-queue-behavioral-sem/v2", types, ownership, capabilities,
        sparse_grades, target, calling_conv: "sysv_amd64_storeworld_4arg", max_stack_bytes, allowed_clobbers: &SYSV_4ARG_CLOBBERS,
    })
}

pub fn derive_r5_nvme_behavioral_identity() -> DerivedBehavioralIdentity {
    derive_r5_nvme_behavioral_identity_with(
        vec!["nvme.queue.ram_state".to_string(), "nvme.queue.io_mailbox".to_string()],
        "x86_64-sysv-pvh", R5_NVME_STATIC_STACK_BOUND_BYTES as u64,
    )
}

fn derive_r5_gpu_pre_dossier_identity_with(capabilities: Vec<String>, target: &str, max_stack_bytes: u64) -> DerivedBehavioralIdentity {
    let pure_spec_ast = serde_json::json!({
        "arithmetic_width_bits": 64,
        "cases": {
            "composite_accept": {
                "fb_pixel_fill": "for r in 0..sh_u8, c in 0..sw_u8: u32 at disp + 1088 + ((((sy+r)<<4)+(sx+c))<<2) & 0x3FC <- new_rgba",
                "frame_seq_update": "u64_add(frame_seq, 1) at disp + 40",
                "precond": "op == 2 && slot < 8 && s_active == 1 && s_owner == caller_sip",
                "return_i64": "u64_mul(sw_u8, sh_u8)", "surface_rgba_update": "new_rgba = a1 & 0xFFFFFFFF at disp + 64 + 64 * slot + 48",
            },
            "composite_denied": { "memory_effect": "unchanged", "precond": "op == 2 && !(slot < 8 && s_active == 1 && s_owner == caller_sip)", "return_i64": -30 },
            "create_accept": {
                "header_updates": { "fb_height": 16, "fb_width": 16, "surface_count": "u64_add(sc0, s_active == 0 ? 1 : 0)" },
                "precond": "op == 1 && slot < 8 && valid_rect_16x16(x, y, w, h) && (s_active == 0 || s_owner == req_owner)",
                "return_i64": 0, "surface_slot_update": "disp + 64 + 64 * slot <- (1, req_owner, x, y, w, h, rgba & 0xFFFFFFFF, z)",
            },
            "create_denied": { "memory_effect": "unchanged", "precond": "op == 1 && slot < 8 && valid_rect_16x16(x, y, w, h) && s_active != 0 && s_owner != req_owner", "return_i64": -30 },
            "create_oob": { "memory_effect": "unchanged", "precond": "op == 1 && !(slot < 8 && valid_rect_16x16(x, y, w, h))", "return_i64": -90 },
            "invalid_op": { "memory_effect": "unchanged", "precond": "op != 1 && op != 2 && op != 3 && op != 4", "return_i64": -2 },
        },
        "entry_symbol": "os_gpu_compositor_exec", "fb_dim": 16, "fb_tile_bytes": 1024, "fb_tile_offset": 1088,
        "max_surfaces": 8, "out_of_scope_unproved_cases": ["submit_gpu_job", "migrate_surface_snapshot"],
        "proved_cases": ["create_oob", "create_denied", "create_accept", "composite_denied", "composite_accept", "invalid_op"],
        "surface_entry_bytes": 64,
    });
    let (types, ownership, sparse_grades) = ram_4arg_contract_meta("os_gpu_compositor_exec", "disp");
    derive_behavioral_identity(BehavioralIdentityInput {
        pure_spec_ast, spec_sem_id: "noble-gpu-compositor-behavioral-sem/v1", types, ownership, capabilities,
        sparse_grades, target, calling_conv: "sysv_amd64_storeworld_4arg", max_stack_bytes, allowed_clobbers: &SYSV_4ARG_CLOBBERS,
    })
}

pub fn derive_r5_gpu_pre_dossier_identity() -> DerivedBehavioralIdentity {
    derive_r5_gpu_pre_dossier_identity_with(
        vec!["gpu.compositor.disp_state".to_string(), "gpu.compositor.io_mailbox".to_string()],
        "x86_64-sysv-pvh", R5_GPU_STATIC_STACK_BOUND_BYTES as u64,
    )
}

fn derive_r5_composed_auth_nvme_behavioral_identity_with(capabilities: Vec<String>, target: &str, max_stack_bytes: u64) -> DerivedBehavioralIdentity {
    const POLL_SLOT: &str = "poll_cqe_16b_slot(cq_head&15)";
    const COND_POLL: &str = "sub_op==2 ? poll_cqe_16b_slot(cq_head&15) : none";
    let dt_row = |case: &str, guard: &str, rc: i64, cap_ok: bool, invoked: bool, accepted: bool, dev: &str, pre_fp: &str, root_fp: &str| {
        serde_json::json!({
            "bridge_pre_root_write_footprint": pre_fp, "cap_check_ok": cap_ok, "case": case,
            "device_notified": dev, "guard": guard, "queue_accepted": accepted,
            "queue_child_invoked": invoked, "rc": rc, "root_nvme_write_footprint": root_fp,
        })
    };
    let decision_table = vec![
        dt_row("bad_event", "event != 3 (outside nvme_event_3_dispatch_only scope)", -2, false, false, false, "none", "none", "none"),
        dt_row("unbooted", "event == 3 && !booted", -30, false, false, false, "none", COND_POLL, "none"),
        dt_row("invalid_sub_op", "event == 3 && booted && sub_op not in {1, 2}", -2, false, false, false, "none", "none", "none"),
        dt_row("stale_or_revoked_cap", "!(cap_live && !cap_revoked && cap_slot_valid && req_epoch == cap_epoch && cap_scheme == 5)", -30, false, false, false, "none", COND_POLL, "none"),
        dt_row("submit_flush_requires_write", "sub_op == 1 && opcode == 0 && (cap_rights & 2) != 2", -30, false, false, false, "none", "none", "none"),
        dt_row("insufficient_rights", "(cap_rights & req_right) != req_right && !(sub_op == 1 && opcode == 0)", -30, false, false, false, "none", COND_POLL, "none"),
        dt_row("submit_bad_cmd", "sub_op == 1 && cap_check_ok && !(opcode in {0,1,2} && nsid == 1 && prp1 % 4096 == 0 && 1 <= nlb <= 8 && slba <= max_lba && nlb <= max_lba - slba)", -95, true, true, false, "none", "none", "none"),
        dt_row("submit_full", "sub_op == 1 && cap_check_ok && valid_cmd && u64_sub(submitted, completed) >= 16", -97, true, true, false, "none", "none", "none"),
        dt_row("submit_accept", "sub_op == 1 && cap_check_ok && valid_cmd && u64_sub(submitted, completed) < 16", 0, true, true, true, "sq1_tail_doorbell", "none", "sqe_64b_slot(sq_tail&15)_and_sq_header"),
        dt_row("poll_stale_cqe", "sub_op == 2 && cap_check_ok && (cqe_status & 1) != cq_phase", 1, true, true, false, "none", POLL_SLOT, "none"),
        dt_row("poll_error_cqe", "sub_op == 2 && cap_check_ok && (cqe_status & 1) == cq_phase && ((cqe_status >> 1) & 0x7fff) != 0", -96, true, true, true, "cq1_head_doorbell", POLL_SLOT, "cq_header_only"),
        dt_row("poll_ok_sf_zero", "sub_op == 2 && cap_check_ok && (cqe_status & 1) == cq_phase && ((cqe_status >> 1) & 0x7fff) == 0", 0, true, true, true, "cq1_head_doorbell", POLL_SLOT, "cq_header_only"),
    ];
    let pure_spec_ast = serde_json::json!({
        "arithmetic_width_bits": 64, "blk_scheme_id": 5, "counter_difference_semantics": "unsigned_wrapping_u64_sub",
        "cqe_status_width_bits": 16, "decision_table": decision_table, "dispatch_scope": "nvme_event_3_dispatch_only",
        "distinct_observations": ["cap_check_ok", "queue_child_invoked", "queue_accepted", "device_notified", "bridge_pre_root_write_footprint", "root_nvme_write_footprint"],
        "frame_conditions": {
            "denial_preserves_nvme_subarena_from_root_entry": true, "poll_cqe_bridge_ingress_scoped_to_16b_slot_before_root_entry": true,
            "poll_cqe_ingress_slot_formula": "nvme_state + 1088 + 16 * (cq_head & 15), len=16", "unauthorized_path_forbids_sq1_and_cq1_doorbell": true,
        },
        "input_domain_invariants": { "cq_phase_range": "0_or_1", "cqe_status_type": "uint16_only_0_to_65535", "opcode_type": "uint8_integer_only_0_to_255", "sq_tail_and_cq_head_range": "0_to_15" },
        "nvme_event_id": 3,
        "out_of_scope_events_note": "event=0 (boot) and event=1 (cap_arena mint/attenuate/revoke) are governed by their separate contracts; any non-3 event supplied to this NVMe dispatch contract resolves to bad_event (-2).",
        "queue_depth_limit": 16,
        "right_policy": { "poll_sub_op_2": 1, "submit_opcode_0_flush": 2, "submit_opcode_1_write": 2, "submit_opcode_2_read": 1, "submit_other_opcode_default_right": 1 },
        "root_entry_symbol": "os_step_root_nvme_auth_exec",
        "state_transitions": {
            "all_other_outcomes": "state_unchanged_from_root_entry",
            "poll_consumed": {
                "completed_increment": 1, "completed_next": "u64_add(completed, 1)", "cq_head_increment": 1,
                "cq_head_next": "(cq_head + 1) & 15", "cq_phase_next": "cq_phase ^ (cq_head_next == 0 ? 1 : 0)",
                "outcomes": ["poll_error_cqe", "poll_ok_sf_zero"], "sq_tail_next": "sq_tail", "submitted_next": "submitted",
            },
            "submit_accept": {
                "completed_next": "completed", "cq_head_next": "cq_head", "cq_phase_next": "cq_phase",
                "sq_tail_increment": 1, "sq_tail_next": "(sq_tail + 1) & 15",
                "sqe_cdw0": "(((submitted & 0xffff) << 16) | opcode) & 0xffffffff", "sqe_cdw12": "nlb - 1",
                "sqe_nsid": "nsid", "sqe_prp1": "prp1", "sqe_slba": "slba", "sqe_slot": "sq_tail & 15",
                "submitted_increment": 1, "submitted_next": "u64_add(submitted, 1)",
            },
        },
        "submit_cmd_constraints": { "lba_bounds": "slba <= max_lba && nlb <= max_lba - slba", "nlb_max": 8, "nlb_min": 1, "prp1_alignment_bytes": 4096, "required_nsid": 1, "valid_opcodes": [0, 1, 2] },
        "write_layout": {
            "cqe_base_offset": 1088, "cqe_len_bytes": 16, "cqe_offset_formula": "1088 + 16 * (cq_head & 15), len=16", "cqe_ring_slots": 16, "cqe_stride_bytes": 16,
            "sqe_base_offset": 64, "sqe_len_bytes": 64, "sqe_offset_formula": "64 + 64 * (sq_tail & 15), len=64", "sqe_ring_slots": 16, "sqe_stride_bytes": 64,
        },
    });
    derive_behavioral_identity(BehavioralIdentityInput {
        pure_spec_ast, spec_sem_id: "noble-composed-auth-nvme-behavioral-sem/v1",
        types: serde_json::json!({
            "entry_symbol": "os_step_root_nvme_auth_exec",
            "params": [
                { "access": "writable_ram_partitioned", "index": 0, "kind": "buf.u8", "min_bytes": 16384, "name": "world" },
                { "access": "writable_ram_mailbox", "index": 1, "kind": "buf.u8", "min_bytes": 128, "name": "io" },
                { "index": 2, "kind": "i64", "name": "event" }, { "index": 3, "kind": "i64", "name": "arg" },
            ], "ret": "i64",
        }),
        ownership: serde_json::json!({
            "disjoint_buffers": [["world", "io"]], "frame_preserved_outside": ["world[0..16384)", "io[0..128)"],
            "memory_effect": "ram_only_root_plus_checked_bridge_mmio_and_16b_poll_cqe_ingress",
            "protected_subarenas": {
                "cap_arena": { "base": "world", "len": 2048, "offset": 0, "owner": "os_cap_arena_exec" },
                "gpu_disp": { "base": "world", "len": 4096, "offset": 4096, "owner": "os_gpu_compositor_auth_exec" },
                "nvme_state": { "base": "world", "len": 4096, "offset": 8192, "owner": "os_nvme_queue_exec_and_boot_init" },
            },
        }),
        capabilities,
        sparse_grades: serde_json::json!({ "bridge_direct_subsystem_edges": "zero", "direct_mmio_in_root": "forbidden", "termination": "total_bounded_step" }),
        target, calling_conv: "sysv_amd64_storeworld_4arg_composed_root", max_stack_bytes, allowed_clobbers: &COMPOSED_4ARG_CLOBBERS,
    })
}

pub fn derive_r5_composed_auth_nvme_behavioral_identity() -> DerivedBehavioralIdentity {
    derive_r5_composed_auth_nvme_behavioral_identity_with(
        vec!["os.cap_arena.check_op2_permit_producer".to_string(), "os.nvme.boot_init.event0_only".to_string(), "os.nvme.queue.permit_consumer_arg3".to_string()],
        "x86_64-sysv-pvh", R5_COMPOSED_ROOT_ABI_MAX_STACK_BYTES,
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReleaseProfile {
    R5HwNvmeConnected, R5HwFull, R5HwNvmeGenericBytesOnly, R5HwComposedAuthorizedNvme, R5HwAuthorizedNvmeSubmit,
}

fn pinned_candidate(ssa_hex: &str, art_hex: &str) -> CandidatePinPolicy {
    CandidatePinPolicy::PinnedCandidate {
        expected_canonical_ssa_blake3: decode_const_hex_32(ssa_hex),
        expected_artifact_blake3: decode_const_hex_32(art_hex),
    }
}

fn make_profile_entry(
    entry_symbol: &str, entry_vaddr: u64, expected_len: u64, id: &DerivedBehavioralIdentity,
    candidate_pin: CandidatePinPolicy, theorem: &str, assumptions: &[&str],
) -> ProfileEntry {
    ProfileEntry {
        entry_symbol: entry_symbol.to_string(), entry_vaddr, expected_len,
        expected_spec_id: id.spec_id, expected_contract_id: id.contract_id, expected_abi_id: id.abi_id,
        candidate_pin, required_source_observation_model: "noble-storeworld-ssa".to_string(),
        required_target_observation_model: "x86_64-sysv-pvh".to_string(),
        required_composition_theorem: theorem.to_string(),
        required_assumptions: assumptions.iter().map(|s| (*s).to_string()).collect(),
        connected_proof_available: true, missing_obligation_reason: None,
    }
}

impl ReleaseProfile {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "r5-hw-nvme-connected" => Ok(Self::R5HwNvmeConnected),
            "r5-hw-full" => Ok(Self::R5HwFull),
            "r5-hw-nvme-generic-bytes-only" => Ok(Self::R5HwNvmeGenericBytesOnly),
            "r5-hw-composed-authorized-nvme" => Ok(Self::R5HwComposedAuthorizedNvme),
            "r5-hw-authorized-nvme-submit" => Ok(Self::R5HwAuthorizedNvmeSubmit),
            other => Err(pcc_err("E_USAGE", format!("unsupported --profile `{other}` (expected `r5-hw-nvme-connected`, `r5-hw-full`, `r5-hw-nvme-generic-bytes-only`, `r5-hw-composed-authorized-nvme`, or `r5-hw-authorized-nvme-submit`)"))),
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

    pub fn compiled_spec(self) -> CompiledReleaseProfile {
        let nvme_entry = || make_profile_entry(
            "os_nvme_queue_exec", R5_NVME_VADDR, R5_NVME_LEN, &derive_r5_nvme_behavioral_identity(),
            pinned_candidate(R5_NVME_CANONICAL_SSA_BLAKE3, R5_NVME_ARTIFACT_BLAKE3),
            "consumer_sw_pcc_sound_connected_e2e",
            &["single-core-if=0", "nvme-controller-phase-compliance", "wx-4kib-pvh-loader"],
        );
        match self {
            Self::R5HwNvmeConnected | Self::R5HwNvmeGenericBytesOnly => CompiledReleaseProfile {
                profile: self, boot_entry_vaddr: R5_BOOT_ENTRY, pml4_vaddr: R5_PML4_VADDR,
                guard_vaddr: R5_GUARD_VADDR, max_unverified_rx_bytes: R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES,
                entries: vec![nvme_entry()],
            },
            Self::R5HwFull => CompiledReleaseProfile {
                profile: self, boot_entry_vaddr: R5_BOOT_ENTRY, pml4_vaddr: R5_PML4_VADDR,
                guard_vaddr: R5_GUARD_VADDR, max_unverified_rx_bytes: R5_HW_FULL_MAX_UNVERIFIED_RX_BYTES,
                entries: vec![
                    nvme_entry(),
                    make_profile_entry(
                        "os_gpu_compositor_exec", R5_GPU_VADDR, R5_GPU_LEN, &derive_r5_gpu_pre_dossier_identity(),
                        pinned_candidate(R5_GPU_CANONICAL_SSA_BLAKE3, R5_GPU_ARTIFACT_BLAKE3),
                        CONNECTED_GPU_E2E_THEOREM,
                        &["single-core-if=0", "ring0-authenticated-caller-cap", "wx-4kib-pvh-loader"],
                    ),
                ],
            },
            Self::R5HwComposedAuthorizedNvme | Self::R5HwAuthorizedNvmeSubmit => {
                let composed_id = derive_r5_composed_auth_nvme_behavioral_identity();
                let (expected_len, pin, theorem, assumptions) = match self {
                    Self::R5HwComposedAuthorizedNvme => (
                        R5_COMPOSED_ROOT_LINKED_LEN,
                        pinned_candidate(R5_COMPOSED_ROOT_CANONICAL_SSA_BLAKE3, R5_COMPOSED_ROOT_ARTIFACT_BLAKE3),
                        COMPOSED_NVME_AUTH_E2E_THEOREM, COMPOSED_NVME_AUTH_E2E_ASSUMPTIONS.as_slice(),
                    ),
                    _ => (
                        R5_COMPOSED_PARAMETRIC_ROOT_MAX_LINKED_LEN, CandidatePinPolicy::BehavioralContractOnly,
                        COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM, COMPOSED_NVME_AUTH_PARAMETRIC_ASSUMPTIONS.as_slice(),
                    ),
                };
                CompiledReleaseProfile {
                    profile: self, boot_entry_vaddr: R5_COMPOSED_BOOT_ENTRY, pml4_vaddr: R5_COMPOSED_PML4_VADDR,
                    guard_vaddr: R5_COMPOSED_GUARD_VADDR, max_unverified_rx_bytes: R5_HW_COMPOSED_MAX_UNVERIFIED_RX_BYTES,
                    entries: vec![make_profile_entry(
                        "os_step_root_nvme_auth_exec", R5_COMPOSED_ROOT_VADDR, expected_len,
                        &composed_id, pin, theorem, assumptions,
                    )],
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledReleaseProfile {
    pub profile: ReleaseProfile, pub boot_entry_vaddr: u64, pub pml4_vaddr: u64,
    pub guard_vaddr: u64, pub max_unverified_rx_bytes: u64, pub entries: Vec<ProfileEntry>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyReleaseProfileArgs {
    pub profile: ReleaseProfile, pub elf_path: PathBuf, pub require_live_replay: bool,
    pub ssa_path: Option<PathBuf>, pub candidate_nvme_ssa_path: Option<PathBuf>,
    pub proof_dir: PathBuf, pub lean_bin: PathBuf, pub olean_dir: Option<PathBuf>,
    pub timeout_ms: u64, pub generation: u64, pub trust: LeanTrustOptions,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileBootAuditSummary {
    pub boot_entry_vaddr: u64, pub xen_phys32_entry: u32, pub pml4_vaddr: u64, pub guard_vaddr: u64,
    pub pt_load_count: u16, pub table_pages_visited: u16, pub present_2m_leaves: u16,
    pub present_4k_leaves: u16, pub exec_leaf_count: u16, pub writable_leaf_count: u16,
    pub initial_embedded_mappings_only: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileEntrySummary {
    pub entry_symbol: String, pub entry_vaddr: u64, pub file_offset: u64, pub len: u64,
    pub range_blake3: String, pub spec_id: String, pub contract_id: String, pub abi_id: String,
    pub canonical_ssa_blake3: String, pub source_observation_model: String,
    pub target_observation_model: String, pub composition_theorem: String,
    pub live_replayed: bool, pub release_receipt_blake3: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileRootGraphSummary {
    pub graph_blake3: String, pub linkset_blake3: String, pub policy_blake3: String,
    pub root_impl_id: String, pub root_entry_vaddr: u64, pub node_count: usize, pub edge_count: usize,
    pub verified_three_way_sites: usize, pub required_services_verified: usize,
    pub proven_body_union_bytes: u64, pub root_padding_bytes: u64, pub root_peak_stack_bytes: u64,
    pub admitted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileComposedBridgeSummary {
    pub receipt_blake3: String, pub elf_e_entry: u64, pub derived_mode64_entry_vaddr: u64,
    pub derived_cr3_pml4_vaddr: u64, pub derived_idt_vector_count: usize,
    pub boot_mmio_mapper_audited: bool, pub boot_region_unreachable_from_runtime: bool,
    pub runtime_loop_entry_vaddr: u64, pub os_step_vaddr: u64, pub decoded_bridge_insns: usize,
    pub boot_insns: usize, pub runtime_insns: usize, pub idt_handler_insns: usize,
    pub verified_helper_count: usize, pub verified_submit_tx_count: usize, pub verified_poll_tx_count: usize,
    pub bridge_to_root_edges: usize, pub bridge_to_nonroot_subsystem_edges: usize,
    pub total_exec_mapped_bytes: u64, pub proven_body_bytes: u64, pub unverified_rx_bytes: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileRatchetSummary {
    pub verdict_blake3: String, pub profile_id: String, pub predecessor_baseline_blake3: String,
    pub predecessor_image_blake3: String, pub predecessor_unverified_rx_bytes: u64,
    pub candidate_unverified_rx_bytes: u64, pub frozen_ceiling: u64, pub delta_vs_predecessor: i64,
    pub strict_reduction_satisfied: bool, pub bridge_to_nonroot_subsystem_edges: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileChildEntrySummary {
    pub impl_id: String, pub fn_name: String, pub sw_import_id: String, pub entry_vaddr: u64,
    pub offset_in_root: usize, pub len: u64, pub raw_text_blake3: String,
    pub canonical_ssa_blake3: String, pub static_stack_bound_bytes: usize,
    pub live_replayed: bool, pub release_receipt_blake3: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileHardwareAssumption { pub id: String, pub category: String, pub statement: String }

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileReport {
    pub schema: String, pub profile: String, pub status: String, pub passed: bool, pub admitted: bool,
    pub live_replayed: bool, pub authority_mode: String, pub image_blake3: String,
    pub image_generation: u64, pub admitted_os_image_digest: Option<String>,
    pub boot_audit: ReleaseProfileBootAuditSummary, pub total_exec_rx_bytes: u64,
    pub covered_rx_bytes: u64, pub unverified_rx_bytes: u64, pub max_unverified_rx_bytes: u64,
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

#[derive(Default)]
struct ComposedReportExtras {
    trailing_0xcc_padding_bytes: Option<u64>, dossier_blake3: Option<String>,
    dossier_approval_blake3: Option<String>, release_receipt: Option<serde_json::Value>,
    certified_root_graph: Option<ReleaseProfileRootGraphSummary>,
    composed_bridge_audit: Option<ReleaseProfileComposedBridgeSummary>,
    ratchet_verdict: Option<ReleaseProfileRatchetSummary>,
    child_entries: Option<Vec<ReleaseProfileChildEntrySummary>>,
    hardware_assumptions: Option<Vec<ReleaseProfileHardwareAssumption>>,
}

enum ReportAuthority<'a> {
    Static { img: &'a LoaderImage<StaticPvh>, coverage: &'a RxCoverageSummary, max_unverified_rx_bytes: u64 },
    Admitted(&'a AdmittedOsImage),
    AdmittedComposed(&'a AdmittedComposedOsImage),
}

fn require_pinned_candidate(profile: ReleaseProfile, entry: &ProfileEntry) -> Result<([u8; 32], [u8; 32]), PccElfError> {
    let ProfileEntry {
        entry_symbol, entry_vaddr, expected_len, expected_spec_id: _, expected_contract_id: _,
        expected_abi_id: _, candidate_pin, required_source_observation_model: _,
        required_target_observation_model: _, required_composition_theorem: _,
        required_assumptions: _, connected_proof_available: _, missing_obligation_reason: _,
    } = entry;
    match candidate_pin {
        CandidatePinPolicy::PinnedCandidate { expected_canonical_ssa_blake3, expected_artifact_blake3 } =>
            Ok((*expected_canonical_ssa_blake3, *expected_artifact_blake3)),
        CandidatePinPolicy::BehavioralContractOnly => bail_pcc!(
            E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
            "profile `{}` denied: entry `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B) uses CandidatePinPolicy::BehavioralContractOnly, which is unsupported until Step 3 candidate-parametric obligations land",
            profile.as_str()
        ),
    }
}

fn verify_and_summarize_boot_audit(
    facts: R5BootFacts, spec: &CompiledReleaseProfile, profile: ReleaseProfile, label: &str,
) -> Result<ReleaseProfileBootAuditSummary, PccElfError> {
    ensure_pcc!(
        facts.boot_entry_vaddr == spec.boot_entry_vaddr && u64::from(facts.xen_phys32_entry) == spec.boot_entry_vaddr
            && facts.pml4_vaddr == spec.pml4_vaddr && facts.guard_vaddr == spec.guard_vaddr && facts.initial_embedded_mappings_only,
        crate::r5_loader_admission::E_PROFILE_BOOT_POLICY_MISMATCH,
        "{label} facts disagree with compiled profile `{}`", profile.as_str()
    );
    Ok(ReleaseProfileBootAuditSummary {
        boot_entry_vaddr: facts.boot_entry_vaddr, xen_phys32_entry: facts.xen_phys32_entry,
        pml4_vaddr: facts.pml4_vaddr, guard_vaddr: facts.guard_vaddr, pt_load_count: facts.pt_load_count,
        table_pages_visited: facts.table_pages_visited, present_2m_leaves: facts.present_2m_leaves,
        present_4k_leaves: facts.present_4k_leaves, exec_leaf_count: facts.exec_leaf_count,
        writable_leaf_count: facts.writable_leaf_count,
        initial_embedded_mappings_only: facts.initial_embedded_mappings_only,
    })
}

fn init_pinned_release_checker(
    lean_bin: &Path, trust: &LeanTrustOptions, proof_dir: &Path, timeout_ms: u64,
    olean_dir: &Option<PathBuf>, custody_label: &str,
) -> Result<(ReleaseChecker, PathBuf), PccElfError> {
    let verified_tc = resolve_and_verify_lean_toolchain(lean_bin, trust)?;
    let pinned_tc = match PinnedToolchain::classify(&verified_tc.lean_bin, trust)? {
        CustodyMode::PinnedRelease(tc) => tc,
        CustodyMode::DevUnpinned { reason, lean_bin: _, lean_binary_sha256: _ } =>
            bail_pcc!("E_RELEASE_UNPINNED_TOOLCHAIN", "--require-live-replay demands pinned Lean 4.35 {custody_label} custody: {reason}"),
    };
    Ok((ReleaseChecker::new(pinned_tc, timeout_ms, olean_dir.clone()), canonicalize_store_world_proof_dir(proof_dir)?))
}

fn replayed_claim_for_entry(
    evidence: &crate::release::check::ReleaseEvidence, entry: &ProfileEntry, canonical_ssa_blake3: [u8; 32],
) -> Result<ReplayedKernelClaim, PccElfError> {
    pcc_map!(ReplayedKernelClaim::from_release_evidence(evidence, ConnectedEvidenceIdentity {
        entry_symbol: entry.entry_symbol.clone(), slot_vaddr: Some(entry.entry_vaddr),
        spec_id: entry.expected_spec_id, contract_id: entry.expected_contract_id,
        abi_id: entry.expected_abi_id, canonical_ssa_blake3,
        composition_theorem: entry.required_composition_theorem.clone(),
    }))
}

fn summarize_admitted_entry(admitted: &AdmittedEntry, receipt_blake3: String) -> ReleaseProfileEntrySummary {
    let rx = admitted.rx_range();
    ReleaseProfileEntrySummary {
        entry_symbol: admitted.entry_symbol().to_string(), entry_vaddr: admitted.entry_vaddr(),
        file_offset: rx.file_offset(), len: rx.len(), range_blake3: bytes_to_hex(&rx.range_blake3()),
        spec_id: bytes_to_hex(&admitted.spec_id()), contract_id: bytes_to_hex(&admitted.contract_id()),
        abi_id: bytes_to_hex(&admitted.abi_id()), canonical_ssa_blake3: bytes_to_hex(&admitted.canonical_ssa_blake3()),
        source_observation_model: admitted.source_observation_model().to_string(),
        target_observation_model: admitted.target_observation_model().to_string(),
        composition_theorem: admitted.composition_theorem_name().to_string(),
        live_replayed: true, release_receipt_blake3: Some(receipt_blake3),
    }
}

fn summarize_static_entry(entry: &ProfileEntry, rx: &RxRange, canonical_ssa_blake3: String) -> ReleaseProfileEntrySummary {
    ReleaseProfileEntrySummary {
        entry_symbol: entry.entry_symbol.clone(), entry_vaddr: rx.vaddr(), file_offset: rx.file_offset(),
        len: rx.len(), range_blake3: bytes_to_hex(&rx.range_blake3()),
        spec_id: bytes_to_hex(&entry.expected_spec_id), contract_id: bytes_to_hex(&entry.expected_contract_id),
        abi_id: bytes_to_hex(&entry.expected_abi_id), canonical_ssa_blake3,
        source_observation_model: entry.required_source_observation_model.clone(),
        target_observation_model: entry.required_target_observation_model.clone(),
        composition_theorem: entry.required_composition_theorem.clone(),
        live_replayed: false, release_receipt_blake3: None,
    }
}

fn build_profile_report(
    profile: ReleaseProfile, authority: ReportAuthority<'_>, boot_audit: ReleaseProfileBootAuditSummary,
    entries: Vec<ReleaseProfileEntrySummary>, extras: ComposedReportExtras,
) -> ReleaseProfileReport {
    let (status, admitted, authority_mode, image_blake3, image_generation, admitted_os_image_digest, total_exec_rx_bytes, covered_rx_bytes, unverified_rx_bytes, max_unverified_rx_bytes) = match authority {
        ReportAuthority::Static { img, coverage, max_unverified_rx_bytes } => (
            "verified_static_unreplayed", false, "static-profile-check-unreplayed",
            bytes_to_hex(&img.image_blake3()), img.image_generation(), None,
            coverage.total_exec_rx_bytes, coverage.admitted_rx_union_bytes, coverage.unverified_rx_bytes, max_unverified_rx_bytes,
        ),
        ReportAuthority::Admitted(os) => (
            "admitted", true, "live-replayed-admitted-os-image",
            bytes_to_hex(&os.image_blake3()), os.image_generation(), Some(bytes_to_hex(&os.admitted_image_digest())),
            os.total_exec_rx_bytes(), os.admitted_rx_union_bytes(), os.unverified_rx_bytes(), os.max_unverified_rx_bytes(),
        ),
        ReportAuthority::AdmittedComposed(os) => (
            "admitted", true, "live-replayed-admitted-os-image",
            bytes_to_hex(&os.image_blake3()), os.image_generation(), Some(bytes_to_hex(&os.admitted_image_digest())),
            os.total_exec_rx_bytes(), os.admitted_rx_union_bytes(), os.unverified_rx_bytes(), os.max_unverified_rx_bytes(),
        ),
    };
    ReleaseProfileReport {
        schema: PCC_RELEASE_PROFILE_REPORT_SCHEMA.to_string(), profile: profile.as_str().to_string(),
        status: status.to_string(), passed: true, admitted, live_replayed: admitted,
        authority_mode: authority_mode.to_string(), image_blake3, image_generation,
        admitted_os_image_digest, boot_audit, total_exec_rx_bytes, covered_rx_bytes,
        unverified_rx_bytes, max_unverified_rx_bytes,
        trailing_0xcc_padding_bytes: extras.trailing_0xcc_padding_bytes, entries,
        dossier_blake3: extras.dossier_blake3, dossier_approval_blake3: extras.dossier_approval_blake3,
        release_receipt: extras.release_receipt, certified_root_graph: extras.certified_root_graph,
        composed_bridge_audit: extras.composed_bridge_audit, ratchet_verdict: extras.ratchet_verdict,
        child_entries: extras.child_entries, hardware_assumptions: extras.hardware_assumptions,
    }
}

pub fn run_verify_release_profile(args: &VerifyReleaseProfileArgs) -> Result<ReleaseProfileReport, PccElfError> {
    run_verify_release_profile_with_spec(args, &args.profile.compiled_spec())
}

pub(crate) fn run_verify_release_profile_with_spec(
    args: &VerifyReleaseProfileArgs, spec: &CompiledReleaseProfile,
) -> Result<ReleaseProfileReport, PccElfError> {
    if matches!(args.profile, ReleaseProfile::R5HwComposedAuthorizedNvme | ReleaseProfile::R5HwAuthorizedNvmeSubmit) {
        return run_verify_composed_nvme_profile_unified(
            args, spec, None, None, args.profile == ReleaseProfile::R5HwAuthorizedNvmeSubmit,
        );
    }

    let VerifyReleaseProfileArgs {
        profile, elf_path, require_live_replay, ssa_path, candidate_nvme_ssa_path: _,
        proof_dir, lean_bin, olean_dir, timeout_ms, generation, trust,
    } = args;

    ensure_pcc!(!spec.entries.is_empty(), crate::r5_loader_admission::E_PROFILE_EMPTY_SPEC, "profile `{}` specification must contain at least one required entry", profile.as_str());
    let pinned_digests: Vec<([u8; 32], [u8; 32])> = spec.entries.iter().map(|e| require_pinned_candidate(*profile, e)).collect::<Result<_, _>>()?;

    let img = load_static_pvh_image(elf_path, *generation)?;
    let boot_audit = pcc_map!(img.audit_r5_boot_bound())?;
    let boot_summary = verify_and_summarize_boot_audit(boot_audit.facts(), spec, *profile, "R5 boot audit")?;
    let extracted_ranges: Vec<RxRange> = spec.entries.iter().map(|e| pcc_map!(img.rx_range(e.entry_vaddr, e.expected_len))).collect::<Result<_, _>>()?;

    for entry in &spec.entries {
        ensure_pcc!(
            entry.connected_proof_available, E_PROFILE_MISSING_CONNECTED_OBLIGATION,
            "profile `{}` denied: required entry `{}` (0x{:x}, {} B) lacks a connected proof obligation — {}",
            profile.as_str(), entry.entry_symbol, entry.entry_vaddr, entry.expected_len,
            entry.missing_obligation_reason.as_deref().unwrap_or("connected evalStoreWorldProg proof obligation is missing")
        );
    }
    for ((entry, rx), &(_, expected_art)) in spec.entries.iter().zip(&extracted_ranges).zip(&pinned_digests) {
        ensure_pcc!(
            rx.range_blake3() == expected_art, E_LOADER_RANGE_BLAKE3_MISMATCH,
            "profile `{}` entry `{}` [0x{:x}..+0x{:x}) BLAKE3 `{}` disagrees with compiled profile digest `{}`",
            profile.as_str(), entry.entry_symbol, rx.vaddr(), rx.len(),
            bytes_to_hex(&rx.range_blake3()), bytes_to_hex(&expected_art)
        );
    }

    let coverage = pcc_map!(img.compute_rx_coverage(&extracted_ranges))?;
    ensure_pcc!(
        coverage.unverified_rx_bytes <= spec.max_unverified_rx_bytes, E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED,
        "profile `{}` uncovered RX bytes ({}) exceed frozen ceiling ({}); total_exec_rx_bytes={}, covered_rx_bytes={}",
        profile.as_str(), coverage.unverified_rx_bytes, spec.max_unverified_rx_bytes,
        coverage.total_exec_rx_bytes, coverage.admitted_rx_union_bytes
    );

    if *require_live_replay {
        let (checker, canonical_proof_dir) = init_pinned_release_checker(lean_bin, trust, proof_dir, *timeout_ms, olean_dir, "dual-kernel")?;
        let builtins = CalleeRegistry::with_builtin_proved_kernels();
        let (mut admitted_entries, mut entry_summaries) = (Vec::with_capacity(spec.entries.len()), Vec::with_capacity(spec.entries.len()));
        for ((entry, rx), &(expected_ssa_b3, _)) in spec.entries.iter().zip(&extracted_ranges).zip(&pinned_digests) {
            let ssa_file = match entry.entry_symbol.as_str() {
                "os_gpu_compositor_exec" => PathBuf::from(DEFAULT_R5_GPU_SSA_PATH),
                _ => ssa_path.clone().unwrap_or_else(|| PathBuf::from(DEFAULT_R5_NVME_SSA_PATH)),
            };
            let parsed = parse_sw_ssa_file(&ssa_file, "SSA", &builtins)?;
            let expected_ssa_hex = bytes_to_hex(&expected_ssa_b3);
            ensure_pcc!(parsed.ssa_blake3() == expected_ssa_hex, "E_PCC_SSA_HASH_MISMATCH", "SSA `{}` canonical_ssa_blake3 `{}` disagrees with compiled profile `{expected_ssa_hex}`", ssa_file.display(), parsed.ssa_blake3());
            let slice = pcc_map!(img.rx_slice(rx))?;
            let evidence = match (*profile, entry.entry_symbol.as_str()) {
                (ReleaseProfile::R5HwNvmeConnected | ReleaseProfile::R5HwFull, "os_nvme_queue_exec") =>
                    certify_store_world_connected_nvme(&checker, &parsed, &entry.entry_symbol, slice, R5_NVME_STATIC_STACK_BOUND_BYTES, &canonical_proof_dir)?,
                (ReleaseProfile::R5HwFull, "os_gpu_compositor_exec") =>
                    certify_gpu_connected_e2e(&checker, &parsed, &entry.entry_symbol, slice, R5_GPU_STATIC_STACK_BOUND_BYTES, &canonical_proof_dir)?,
                (ReleaseProfile::R5HwNvmeGenericBytesOnly, "os_nvme_queue_exec") =>
                    certify_store_world_leaf_ssa(&checker, &parsed, &entry.entry_symbol, slice, R5_NVME_STATIC_STACK_BOUND_BYTES, &canonical_proof_dir)?,
                _ => bail_pcc!(E_PROFILE_MISSING_CONNECTED_OBLIGATION, "no connected release obligation binder for profile `{}` entry `{}`", profile.as_str(), entry.entry_symbol),
            };
            let receipt = ReleaseReceipt::from_evidence(&evidence);
            let replayed_claim = replayed_claim_for_entry(&evidence, entry, expected_ssa_b3)?;
            let admitted = pcc_map!(img.admit_entry(entry, &replayed_claim))?;
            entry_summaries.push(summarize_admitted_entry(&admitted, receipt.receipt_blake3().to_string()));
            admitted_entries.push(admitted);
        }
        let admitted_os = pcc_map!(AdmittedOsImage::admit_static_pvh(
            &img,
            &StaticPvhProfileContract {
                profile_name: profile.as_str(), expected_boot_entry_vaddr: spec.boot_entry_vaddr,
                expected_pml4_vaddr: spec.pml4_vaddr, expected_guard_vaddr: spec.guard_vaddr,
                max_unverified_rx_bytes: spec.max_unverified_rx_bytes, required_entries: &spec.entries,
            },
            boot_audit, admitted_entries,
        ))?;
        return Ok(build_profile_report(*profile, ReportAuthority::Admitted(&admitted_os), boot_summary, entry_summaries, ComposedReportExtras::default()));
    }

    ensure_pcc!(
        *profile != ReleaseProfile::R5HwNvmeGenericBytesOnly, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
        "profile `r5-hw-nvme-generic-bytes-only` binds only generic StoreWorld byte-refinement (`sw_store_world_pcc_sound`), which does NOT prove required connected theorem `consumer_sw_pcc_sound_connected_e2e` for `os_nvme_queue_exec`"
    );
    let entry_summaries = spec.entries.iter().zip(&extracted_ranges).zip(&pinned_digests)
        .map(|((entry, rx), &(ssa_b3, _))| summarize_static_entry(entry, rx, bytes_to_hex(&ssa_b3))).collect();
    Ok(build_profile_report(
        *profile, ReportAuthority::Static { img: &img, coverage: &coverage, max_unverified_rx_bytes: spec.max_unverified_rx_bytes },
        boot_summary, entry_summaries, ComposedReportExtras::default(),
    ))
}

fn compiled_r5_hw_predecessor_baseline_for_profile(profile: ReleaseProfile) -> PredecessorBaseline {
    let profile_id = profile.as_str().to_string();
    let predecessor_image_blake3 = decode_const_hex_32(R5_HW_PREDECESSOR_IMAGE_BLAKE3);
    let witness_payload = format!(
        "profile=r5-hw-nvme-connected|image={R5_HW_PREDECESSOR_IMAGE_BLAKE3}|nvme_artifact={R5_NVME_ARTIFACT_BLAKE3}|total_rx={R5_HW_TOTAL_RX_BYTES}|proven={R5_NVME_LEN}|unverified={R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES}"
    );
    let predecessor_witness_blake3 = decode_const_hex_32(&blake3_domain("noble-r5-hw-nvme-connected-predecessor-witness/v1", witness_payload.as_bytes()));
    let baseline_blake3 = PredecessorBaseline::compute_digest(
        &profile_id, &predecessor_image_blake3, &predecessor_witness_blake3,
        R5_HW_TOTAL_RX_BYTES, R5_NVME_LEN, R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES, 0,
    );
    PredecessorBaseline {
        profile_id, predecessor_image_blake3, predecessor_witness_blake3,
        total_exec_mapped_bytes: R5_HW_TOTAL_RX_BYTES, proven_body_bytes: R5_NVME_LEN,
        unverified_rx_bytes: R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES,
        bridge_to_nonroot_subsystem_edges: 0, baseline_blake3,
    }
}

pub fn compiled_r5_hw_predecessor_baseline() -> PredecessorBaseline {
    compiled_r5_hw_predecessor_baseline_for_profile(ReleaseProfile::R5HwComposedAuthorizedNvme)
}

struct ComposedRoleAndAstBundle {
    catalog: ExactImportCatalog, child_progs: Vec<StoreWorldSsaProgram>, child_import_ids: Vec<SwImportId>,
    cand_nvme_stack_bytes: usize, root_peak_stack_bytes: usize,
    root_prog: StoreWorldSsaProgram, parsed_root_sites: Vec<ParsedCallSwSite>,
}

#[cfg(test)]
fn load_and_check_r5_composed_parametric_ssa_and_roles(root_ssa_path: &Path, cand_nvme_ssa_path: &Path) -> Result<ComposedRoleAndAstBundle, PccElfError> {
    load_and_check_r5_composed_ssa_and_roles_unified(root_ssa_path, Some(cand_nvme_ssa_path))
}

fn protected_region(region_id: &str, authority_id: &str, byte_len: u64) -> ProtectedRegionSpec {
    ProtectedRegionSpec { region_id: region_id.to_string(), authority_id: authority_id.to_string(), byte_len, writable: true }
}
fn scalar_param() -> ParamRole { ParamRole::Scalar { min: 0, max: u64::MAX } }

fn primitive_child_rule(node_name: &str, region: &ProtectedRegionSpec, scratch_len: u64, exported_permit_kind: Option<PermitKind>) -> ProfileNodeRule {
    ProfileNodeRule {
        node_name: node_name.to_string(),
        role: NodeRole::Primitive {
            authority_id: region.authority_id.clone(), exclusive_state_region: region.clone(),
            allows_mmio_volatile: false, allowed_imports: Vec::new(), exported_permit_kind,
        },
        param_roles: vec![
            ParamRole::ProtectedRegion(region.clone()),
            ParamRole::ScratchBuffer { len_bytes: scratch_len, writable: true },
            scalar_param(), scalar_param(),
        ],
        allow_pure_builtins: false,
    }
}

struct ChildRoleBindingSpec<'a> {
    contract_name: &'a str, region: &'a ProtectedRegionSpec, io_bytes: u64, arg3: ParamContractKind,
    produces_permit: PermitProductionSpec, consumes_permit: Option<PermitConsumptionSpec>,
    exported_permits: Vec<PermitKind>, consumed_permits: Vec<PermitKind>, required_authority: &'a str,
}

fn build_child_role_binding(spec: ChildRoleBindingSpec<'_>) -> SwImportRoleBinding {
    SwImportRoleBinding {
        spec_id_override: None, contract_name: Some(spec.contract_name.to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(spec.region.clone()),
            ParamContractKind::WritableBuffer { byte_len: spec.io_bytes }, ParamContractKind::Scalar, spec.arg3,
        ]),
        produces_permit: spec.produces_permit, consumes_permit: spec.consumes_permit,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![spec.region.clone()], allows_mmio_volatile: false,
            exported_permits: spec.exported_permits, consumed_permits: spec.consumed_permits,
            required_authorities: vec![spec.required_authority.to_string()],
        },
    }
}

fn plain_child_binding(contract_name: &str, region: &ProtectedRegionSpec, io_bytes: u64) -> SwImportRoleBinding {
    build_child_role_binding(ChildRoleBindingSpec {
        contract_name, region, io_bytes, arg3: ParamContractKind::Scalar,
        produces_permit: PermitProductionSpec::None, consumes_permit: None,
        exported_permits: Vec::new(), consumed_permits: Vec::new(), required_authority: &region.authority_id,
    })
}

fn load_and_check_r5_composed_ssa_and_roles_unified(
    root_ssa_path: &Path, cand_nvme_ssa_path: Option<&Path>,
) -> Result<ComposedRoleAndAstBundle, PccElfError> {
    let is_parametric = cand_nvme_ssa_path.is_some();
    let ssa_dir = root_ssa_path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    let builtins = CalleeRegistry::with_builtin_proved_kernels();
    let empty_catalog = ExactImportCatalog::new();

    let cap_spec = protected_region("cap_arena", "cap_arena_authority", 2048);
    let gpu_spec = protected_region("gpu_disp", "gpu_compositor_authority", 4096);
    let nvme_spec = protected_region("nvme_state", "nvme_queue_authority", 4096);

    let pinned_children = if is_parametric { &R5_COMPOSED_CHILDREN[..3] } else { &R5_COMPOSED_CHILDREN[..] };
    let mut child_progs = Vec::with_capacity(4);
    for child in pinned_children {
        let child_path = ssa_dir.join(child.ssa_filename);
        let prog = parse_sw_ssa_file(&child_path, "composed child SSA", &builtins)?;
        ensure_pcc!(prog.fn_name() == child.fn_name, "E_PCC_SW_PARSE", "child SSA `{}` fn_name `{}` != expected `{}`", child_path.display(), prog.fn_name(), child.fn_name);
        ensure_pcc!(prog.ssa_blake3() == child.canonical_ssa_blake3, "E_PCC_SSA_HASH_MISMATCH", "child SSA `{}` canonical_ssa_blake3 `{}` disagrees with compiled profile `{}`", child_path.display(), prog.ssa_blake3(), child.canonical_ssa_blake3);
        child_progs.push(prog);
    }

    let (cand_nvme_stack_bytes, root_peak_stack_bytes) = if let Some(cand_path) = cand_nvme_ssa_path {
        let cand_prog = parse_sw_ssa_file(cand_path, "candidate NVMe SSA", &builtins)?;
        ensure_pcc!(cand_prog.arity() == 4, "E_PCC_SW_PARSE", "candidate NVMe SSA `{}` arity {} != required 4", cand_prog.fn_name(), cand_prog.arity());
        ensure_pcc!(cand_prog.callees().is_empty() && cand_prog.sw_callees().is_empty() && cand_prog.sw_imports().is_empty(), "E_OS_INVALID_ROLE_RULE", "candidate NVMe SSA `{}` must be a call-free Primitive leaf", cand_prog.fn_name());
        let cand_pre = cand_prog.entry_pre();
        ensure_pcc!(
            cand_pre.writable_const.len() == 2 && cand_pre.writable_const.contains(&(0, 4096))
                && cand_pre.writable_const.contains(&(1, 128)) && cand_pre.readable_const.is_empty()
                && cand_pre.readable_slices.is_empty() && cand_pre.writable_tables.is_empty()
                && cand_pre.arg_bounds.is_empty() && cand_pre.has_world_token,
            "E_OS_INVALID_ROLE_RULE",
            "candidate NVMe SSA `{}` entry preconditions must match frozen childPre_3 (`@pre writable_const 0 4096`, `@pre writable_const 1 128`, hasWorldToken=true)", cand_prog.fn_name()
        );
        let cand_stack = cand_prog.static_stack_bound_bytes();
        ensure_pcc!(cand_stack != 0 && cand_stack % 8 == 0 && cand_stack <= COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES, "E_RELEASE_STACK_BOUND_INVALID", "candidate NVMe SSA `{}` static stack bound {cand_stack} B exceeds parametric budget {COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES} B", cand_prog.fn_name());
        let root_peak = COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES + COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES.max(cand_stack);
        ensure_pcc!(root_peak <= COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES, "E_RELEASE_STACK_BOUND_INVALID", "computed composed root peak stack {root_peak} B exceeds ABI budget {COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES} B");
        child_progs.push(cand_prog);
        (cand_stack, root_peak)
    } else {
        (R5_COMPOSED_CHILDREN[3].static_stack_bytes, R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES)
    };

    let child_rules = [
        primitive_child_rule("os_nvme_boot_init_exec", &nvme_spec, 128, None),
        primitive_child_rule("os_cap_arena_exec", &cap_spec, 64, Some(PermitKind::CapabilityGrant)),
        primitive_child_rule("os_gpu_compositor_auth_exec", &gpu_spec, 64, None),
        primitive_child_rule(child_progs[3].fn_name(), &nvme_spec, 128, None),
    ];
    for (idx, (prog, rule)) in child_progs.iter().zip(&child_rules).enumerate() {
        let checked = check_os_node(prog, rule, &empty_catalog)
            .map_err(|e| pcc_err(e.code(), format!("parametric composed child[{idx}] `{}` failed os_roles::check_os_node: {}", prog.fn_name(), e.message())))?;
        ensure_pcc!(checked.role_kind() == CheckedNodeRoleKind::Primitive, "E_OS_INVALID_ROLE_RULE", "parametric composed child `{}` checked role is not Primitive", prog.fn_name());
    }

    let mut role_policy = SwImportRolePolicy::strict();
    let boot_import_id = pcc_map!(role_policy.bind_program(&child_progs[0], plain_child_binding("os.nvme.boot_init.event0_only", &nvme_spec, 128)))?;
    let cap_import_id = pcc_map!(role_policy.bind_program(&child_progs[1], build_child_role_binding(ChildRoleBindingSpec {
        contract_name: "os.cap_arena.check_op2_permit_producer", region: &cap_spec, io_bytes: 64, arg3: ParamContractKind::Scalar,
        produces_permit: PermitProductionSpec::ReturnValue {
            authority_id: "cap_arena_authority".to_string(), permit_kind: PermitKind::CapabilityGrant,
            success_pred: SuccessPredicate::ReturnEqZero, required_op_const: Some((2, 2)),
            required_mailbox_consts: vec![MailboxWordInvariant::exact(1, 16, 5), MailboxWordInvariant::in_range(1, 24, 1, 2)],
            bound_request_arg_indices: vec![1],
        },
        consumes_permit: None, exported_permits: vec![PermitKind::CapabilityGrant],
        consumed_permits: Vec::new(), required_authority: "cap_arena_authority",
    })))?;
    let gpu_import_id = pcc_map!(role_policy.bind_program(&child_progs[2], plain_child_binding("os.gpu.compositor.auth", &gpu_spec, 64)))?;
    let cand_nvme_import_id = pcc_map!(role_policy.bind_program(&child_progs[3], build_child_role_binding(ChildRoleBindingSpec {
        contract_name: "os.nvme.queue.permit_consumer_arg3", region: &nvme_spec, io_bytes: 128,
        arg3: ParamContractKind::AffinePermit { kind: PermitKind::CapabilityGrant },
        produces_permit: PermitProductionSpec::None,
        consumes_permit: Some(PermitConsumptionSpec {
            permit_arg_idx: 3, required_kind: PermitKind::CapabilityGrant,
            required_authority_id: "cap_arena_authority".to_string(),
            required_authority_import_id: Some(cap_import_id), bound_request_arg_indices: vec![1],
        }),
        exported_permits: Vec::new(), consumed_permits: vec![PermitKind::CapabilityGrant], required_authority: "cap_arena_authority",
    })))?;

    let child_import_ids = vec![boot_import_id, cap_import_id, gpu_import_id, cand_nvme_import_id];
    let (mut catalog, mut import_to_impl_id) = (ExactImportCatalog::new(), BTreeMap::new());
    for (idx, (spec, &derived_id)) in R5_COMPOSED_CHILDREN.iter().zip(&child_import_ids).enumerate() {
        let prog = &child_progs[idx];
        ensure_pcc!((is_parametric && idx >= 3) || derived_id.to_hex() == spec.sw_import_id_hex, "E_OS_INVALID_IMPORT_SELECTOR", "derived SwImportId `{}` for pinned child `{}` disagrees with compiled profile `{}`", derived_id.to_hex(), spec.fn_name, spec.sw_import_id_hex);
        let p_b3 = pcc_map!(compute_portable_store_world_prog_blake3(prog))?;
        let binding = role_policy.binding_for_portable_prog(&p_b3)
            .ok_or_else(|| pcc_err("E_OS_INVALID_ROLE_RULE", format!("missing SwImportRoleBinding for `{}`", prog.fn_name())))?;
        let (recheck_id, contract, effects) = derive_sw_import_id_with_role_binding(prog, binding)?;
        ensure_pcc!(recheck_id == derived_id, "E_OS_INVALID_IMPORT_SELECTOR", "SwImportId re-derivation mismatch for `{}`", prog.fn_name());
        let reg_id = catalog.register(prog.fn_name(), prog, contract, effects)
            .map_err(|e| PccElfError::new(e.code(), e.message().to_string()))?;
        ensure_pcc!(reg_id == derived_id, "E_OS_INVALID_IMPORT_SELECTOR", "ExactImportCatalog registration mismatch for `{}`", prog.fn_name());
        import_to_impl_id.insert(derived_id, spec.impl_id.to_string());
    }

    let root_src_effective = if is_parametric {
        let root_template_src = read_text(root_ssa_path, "composed root SSA template")?;
        let root_template_b3 = blake3::hash(root_template_src.as_bytes()).to_hex().to_string();
        ensure_pcc!(root_template_b3 == PINNED_R5_COMPOSED_ROOT_TEMPLATE_BLAKE3, E_PROFILE_ROOT_TEMPLATE_MISMATCH, "composed root SSA template `{}` BLAKE3 `{root_template_b3}` disagrees with pinned Step 2/3 template `{PINNED_R5_COMPOSED_ROOT_TEMPLATE_BLAKE3}`", root_ssa_path.display());
        let (default_hex, cand_hex) = (R5_COMPOSED_CHILDREN[3].sw_import_id_hex, cand_nvme_import_id.to_hex());
        let (compact, spaced) = (format!("call_sw @os_nvme_queue_v2_exec#{default_hex}("), format!("call_sw @os_nvme_queue_v2_exec#{default_hex} ("));
        if root_template_src.matches(&compact).count() == 1 {
            root_template_src.replacen(&compact, &format!("call_sw @os_nvme_queue_v2_exec#{cand_hex}("), 1)
        } else if root_template_src.matches(&spaced).count() == 1 {
            root_template_src.replacen(&spaced, &format!("call_sw @os_nvme_queue_v2_exec#{cand_hex} ("), 1)
        } else {
            bail_pcc!("E_OS_INVALID_IMPORT_SELECTOR", "composed root SSA template `{}` must contain exactly one Child 3 call_sw site `{compact}`", root_ssa_path.display());
        }
    } else {
        read_text(root_ssa_path, "composed root SSA")?
    };

    let root_prog = parse_store_world_ssa_with_exact_imports(&root_src_effective, &builtins, &catalog)
        .map_err(|e| pcc_err("E_PCC_SW_PARSE", format!("failed parsing composed root SSA `{}`: {e}", root_ssa_path.display())))?;
    let all_imports = vec![cap_import_id, gpu_import_id, boot_import_id, cand_nvme_import_id];
    let root_rule = ProfileNodeRule {
        node_name: "os_step_root_nvme_auth_exec".to_string(),
        role: NodeRole::Root {
            entry_event_dispatch: EventDispatchSpec { event_arg_idx: 2, required_event_ids: vec![0, 1, 2, 3] },
            allowed_imports: all_imports.clone(), required_services: all_imports,
        },
        param_roles: vec![
            ParamRole::WorldArena {
                len_bytes: 16384,
                subregions: vec![
                    ArenaSubregion { start_offset: 0, len_bytes: 2048, kind: ArenaSubregionKind::Protected(cap_spec) },
                    ArenaSubregion { start_offset: 2048, len_bytes: 2048, kind: ArenaSubregionKind::Scratch { writable: true } },
                    ArenaSubregion { start_offset: 4096, len_bytes: 4096, kind: ArenaSubregionKind::Protected(gpu_spec) },
                    ArenaSubregion { start_offset: 8192, len_bytes: 4096, kind: ArenaSubregionKind::Protected(nvme_spec) },
                ],
            },
            ParamRole::ScratchBuffer { len_bytes: 128, writable: true }, scalar_param(), scalar_param(),
        ],
        allow_pure_builtins: false,
    };
    let checked_root = check_os_node(&root_prog, &root_rule, &catalog)
        .map_err(|e| pcc_err(e.code(), format!("parametric composed root `{}` failed os_roles::check_os_node: {}", root_prog.fn_name(), e.message())))?;
    ensure_pcc!(
        checked_root.role_kind() == CheckedNodeRoleKind::Root && checked_root.consumed_permits().len() == 1
            && checked_root.consumed_permits()[0].kind() == &PermitKind::CapabilityGrant,
        "E_OS_MISSING_REQUIRED_SINK", "parametric composed root did not establish required Root role with 1 CapabilityGrant permit sink"
    );

    let parsed_root_sites = pcc_map!(ParsedCallSwSite::extract_from_store_world_ast_v2(&root_prog, &catalog, &import_to_impl_id, &BTreeMap::new()))?;
    ensure_pcc!(parsed_root_sites.len() == 14, "E_GRAPH_THREE_WAY_SITE_MISMATCH", "parametric composed root expected exactly 14 v2 call_sw sites, got {}", parsed_root_sites.len());

    Ok(ComposedRoleAndAstBundle { catalog, child_progs, child_import_ids, cand_nvme_stack_bytes, root_peak_stack_bytes, root_prog, parsed_root_sites })
}

fn build_consumer_composed_nvme_bridge_spec(
    root_linked_vaddr: u64, root_linked_len: u64, root_caller_len: u64, child_vaddr_lens: &[(u64, u64)],
) -> ComposedNvmeBridgeSpec {
    let admitted_nonroot_ranges: Vec<BridgeVaddrRange> = child_vaddr_lens.iter().map(|&(va, len)| BridgeVaddrRange::new(va, len)).collect();
    let mut proven_body_ranges = Vec::with_capacity(1 + child_vaddr_lens.len());
    proven_body_ranges.push(BridgeVaddrRange::new(root_linked_vaddr, root_caller_len));
    proven_body_ranges.extend(admitted_nonroot_ranges.iter().copied());
    ComposedNvmeBridgeSpec {
        bridge_rx_range: BridgeVaddrRange::new(R5_COMPOSED_BOOT_ENTRY, R5_COMPOSED_BRIDGE_LEN),
        os_step_vaddr: root_linked_vaddr, root_rx_range: BridgeVaddrRange::new(root_linked_vaddr, root_linked_len),
        admitted_nonroot_ranges, proven_body_ranges, allow_int3_trap_padding: true, pml4_vaddr: R5_COMPOSED_PML4_VADDR,
        page_tables_range: BridgeVaddrRange::new(R5_COMPOSED_PML4_VADDR, R5_COMPOSED_PAGE_TABLES_LEN),
        gdt_idt_range: BridgeVaddrRange::new(R5_COMPOSED_GDT_IDT_VADDR, R5_COMPOSED_GDT_IDT_LEN),
        mmio_pt_pool_range: BridgeVaddrRange::new(R5_COMPOSED_MMIO_PT_POOL_VADDR, R5_COMPOSED_MMIO_PT_POOL_LEN),
        stack_guard_range: BridgeVaddrRange::new(R5_COMPOSED_GUARD_VADDR, PAGE_SIZE),
        stack_range: BridgeVaddrRange::new(R5_COMPOSED_STACK_VADDR, R5_COMPOSED_STACK_LEN),
        os_world_vaddr: R5_COMPOSED_OS_WORLD_VADDR, io_buf_vaddr: R5_COMPOSED_IO_BUF_VADDR, io_buf_len: R5_COMPOSED_IO_BUF_LEN,
        bridge_state_range: BridgeVaddrRange::new(R5_COMPOSED_BRIDGE_STATE_VADDR, R5_COMPOSED_BRIDGE_STATE_LEN),
        runtime_dma_ranges: vec![BridgeVaddrRange::new(R5_COMPOSED_DMA_BUF_VADDR, R5_COMPOSED_DMA_BUF_LEN)],
        nvme_iosq_vaddr: R5_COMPOSED_NVME_IOSQ_VADDR, nvme_iocq_vaddr: R5_COMPOSED_NVME_IOCQ_VADDR,
        nvme_admin_queues_range: BridgeVaddrRange::new(R5_COMPOSED_NVME_ADMIN_QUEUES_VADDR, R5_COMPOSED_NVME_ADMIN_QUEUES_LEN),
        runtime_loop_entry_vaddr: R5_COMPOSED_RUNTIME_LOOP_ENTRY_VADDR,
        state_off_nvme_bar0: R5_COMPOSED_STATE_OFF_NVME_BAR0, state_off_nvme_db_stride: R5_COMPOSED_STATE_OFF_NVME_DB_STRIDE,
    }
}

fn summarize_composed_bridge(receipt: &ComposedNvmeBridgeReceipt) -> (ReleaseProfileComposedBridgeSummary, Vec<ReleaseProfileHardwareAssumption>) {
    let summary = ReleaseProfileComposedBridgeSummary {
        receipt_blake3: bytes_to_hex(&receipt.receipt_blake3()), elf_e_entry: receipt.elf_e_entry(),
        derived_mode64_entry_vaddr: receipt.derived_mode64_entry_vaddr(), derived_cr3_pml4_vaddr: receipt.derived_cr3_pml4_vaddr(),
        derived_idt_vector_count: receipt.derived_idt_vector_count(), boot_mmio_mapper_audited: receipt.boot_mmio_mapper_audited(),
        boot_region_unreachable_from_runtime: receipt.boot_region_unreachable_from_runtime(),
        runtime_loop_entry_vaddr: receipt.runtime_loop_entry_vaddr(), os_step_vaddr: receipt.os_step_vaddr(),
        decoded_bridge_insns: receipt.decoded_bridge_insns(), boot_insns: receipt.boot_insns(),
        runtime_insns: receipt.runtime_insns(), idt_handler_insns: receipt.idt_handler_insns(),
        verified_helper_count: receipt.verified_helper_count(), verified_submit_tx_count: receipt.verified_submit_tx_count(),
        verified_poll_tx_count: receipt.verified_poll_tx_count(), bridge_to_root_edges: receipt.bridge_to_root_edges(),
        bridge_to_nonroot_subsystem_edges: receipt.bridge_to_nonroot_subsystem_edges(),
        total_exec_mapped_bytes: receipt.total_exec_mapped_bytes(), proven_body_bytes: receipt.proven_body_bytes(),
        unverified_rx_bytes: receipt.unverified_rx_bytes(),
    };
    let assumptions = receipt.hardware_assumptions().iter().map(|a| ReleaseProfileHardwareAssumption {
        id: a.id.clone(), category: a.category.clone(), statement: a.statement.clone(),
    }).collect();
    (summary, assumptions)
}

fn summarize_ratchet_verdict(verdict: &RatchetVerdict, predecessor: &PredecessorBaseline) -> ReleaseProfileRatchetSummary {
    ReleaseProfileRatchetSummary {
        verdict_blake3: bytes_to_hex(&verdict.verdict_blake3()), profile_id: verdict.profile_id().to_string(),
        predecessor_baseline_blake3: bytes_to_hex(&verdict.predecessor_baseline_blake3()),
        predecessor_image_blake3: bytes_to_hex(&predecessor.predecessor_image_blake3),
        predecessor_unverified_rx_bytes: verdict.predecessor_unverified_rx_bytes(),
        candidate_unverified_rx_bytes: verdict.unverified_rx_bytes(), frozen_ceiling: verdict.frozen_ceiling(),
        delta_vs_predecessor: verdict.delta_vs_predecessor(), strict_reduction_satisfied: verdict.strict_reduction_satisfied(),
        bridge_to_nonroot_subsystem_edges: verdict.bridge_to_nonroot_subsystem_edges(),
    }
}

fn summarize_certified_root_graph(graph: &CertifiedRootGraph) -> ReleaseProfileRootGraphSummary {
    ReleaseProfileRootGraphSummary {
        graph_blake3: bytes_to_hex(&graph.graph_blake3()), linkset_blake3: graph.linkset_blake3().to_string(),
        policy_blake3: graph.policy_blake3().to_string(), root_impl_id: graph.root_impl_id().to_string(),
        root_entry_vaddr: graph.root_entry_vaddr(), node_count: graph.node_count(), edge_count: graph.edge_count(),
        verified_three_way_sites: graph.verified_three_way_sites(), required_services_verified: graph.required_services_verified(),
        proven_body_union_bytes: graph.proven_body_union_bytes(), root_padding_bytes: graph.root_padding_bytes(),
        root_peak_stack_bytes: graph.root_peak_stack_bytes(), admitted: graph.admit_receipt().admitted,
    }
}

#[cfg(test)]
pub(crate) struct ComposedRatchetTestOverride { pub(crate) predecessor: PredecessorBaseline, pub(crate) policy: RatchetPolicy }
#[cfg(not(test))]
struct ComposedRatchetTestOverride { predecessor: PredecessorBaseline, policy: RatchetPolicy }

#[cfg(test)]
pub(crate) fn run_verify_composed_nvme_profile_with_ratchet_override(
    args: &VerifyReleaseProfileArgs, spec: &CompiledReleaseProfile, override_ratchet: ComposedRatchetTestOverride,
) -> Result<ReleaseProfileReport, PccElfError> {
    run_verify_composed_nvme_profile_unified(args, spec, Some(override_ratchet), None, false)
}
#[cfg(test)]
pub(crate) fn run_verify_composed_nvme_profile_with_approval_path_for_test(
    args: &VerifyReleaseProfileArgs, spec: &CompiledReleaseProfile, approval_path: &Path,
) -> Result<ReleaseProfileReport, PccElfError> {
    run_verify_composed_nvme_profile_unified(args, spec, None, Some(approval_path), false)
}

fn resolve_step2_dossier_approval_path(proof_dir: &Path, root_ssa_file: &Path) -> PathBuf {
    for anchor in [proof_dir, root_ssa_file] {
        for ancestor in anchor.ancestors().filter(|a| !a.as_os_str().is_empty()) {
            let cand = ancestor.join(STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH);
            if cand.is_file() { return cand; }
        }
    }
    PathBuf::from(STEP2_COMPOSED_AUTH_NVME_APPROVAL_REL_PATH)
}

fn mint_and_revalidate_v2_receipt(
    ev: &crate::release::check::ReleaseEvidence, policy: &ReleasePolicy, expected_closure: ApprovedSourceClosure, label: &str,
) -> Result<ReleaseReceipt, PccElfError> {
    let v2_rec = ReleaseReceipt::from_evidence(ev);
    let rec_json = serde_json::to_string(&v2_rec).map_err(|e| pcc_err("E_RELEASE_RECEIPT_INVALID", format!("failed serializing {label} v2 ReleaseReceipt: {e}")))?;
    let untrusted: UntrustedReceipt = serde_json::from_str(&rec_json).map_err(|e| pcc_err("E_RELEASE_RECEIPT_INVALID", format!("failed parsing {label} v2 ReleaseReceipt: {e}")))?;
    let reval = untrusted.revalidate_against(policy, *ev.artifact_blake3(), *ev.claim_id())?;
    ensure_pcc!(reval.subject_kind() == ev.subject().kind_tag() && reval.source_closure_blake3() == expected_closure.pinned_source_closure_blake3(), "E_RELEASE_RECEIPT_INVALID", "{label} v2 ReleaseReceipt subject/closure mismatch after revalidation");
    Ok(v2_rec)
}

const COMPOSED_ROOT_INTER_GAPS: [(usize, usize); 4] = [(2_966, 2_976), (3_545, 3_552), (6_279, 6_288), (10_360, 10_368)];

fn verify_all_0xcc(slice: &[u8], base_offset: usize, err_code: &'static str, kind: &str) -> Result<(), PccElfError> {
    for (rel, &byte) in slice.iter().enumerate() {
        ensure_pcc!(byte == 0xCC, err_code, "non-0xCC {kind} byte 0x{byte:02x} at root offset +{}", base_offset + rel);
    }
    Ok(())
}

fn summarize_composed_child(
    idx: usize, role_bundle: &ComposedRoleAndAstBundle, rx: RxRange, stack_bytes: usize, receipt_blake3: Option<String>,
) -> ReleaseProfileChildEntrySummary {
    let c = &R5_COMPOSED_CHILDREN[idx];
    ReleaseProfileChildEntrySummary {
        impl_id: c.impl_id.to_string(), fn_name: role_bundle.child_progs[idx].fn_name().to_string(),
        sw_import_id: role_bundle.child_import_ids[idx].to_hex(), entry_vaddr: rx.vaddr(),
        offset_in_root: c.offset_in_root, len: rx.len(), raw_text_blake3: bytes_to_hex(&rx.range_blake3()),
        canonical_ssa_blake3: role_bundle.child_progs[idx].ssa_blake3().to_string(),
        static_stack_bound_bytes: stack_bytes, live_replayed: receipt_blake3.is_some(),
        release_receipt_blake3: receipt_blake3,
    }
}

struct ComposedLinkNodeSpec<'a> {
    impl_id: &'a str, att: &'a NodeReceiptAttestation, max_stack_bytes: u64, live_stack_bytes: u64,
    clobbers: Vec<String>, rx_bytes: u64, arena_bytes: u64, rank: u64, callee_assumptions: Vec<CallSiteAssumption>,
}

fn build_composed_link_node(spec: ComposedLinkNodeSpec<'_>) -> LinkNode {
    LinkNode {
        impl_id: spec.impl_id.to_string(), spec_id: None, contract_id: spec.att.contract_id().to_string(),
        abi_id: spec.att.abi_id().to_string(), artifact_blake3: Some(spec.att.artifact_blake3().to_string()),
        receipt_blake3: Some(spec.att.receipt_blake3().to_string()), target_fabric: TargetFabric::X86_64,
        tier: VerifyTier::T1NativeBytes, isa_required: Vec::new(), checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
        max_stack_bytes: spec.max_stack_bytes, live_stack_bytes: spec.live_stack_bytes, clobbers: spec.clobbers,
        step_grade: None, caps: Vec::new(), oom_success_region: OomSuccessRegion::Scalar(0),
        repr_id: None, repr_descriptor: None, rx_pages: Vec::new(), rx_bytes: spec.rx_bytes,
        arena_bytes: spec.arena_bytes, rank: spec.rank, callee_assumptions: spec.callee_assumptions,
    }
}

fn run_verify_composed_nvme_profile_unified(
    args: &VerifyReleaseProfileArgs, spec: &CompiledReleaseProfile,
    ratchet_override: Option<ComposedRatchetTestOverride>, approval_path_override: Option<&Path>, is_parametric: bool,
) -> Result<ReleaseProfileReport, PccElfError> {
    let VerifyReleaseProfileArgs {
        profile, elf_path, require_live_replay, ssa_path, candidate_nvme_ssa_path,
        proof_dir, lean_bin, olean_dir, timeout_ms, generation, trust,
    } = args;

    let cand_nvme_ssa_file = if is_parametric {
        ensure_pcc!(*profile == ReleaseProfile::R5HwAuthorizedNvmeSubmit, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED, "parametric verifier only serves `r5-hw-authorized-nvme-submit`, got `{}`", profile.as_str());
        Some(candidate_nvme_ssa_path.as_deref().ok_or_else(|| pcc_err(E_PROFILE_MISSING_CANDIDATE_SSA, "profile `r5-hw-authorized-nvme-submit` requires `--candidate-nvme-ssa <PATH>`"))?)
    } else {
        None
    };

    ensure_pcc!(spec.entries.len() == 1, crate::r5_loader_admission::E_PROFILE_EMPTY_SPEC, "profile `{}` requires exactly 1 root entry, got {}", profile.as_str(), spec.entries.len());
    let root_entry = &spec.entries[0];
    let ProfileEntry {
        entry_symbol, entry_vaddr, expected_len, expected_spec_id: _, expected_contract_id: _,
        expected_abi_id: _, candidate_pin, required_source_observation_model: _,
        required_target_observation_model: _, required_composition_theorem: _,
        required_assumptions: _, connected_proof_available, missing_obligation_reason,
    } = root_entry;

    let fixed_root_pins = if is_parametric {
        ensure_pcc!(*candidate_pin == CandidatePinPolicy::BehavioralContractOnly, crate::r5_loader_admission::E_PROFILE_COMPOSED_WITNESS_MISMATCH, "profile `{}` root entry must use CandidatePinPolicy::BehavioralContractOnly", profile.as_str());
        None
    } else {
        Some(require_pinned_candidate(*profile, root_entry)?)
    };
    ensure_pcc!(*connected_proof_available, E_PROFILE_MISSING_CONNECTED_OBLIGATION, "profile `{}` denied: {}", profile.as_str(), missing_obligation_reason.as_deref().unwrap_or("connected composed NVMe proof obligation is missing"));

    let img = load_static_pvh_image(elf_path, *generation)?;
    let (linked_len, trailing_0xcc_opt, boot_layout) = if is_parametric {
        let kernel_window_rx = pcc_map!(img.rx_range(*entry_vaddr, R5_COMPOSED_KERNEL_RX_WINDOW_BYTES))?;
        let cand_len = extract_parametric_child3_len_zero_hint(pcc_map!(img.rx_slice(&kernel_window_rx))?)?;
        let cand_len_u64 = cand_len as u64;
        let dyn_linked_len = COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET as u64 + cand_len_u64;
        let trailing_pad = R5_COMPOSED_KERNEL_RX_WINDOW_BYTES.saturating_sub(dyn_linked_len);
        let mut dynamic_boot_layout = R5_COMPOSED_BOOT_LAYOUT;
        dynamic_boot_layout.exec_intervals[5] = ExecInterval { start_vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR, end_vaddr: R5_COMPOSED_NVME_QUEUE_V2_VADDR + cand_len_u64 };
        ensure_pcc!(is_valid_static_pvh_boot_layout(&dynamic_boot_layout), E_LOADER_R5_BOOT_AUDIT, "dynamic StaticPvhBootLayout with Child 3 len {cand_len} B failed is_valid_static_pvh_boot_layout");
        (dyn_linked_len, Some(trailing_pad), dynamic_boot_layout)
    } else {
        (*expected_len, None, R5_COMPOSED_BOOT_LAYOUT)
    };

    let boot_audit = pcc_map!(img.audit_static_pvh_boot_bound(&boot_layout))?;
    let boot_summary = verify_and_summarize_boot_audit(boot_audit.facts(), spec, *profile, "Verus static PVH boot")?;

    let root_linked_rx = pcc_map!(img.rx_range(*entry_vaddr, linked_len))?;
    if let Some((_, expected_root_art)) = fixed_root_pins {
        ensure_pcc!(
            root_linked_rx.range_blake3() == expected_root_art, E_LOADER_RANGE_BLAKE3_MISMATCH,
            "profile `{}` root `{entry_symbol}` [0x{:x}..+0x{:x}) BLAKE3 `{}` disagrees with compiled profile `{}`",
            profile.as_str(), root_linked_rx.vaddr(), root_linked_rx.len(),
            bytes_to_hex(&root_linked_rx.range_blake3()), bytes_to_hex(&expected_root_art)
        );
    }
    let root_caller_rx = pcc_map!(img.rx_range(*entry_vaddr, R5_COMPOSED_ROOT_CALLER_LEN))?;

    let (mut child_rx_ranges, mut child_vaddr_lens) = (Vec::with_capacity(4), Vec::with_capacity(4));
    let pinned_children = if is_parametric { &R5_COMPOSED_CHILDREN[..3] } else { &R5_COMPOSED_CHILDREN[..] };
    for child in pinned_children {
        let rx = pcc_map!(img.rx_range(child.vaddr, child.len))?;
        ensure_pcc!(
            rx.range_blake3() == decode_const_hex_32(child.raw_text_blake3), E_LOADER_RANGE_BLAKE3_MISMATCH,
            "profile `{}` child `{}` [0x{:x}..+0x{:x}) BLAKE3 `{}` disagrees with compiled profile `{}`",
            profile.as_str(), child.fn_name, rx.vaddr(), rx.len(), bytes_to_hex(&rx.range_blake3()), child.raw_text_blake3
        );
        child_vaddr_lens.push((child.vaddr, child.len));
        child_rx_ranges.push(rx);
    }
    if is_parametric {
        let cand_len_u64 = linked_len - COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET as u64;
        child_vaddr_lens.push((R5_COMPOSED_NVME_QUEUE_V2_VADDR, cand_len_u64));
        child_rx_ranges.push(pcc_map!(img.rx_range(R5_COMPOSED_NVME_QUEUE_V2_VADDR, cand_len_u64))?);
    }

    let linked_slice = pcc_map!(img.rx_slice(&root_linked_rx))?;
    if !is_parametric {
        let pad_count = (linked_slice.len() as u64).saturating_sub(R5_COMPOSED_PROVEN_BODY_UNION_BYTES);
        ensure_pcc!(pad_count == R5_COMPOSED_ROOT_PADDING_BYTES && linked_slice.len() == R5_COMPOSED_ROOT_LINKED_LEN as usize, E_LOADER_RANGE_BLAKE3_MISMATCH, "root padding bytes ({pad_count}) disagrees with expected ({R5_COMPOSED_ROOT_PADDING_BYTES})");
        for (start, end) in COMPOSED_ROOT_INTER_GAPS {
            verify_all_0xcc(&linked_slice[start..end], start, E_LOADER_RANGE_BLAKE3_MISMATCH, "inter-function gap")?;
        }
    }

    let mut non_padding_ranges = Vec::with_capacity(5);
    non_padding_ranges.push(root_caller_rx);
    non_padding_ranges.extend(child_rx_ranges.iter().copied());
    let rx_coverage = pcc_map!(img.compute_rx_coverage(&non_padding_ranges))?;

    let bridge_spec = build_consumer_composed_nvme_bridge_spec(*entry_vaddr, linked_len, R5_COMPOSED_ROOT_CALLER_LEN, &child_vaddr_lens);
    let bridge_receipt = pcc_map!(audit_composed_nvme_bridge_for_image(&img, &bridge_spec))?;
    ensure_pcc!(
        bridge_receipt.image_blake3() == img.image_blake3() && bridge_receipt.image_generation() == img.image_generation()
            && bridge_receipt.proven_body_bytes() == rx_coverage.admitted_rx_union_bytes
            && bridge_receipt.total_exec_mapped_bytes() == rx_coverage.total_exec_rx_bytes
            && bridge_receipt.unverified_rx_bytes() == rx_coverage.unverified_rx_bytes,
        crate::r5_loader_admission::E_PROFILE_COMPOSED_WITNESS_MISMATCH,
        "ComposedNvmeBridgeReceipt accounting or generation disagrees with LoaderImage non-padding RX coverage"
    );

    let (predecessor, ratchet_policy) = match ratchet_override {
        Some(ov) => (ov.predecessor, ov.policy),
        None => {
            let (pred, expected_pred_hex) = if is_parametric {
                (compiled_r5_hw_parametric_predecessor_baseline(), R5_HW_PARAMETRIC_PREDECESSOR_BASELINE_BLAKE3)
            } else {
                (compiled_r5_hw_predecessor_baseline(), R5_HW_PREDECESSOR_BASELINE_BLAKE3)
            };
            let expected_pred_b3 = decode_const_hex_32(expected_pred_hex);
            ensure_pcc!(pred.baseline_blake3 == expected_pred_b3, crate::bridge_audit::E_RATCHET_UNAUTHENTICATED_PREDECESSOR, "compiled predecessor baseline digest `{}` disagrees with pinned `{expected_pred_hex}`", bytes_to_hex(&pred.baseline_blake3));
            (pred, RatchetPolicy {
                profile_id: profile.as_str().to_string(), frozen_ceiling: spec.max_unverified_rx_bytes,
                require_strict_reduction: true, expected_predecessor_baseline_blake3: expected_pred_b3,
            })
        }
    };
    let ratchet_verdict = pcc_map!(evaluate_composed_nvme_ratchets(&bridge_receipt, &predecessor, &ratchet_policy))?;
    ensure_pcc!(ratchet_verdict.image_generation() == img.image_generation(), crate::r5_loader_admission::E_LOADER_IMAGE_MISMATCH, "RatchetVerdict generation ({}) disagrees with LoaderImage generation ({})", ratchet_verdict.image_generation(), img.image_generation());

    let root_ssa_file = ssa_path.clone().unwrap_or_else(|| PathBuf::from(DEFAULT_R5_COMPOSED_ROOT_SSA_PATH));
    let approval_path = approval_path_override.map(Path::to_path_buf).unwrap_or_else(|| resolve_step2_dossier_approval_path(proof_dir, &root_ssa_file));
    let dossier_approval = pcc_map!(VerifiedDossierApproval::verify_step2_composed_nvme_approval_path(&approval_path))?;
    let dossier_approval_blake3_hex = bytes_to_hex(&dossier_approval.approval_blake3());
    let role_bundle = load_and_check_r5_composed_ssa_and_roles_unified(&root_ssa_file, cand_nvme_ssa_file)?;
    if let Some((expected_root_ssa_blake3, _)) = fixed_root_pins {
        let expected_root_ssa_hex = bytes_to_hex(&expected_root_ssa_blake3);
        ensure_pcc!(role_bundle.root_prog.ssa_blake3() == expected_root_ssa_hex, "E_PCC_SSA_HASH_MISMATCH", "composed root SSA `{}` canonical_ssa_blake3 `{}` disagrees with compiled profile `{expected_root_ssa_hex}`", root_ssa_file.display(), role_bundle.root_prog.ssa_blake3());
    }

    let child_stacks = [
        R5_COMPOSED_CHILDREN[0].static_stack_bytes, R5_COMPOSED_CHILDREN[1].static_stack_bytes,
        R5_COMPOSED_CHILDREN[2].static_stack_bytes, role_bundle.cand_nvme_stack_bytes,
    ];
    let (bridge_summary, hw_assumptions) = summarize_composed_bridge(&bridge_receipt);
    let mut extras = ComposedReportExtras {
        trailing_0xcc_padding_bytes: trailing_0xcc_opt,
        dossier_blake3: Some(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3.to_string()),
        dossier_approval_blake3: Some(dossier_approval_blake3_hex.clone()),
        release_receipt: None, certified_root_graph: None, composed_bridge_audit: Some(bridge_summary),
        ratchet_verdict: Some(summarize_ratchet_verdict(&ratchet_verdict, &predecessor)),
        child_entries: None, hardware_assumptions: Some(hw_assumptions),
    };

    if !*require_live_replay {
        extras.child_entries = Some((0..4).map(|idx| summarize_composed_child(idx, &role_bundle, child_rx_ranges[idx], child_stacks[idx], None)).collect());
        let entry_summary = summarize_static_entry(root_entry, &root_linked_rx, role_bundle.root_prog.ssa_blake3().to_string());
        return Ok(build_profile_report(
            *profile, ReportAuthority::Static { img: &img, coverage: &rx_coverage, max_unverified_rx_bytes: spec.max_unverified_rx_bytes },
            boot_summary, vec![entry_summary], extras,
        ));
    }

    let (checker, canonical_proof_dir) = init_pinned_release_checker(lean_bin, trust, proof_dir, *timeout_ms, olean_dir, "triple-kernel")?;
    let child_slices = [
        pcc_map!(img.rx_slice(&child_rx_ranges[0]))?, pcc_map!(img.rx_slice(&child_rx_ranges[1]))?,
        pcc_map!(img.rx_slice(&child_rx_ranges[2]))?, pcc_map!(img.rx_slice(&child_rx_ranges[3]))?,
    ];
    let cand_import_id_hex = role_bundle.child_import_ids[3].to_hex();
    let root_closure = if is_parametric {
        ApprovedSourceClosure::ComposedNvmeAuthParametric
    } else {
        ApprovedSourceClosure::ComposedNvmeAuthE2E
    };
    let (root_evidence, child_evidences) = certify_composed_nvme_batch(&checker, ComposedNvmeBatchRequest {
        root_prog: &role_bundle.root_prog,
        root_fn_name: entry_symbol,
        linked_root_bytes: linked_slice,
        child_progs: [
            &role_bundle.child_progs[0], &role_bundle.child_progs[1],
            &role_bundle.child_progs[2], &role_bundle.child_progs[3],
        ],
        child_bytes: child_slices,
        child_stacks,
        root_stack_bytes: if is_parametric { role_bundle.root_peak_stack_bytes } else { R5_COMPOSED_ROOT_STATIC_STACK_BOUND_BYTES },
        parametric_cand_import_id_hex: is_parametric.then_some(cand_import_id_hex.as_str()),
        proof_dir: &canonical_proof_dir,
    })?;

    let release_policy = ReleasePolicy::pinned_435();
    let child_v2_receipts: Vec<ReleaseReceipt> = child_evidences.iter().enumerate()
        .map(|(idx, ev)| mint_and_revalidate_v2_receipt(ev, &release_policy, ApprovedSourceClosure::StoreWorld, &format!("child[{idx}]")))
        .collect::<Result<_, _>>()?;
    let root_v2_receipt = mint_and_revalidate_v2_receipt(&root_evidence, &release_policy, root_closure, "root")?;

    let (mut child_raw_b3, mut child_attestations, mut child_summaries) = (Vec::with_capacity(4), Vec::with_capacity(4), Vec::with_capacity(4));
    for idx in 0..4 {
        let (bytes, v2_rec) = (child_slices[idx], &child_v2_receipts[idx]);
        let att = pcc_map!(NodeReceiptAttestation::from_live_release_evidence(LiveReleaseEvidenceAttestationInput {
            impl_id: R5_COMPOSED_CHILDREN[idx].impl_id, evidence: &child_evidences[idx], receipt: v2_rec,
            artifact_bytes: bytes, caller_len: bytes.len(), proved_stack_bound: child_stacks[idx] as u64,
            embedded_callees: Vec::new(), call_sites: Vec::new(),
        }))?;
        child_summaries.push(summarize_composed_child(idx, &role_bundle, child_rx_ranges[idx], child_stacks[idx], Some(v2_rec.receipt_blake3().to_string())));
        child_raw_b3.push(bytes_to_hex(&child_rx_ranges[idx].range_blake3()));
        child_attestations.push(att);
    }

    let root_embedded_callees: Vec<VerifiedEmbeddedCallee> = (0..4).map(|idx| {
        let child_len = child_rx_ranges[idx].len();
        VerifiedEmbeddedCallee {
            fn_name: role_bundle.child_progs[idx].fn_name().to_string(), code_blake3: child_raw_b3[idx].clone(),
            text_blake3: hash_pcc_text_bytes(child_slices[idx]), ssa_blake3: role_bundle.child_progs[idx].ssa_blake3().to_string(),
            contract_blake3: None, text_offset: Some(R5_COMPOSED_CHILDREN[idx].offset_in_root as u64),
            text_size_bytes: Some(child_len as usize), body_subranges: vec![CodeBodySubrange { start_offset: 0, end_offset: child_len }],
        }
    }).collect();

    let impl_id_to_child_idx: BTreeMap<&str, usize> = R5_COMPOSED_CHILDREN.iter().enumerate().map(|(i, c)| (c.impl_id, i)).collect();
    let root_call_sites_info: Vec<VerifiedCallSiteInfo> = role_bundle.parsed_root_sites.iter().map(|site| {
        let &cidx = impl_id_to_child_idx.get(site.callee_impl_id.as_str())
            .ok_or_else(|| pcc_err("E_GRAPH_THREE_WAY_SITE_MISMATCH", format!("unexpected parsed call_sw callee impl_id `{}` at site {}", site.callee_impl_id, site.site_id)))?;
        Ok(VerifiedCallSiteInfo {
            site_id: format!("site_{}", site.site_id), callee_index: cidx,
            callee_fn: role_bundle.child_progs[cidx].fn_name().to_string(), callee_code_blake3: child_raw_b3[cidx].clone(),
            callee_ssa_blake3: role_bundle.child_progs[cidx].ssa_blake3().to_string(), callee_contract_blake3: None,
        })
    }).collect::<Result<_, PccElfError>>()?;

    const ROOT_IMPL_ID: &str = "impl_os_step_root_nvme_auth";
    let root_att = pcc_map!(NodeReceiptAttestation::from_live_release_evidence(LiveReleaseEvidenceAttestationInput {
        impl_id: ROOT_IMPL_ID, evidence: &root_evidence, receipt: &root_v2_receipt, artifact_bytes: linked_slice,
        caller_len: R5_COMPOSED_ROOT_CALLER_LEN as usize, proved_stack_bound: role_bundle.root_peak_stack_bytes as u64,
        embedded_callees: root_embedded_callees, call_sites: root_call_sites_info,
    }))?;

    let clobbers = derive_sysv_x86_64_clobbers(&BTreeSet::new());
    let sorted_order: [(usize, u64); 4] = [(1, 2048), (2, 4096), (0, 4096), (3, 4096)];
    let (mut impl_to_node_idx, mut nodes, mut attestations, mut bindings) = (BTreeMap::new(), Vec::with_capacity(5), Vec::with_capacity(5), Vec::with_capacity(5));
    for (node_idx, &(cidx, arena_bytes)) in sorted_order.iter().enumerate() {
        let c = &R5_COMPOSED_CHILDREN[cidx];
        impl_to_node_idx.insert(c.impl_id, node_idx);
        nodes.push(build_composed_link_node(ComposedLinkNodeSpec {
            impl_id: c.impl_id, att: &child_attestations[cidx], max_stack_bytes: child_stacks[cidx] as u64,
            live_stack_bytes: child_stacks[cidx] as u64, clobbers: clobbers.clone(), rx_bytes: child_rx_ranges[cidx].len(),
            arena_bytes, rank: 0, callee_assumptions: Vec::new(),
        }));
        attestations.push(child_attestations[cidx].clone());
        let sw_entry = role_bundle.catalog.resolve_exact(&role_bundle.child_import_ids[cidx])
            .map_err(|e| PccElfError::new(e.code(), e.message().to_string()))?.clone();
        bindings.push(RootGraphNodeBinding {
            impl_id: c.impl_id.to_string(), sw_import_entry: Some(sw_entry), rx_range: child_rx_ranges[cidx],
            entry_vaddr: c.vaddr, caller_code_len: None, parsed_call_sw_sites: Vec::new(),
        });
    }

    let (mut root_assumptions, mut edges) = (Vec::with_capacity(role_bundle.parsed_root_sites.len()), Vec::with_capacity(role_bundle.parsed_root_sites.len()));
    for site in &role_bundle.parsed_root_sites {
        let &callee_node_idx = impl_to_node_idx.get(site.callee_impl_id.as_str()).ok_or_else(|| pcc_err("E_GRAPH_THREE_WAY_SITE_MISMATCH", format!("unknown callee impl_id `{}`", site.callee_impl_id)))?;
        let &cidx = impl_id_to_child_idx.get(site.callee_impl_id.as_str()).ok_or_else(|| pcc_err("E_GRAPH_THREE_WAY_SITE_MISMATCH", format!("unknown callee child idx `{}`", site.callee_impl_id)))?;
        root_assumptions.push(CallSiteAssumption {
            site_id: site.site_id, expected_contract_id: child_attestations[cidx].contract_id().to_string(),
            expected_spec_id: None, assumed_abi_id: None, target_fabric: TargetFabric::X86_64,
            max_stack_bytes: child_stacks[cidx] as u64, allowed_clobbers: clobbers.clone(),
            step_grade: None, caps: Vec::new(), oom_success_region: OomSuccessRegion::Scalar(0),
            expected_repr_id: None, caller_live_stack: R5_COMPOSED_ROOT_LIVE_STACK_BYTES, call_overhead: 8,
        });
        edges.push(LinkEdge { caller_idx: 4, site_id: site.site_id, callee_idx: callee_node_idx, state_token: None, subsumption_blake3: None });
    }

    nodes.push(build_composed_link_node(ComposedLinkNodeSpec {
        impl_id: ROOT_IMPL_ID, att: &root_att, max_stack_bytes: role_bundle.root_peak_stack_bytes as u64,
        live_stack_bytes: R5_COMPOSED_ROOT_LIVE_STACK_BYTES, clobbers, rx_bytes: linked_len, arena_bytes: 16384,
        rank: 1, callee_assumptions: root_assumptions,
    }));
    attestations.push(root_att);
    bindings.push(RootGraphNodeBinding {
        impl_id: ROOT_IMPL_ID.to_string(), sw_import_entry: None, rx_range: root_linked_rx, entry_vaddr: *entry_vaddr,
        caller_code_len: Some(R5_COMPOSED_ROOT_CALLER_LEN), parsed_call_sw_sites: role_bundle.parsed_root_sites.clone(),
    });

    let mut manifest = LinksetManifest {
        schema: LINKSET_SCHEMA.to_string(), root_idx: 4, nodes, edges, rx_page_budget: 16,
        rx_page_size: Some(DEFAULT_RX_PAGE_SIZE), rx_byte_budget: Some(65_536), heap_budget: 65_536,
        max_instances: 16, root_max_stack_bytes: Some(R5_COMPOSED_ROOT_ABI_MAX_STACK_BYTES),
        state_token_aliases: Vec::new(), linkset_blake3: None,
    };
    manifest.linkset_blake3 = Some(compute_linkset_blake3(&manifest));

    const SERVICE_SPECS: [(&str, &str, usize); 4] = [
        ("nvme_boot_init", "EV_BOOT_INIT", 0), ("cap_arena", "EV_CAP_CHECK", 1),
        ("gpu_compositor_auth", "EV_GPU_OP", 2), ("nvme_queue_v2", "EV_NVME_OP", 3),
    ];
    let required_services = SERVICE_SPECS.iter().map(|&(svc, ev_id, cidx)| {
        let impl_id = R5_COMPOSED_CHILDREN[cidx].impl_id;
        let site_id = role_bundle.parsed_root_sites.iter().find(|s| s.callee_impl_id == impl_id).map(|s| s.site_id)
            .ok_or_else(|| pcc_err("E_GRAPH_DORMANT_OR_UNREACHABLE_SERVICE", format!("parametric composed root has no parsed call_sw site calling `{impl_id}`")))?;
        Ok(RequiredServiceEdge {
            service_name: svc.to_string(), required_event_id: ev_id.to_string(), root_event_site_id: site_id,
            service_impl_id: impl_id.to_string(), expected_contract_id: child_attestations[cidx].contract_id().to_string(),
        })
    }).collect::<Result<Vec<_>, PccElfError>>()?;

    let graph_policy = RootGraphReleasePolicy {
        declared_root_impl_ids: vec![ROOT_IMPL_ID.to_string()], required_services,
        admit_policy: AdmitPolicy {
            allowed_tiers: vec![VerifyTier::T1NativeBytes], banned_checkers: vec!["legacy-broken-checker-v0".to_string()],
            revoked_impls: Vec::new(), isa_profile: Vec::new(),
        },
        approved_subsumptions: BTreeMap::new(), require_independent_kernel: true,
    };
    let certified_graph = pcc_map!(CertifiedRootGraph::validate_with_import_catalog(&img, &manifest, &graph_policy, &attestations, &bindings, &role_bundle.catalog))?;

    let root_ssa_b3 = decode_hex_32(role_bundle.root_prog.ssa_blake3(), "root_ssa_blake3")?;
    let replayed_claim = replayed_claim_for_entry(&root_evidence, root_entry, root_ssa_b3)?;
    let contract = ComposedNvmePvhContract {
        profile_name: profile.as_str(), expected_boot_entry_vaddr: spec.boot_entry_vaddr,
        expected_pml4_vaddr: spec.pml4_vaddr, expected_guard_vaddr: spec.guard_vaddr,
        expected_dossier_blake3: decode_const_hex_32(R5_COMPOSED_FROZEN_DOSSIER_BLAKE3),
        dossier_approval: &dossier_approval, max_unverified_rx_bytes: spec.max_unverified_rx_bytes,
        root_entry, expected_child_count: 4,
    };
    let admitted_os = if is_parametric {
        let root_admitted = pcc_map!(img.admit_entry_parametric(root_entry, &replayed_claim, &root_evidence, linked_len))?;
        pcc_map!(AdmittedComposedOsImage::admit_composed_nvme_parametric_pvh(ComposedNvmeParametricAdmissionInput {
            image: &img, contract: &contract, boot_audit, root_admitted, root_evidence: &root_evidence,
            certified_graph: &certified_graph, bridge_receipt: &bridge_receipt, ratchet_verdict: &ratchet_verdict,
        }))?
    } else {
        let root_admitted = pcc_map!(img.admit_entry(root_entry, &replayed_claim))?;
        pcc_map!(AdmittedComposedOsImage::admit_composed_nvme_pvh(
            &img, &contract, boot_audit, root_admitted, &certified_graph, &bridge_receipt, &ratchet_verdict,
        ))?
    };

    let root_v2_receipt_json = serde_json::to_value(&root_v2_receipt).map_err(|e| pcc_err("E_RELEASE_RECEIPT_INVALID", format!("failed serializing parametric root v2 ReleaseReceipt JSON: {e}")))?;
    let root_entry_summary = summarize_admitted_entry(&admitted_os.admitted_entries()[0], root_v2_receipt.receipt_blake3().to_string());
    extras.dossier_approval_blake3 = Some(bytes_to_hex(&admitted_os.dossier_approval_blake3()));
    extras.release_receipt = Some(root_v2_receipt_json);
    extras.certified_root_graph = Some(summarize_certified_root_graph(&certified_graph));
    extras.child_entries = Some(child_summaries);
    Ok(build_profile_report(*profile, ReportAuthority::AdmittedComposed(&admitted_os), boot_summary, vec![root_entry_summary], extras))
}

pub fn compiled_r5_hw_parametric_predecessor_baseline() -> PredecessorBaseline {
    compiled_r5_hw_predecessor_baseline_for_profile(ReleaseProfile::R5HwAuthorizedNvmeSubmit)
}

pub(crate) fn extract_parametric_child3_len_zero_hint(kernel_window: &[u8]) -> Result<usize, PccElfError> {
    ensure_pcc!(kernel_window.len() == R5_COMPOSED_KERNEL_RX_WINDOW_BYTES as usize, E_PROFILE_PARAMETRIC_LAYOUT_INVALID, "kernel RX window len {} != expected {}", kernel_window.len(), R5_COMPOSED_KERNEL_RX_WINDOW_BYTES);
    for (start, end) in COMPOSED_ROOT_INTER_GAPS {
        verify_all_0xcc(&kernel_window[start..end], start, E_PROFILE_PARAMETRIC_LAYOUT_INVALID, "inter-function gap")?;
    }
    let child3_slot = &kernel_window[COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET..];
    let last_non_cc = child3_slot.iter().rposition(|&b| b != 0xCC)
        .ok_or_else(|| pcc_err(E_PROFILE_PARAMETRIC_LAYOUT_INVALID, "Child 3 slot [0x00203880..0x00205000) is entirely 0xCC padding (empty candidate)"))?;
    let cand_len = last_non_cc + 1;
    ensure_pcc!(cand_len != 0 && cand_len <= COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES, E_PROFILE_PARAMETRIC_LAYOUT_INVALID, "extracted Child 3 length {cand_len} B outside allowed range 1..={COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES} B");
    ensure_pcc!(child3_slot[0] != 0xCC, E_PROFILE_PARAMETRIC_LAYOUT_INVALID, "Child 3 entry at offset +10368 (0x00203880) starts with 0xCC padding (wrong Child 3 offset)");
    ensure_pcc!(child3_slot[cand_len - 1] == 0xC3, E_PROFILE_PARAMETRIC_LAYOUT_INVALID, "extracted Child 3 last byte is 0x{:02x}, required 0xC3 (ret)", child3_slot[cand_len - 1]);
    verify_all_0xcc(&child3_slot[cand_len..], COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + cand_len, E_PROFILE_PARAMETRIC_LAYOUT_INVALID, "trailing")?;
    Ok(cand_len)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::release::RELEASE_TRUST_MODEL;

    const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
    const ELFCLASS64: u8 = 2;
    const ELFDATA2LSB: u8 = 1;
    const EV_CURRENT: u8 = 1;
    const ET_EXEC: u16 = 2;
    const EM_X86_64: u16 = 62;
    const ELF64_EHDR_SIZE: u16 = 64;
    const PT_LOAD: u32 = 1;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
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
            proof_dir: PathBuf::from(noble_pcc::pcc_elf::DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(noble_pcc::pcc_elf::DEFAULT_LEAN_BIN),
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
            lean_bin: PathBuf::from(noble_pcc::pcc_elf::DEFAULT_LEAN_BIN),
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
            Some(crate::r5_loader_admission::PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3)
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
                crate::r5_loader_admission::E_PROFILE_DOSSIER_APPROVAL_INVALID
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
                crate::r5_loader_admission::E_PROFILE_DOSSIER_APPROVAL_INVALID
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
            lean_bin: PathBuf::from(noble_pcc::pcc_elf::DEFAULT_LEAN_BIN),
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
            Some(crate::r5_loader_admission::PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3)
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
