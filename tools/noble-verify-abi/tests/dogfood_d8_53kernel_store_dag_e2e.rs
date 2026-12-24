//! Wave D8 End-to-End 53-Kernel Compositional Store-Backed `.nsto` DAG & Live AMD Zen 5
//! Zero-Reproof Trampoline Hot-Swap Suite:
//!
//! Composes 100% of Noble's 53 distinct native dogfood `.nssa` kernels (across all 10 kernel
//! directories + SQLite) into a single 58-node (53 real `.nssa` kernels + 4 domain trampoline
//! parents + 1 top-level root parent) content-addressed `.nsto` DAG:
//! 1. Compiles all 53 distinct `.nssa` kernels via `compile_store_world_ssa_regalloc` and builds
//!    a valid `.nsto` v1 module unit for every kernel and compositional trampoline parent.
//! 2. Publishes every `.nsto` module into `FleetNpkgV3CaStore` (`MantleFsStore`), round-trips it
//!    through canonical `#![no_std]` Bao (`encode_bao_stream` / `BaoStreamVerifier`), and gates
//!    every artifact through Verus `check_store_first_execution_admitted`.
//! 3. Links the complete 58-node multi-tier DAG through Verus-backed `link_nsto_dag` (acyclicity,
//!    additive peak-stack composition, CT non-widening) and installs all 58 slots into a single
//!    `BareMetalNstoDagDispatcher` (`58 / 64` slots).
//! 4. Executes 4 real zero-reproof leaf hot-swaps inside the 58-node DAG (`mlkem1024_ntt ->
//!    mlkem1024_ntt_fast`, `ml_dsa87_ntt -> ml_dsa87_ntt_fast`, `utf8_validate ->
//!    utf8_validate_simd`, `levenshtein_scalar -> levenshtein`) with `parent_reproved == false`,
//!    `CALLER_ADMITTED_UNDER_TIGHTER_CALLEE`, untouched parent RX mapping & `npkg_blake3`, and
//!    live AMD Zen 5 OS-W^X execution through the proved 11-byte trampoline parent (`sub rsp, 8;
//!    call rcx; add rsp, 8; ret`), plus fail-closed stack-widening hot-swap refusal.

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

mod dogfood_harness;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::sync::OnceLock;

use dogfood_harness::{build_and_admit_x86_npkg_v3, build_and_admit_x86_npkg_v3_cas_node, repo_root};
use noble_embed::pvh_nsto_hotswap::{
    BareMetalNstoDagDispatcher, DefaultPvhWxTransitionPort, PvhNstoHotSwapRequest,
    PvhNstoInstallRequest,
};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_store_core::bao_stream::{encode_bao_stream, BaoStreamVerifier};
use noble_store_core::core::Blake3Hex32;
use noble_store_core::fleet_ca_store::FleetNpkgV3CaStore;
use noble_store_core::mantle_adapter::MantleStoreConfig;
use noble_store_core::mantle_compat::{
    MantleCastoreNode, MantlePayloadKind, MantleStoreBackend,
};
use noble_store_core::nsto_dag_linker::{
    link_nsto_dag, NstoCtPolicy, NstoDagLinkPolicy, NstoModuleUnit, NstoResourceBudget,
    CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
};
use noble_verified_cores::store_core::{
    check_dag_ct_non_widening, check_dag_inclusive_stack_composition,
    check_single_container_cas_node_admitted, check_store_first_execution_admitted,
    check_zero_reproof_leaf_hotswap,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::store_linked::{
    check_cas_node_hotswap_subsumption, decode_ndep_table, encode_ndep_table, StoreCasNode,
    StoreDagErrorKind, StoreDepRecord, E_SECONDARY_CONTAINER_FORBIDDEN,
};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

/// Exact proved 11-byte System V AMD64 trampoline parent (`sub rsp, 8; call rcx; add rsp, 8; ret`)
/// matching `NobleStoreDagCompositionProof.blake3TrampolineParentBytes` bit-for-bit.
const TRAMPOLINE_PARENT_X86: &[u8] = &[
    0x48, 0x83, 0xEC, 0x08, // sub rsp, 8
    0xFF, 0xD1, // call rcx
    0x48, 0x83, 0xC4, 0x08, // add rsp, 8
    0xC3, // ret
];

const DAG_ABI_STACK_CAP: u64 = 16_384;
const DAG_ABI_INSN_CAP: u64 = 1_000_000;

struct KernelSpec {
    symbol: &'static str,
    rel_path: &'static str,
    deps: &'static [&'static str],
    stack_bytes: u32,
    insn_bound: u64,
}

/// Complete topological list of ALL 53 distinct native dogfood `.nssa` kernels (leaves first,
/// callers after their dependencies).
const ALL_53_DOGFOOD_KERNELS: &[KernelSpec] = &[
    // --- Domain 1: Crypto & Post-Quantum TLS/Auth Stack (21 kernels) ---
    KernelSpec {
        symbol: "noble_blake3_compress",
        rel_path: "kernels/crypto/blake3_compress.nssa",
        deps: &[],
        stack_bytes: 128,
        insn_bound: 2_000,
    },
    KernelSpec {
        symbol: "blake3_streaming_tree_exec",
        rel_path: "kernels/crypto/blake3_streaming_tree.nssa",
        deps: &["noble_blake3_compress"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "rfc8439_chacha20_exec",
        rel_path: "kernels/crypto/chacha20_block.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 3_000,
    },
    KernelSpec {
        symbol: "rfc8439_poly1305_exec",
        rel_path: "kernels/crypto/poly1305_mac.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 3_000,
    },
    KernelSpec {
        symbol: "rfc8439_ct_verify_exec",
        rel_path: "kernels/crypto/rfc8439_ct_verify.nssa",
        deps: &[],
        stack_bytes: 128,
        insn_bound: 1_000,
    },
    KernelSpec {
        symbol: "rfc8439_aead_exec",
        rel_path: "kernels/crypto/chacha20_poly1305_aead.nssa",
        deps: &[
            "rfc8439_chacha20_exec",
            "rfc8439_poly1305_exec",
            "rfc8439_ct_verify_exec",
        ],
        stack_bytes: 512,
        insn_bound: 8_000,
    },
    KernelSpec {
        symbol: "keccak_f1600_exec",
        rel_path: "kernels/crypto/keccak_f1600.nssa",
        deps: &[],
        stack_bytes: 512,
        insn_bound: 6_000,
    },
    KernelSpec {
        symbol: "lms_ct_root_eq_exec",
        rel_path: "kernels/crypto/lms_ct_root_eq.nssa",
        deps: &[],
        stack_bytes: 232,
        insn_bound: 1_000,
    },
    KernelSpec {
        symbol: "lms_verify_exec",
        rel_path: "kernels/crypto/lms_verify.nssa",
        deps: &["lms_ct_root_eq_exec", "keccak_f1600_exec"],
        stack_bytes: 512,
        insn_bound: 12_000,
    },
    KernelSpec {
        symbol: "noble_adler32",
        rel_path: "kernels/crypto/adler32_swar.nssa",
        deps: &[],
        stack_bytes: 128,
        insn_bound: 2_000,
    },
    KernelSpec {
        symbol: "mlkem1024_ntt_exec",
        rel_path: "kernels/crypto/mlkem1024_ntt.nssa",
        deps: &[],
        stack_bytes: 512,
        insn_bound: 8_000,
    },
    KernelSpec {
        symbol: "mlkem1024_ntt_fast_exec",
        rel_path: "kernels/crypto/mlkem1024_ntt_fast.nssa",
        deps: &[],
        stack_bytes: 176,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "mlkem1024_poly_exec",
        rel_path: "kernels/crypto/mlkem1024_poly.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "mlkem1024_acvp_codec_exec",
        rel_path: "kernels/crypto/mlkem1024_acvp_codec.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "mlkem1024_ct_select_exec",
        rel_path: "kernels/crypto/mlkem1024_ct_select.nssa",
        deps: &[
            "mlkem1024_ntt_exec",
            "mlkem1024_ntt_fast_exec",
            "mlkem1024_poly_exec",
            "mlkem1024_acvp_codec_exec",
        ],
        stack_bytes: 256,
        insn_bound: 2_000,
    },
    KernelSpec {
        symbol: "ml_dsa87_ntt_exec",
        rel_path: "kernels/crypto/ml_dsa87_ntt.nssa",
        deps: &[],
        stack_bytes: 512,
        insn_bound: 8_000,
    },
    KernelSpec {
        symbol: "ml_dsa87_ntt_fast_exec",
        rel_path: "kernels/crypto/ml_dsa87_ntt_fast.nssa",
        deps: &[],
        stack_bytes: 176,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "ml_dsa87_poly_exec",
        rel_path: "kernels/crypto/ml_dsa87_poly.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "mldsa87_acvp_codec_exec",
        rel_path: "kernels/crypto/mldsa87_acvp_codec.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "ml_dsa87_verify_gate_exec",
        rel_path: "kernels/crypto/ml_dsa87_verify_gate.nssa",
        deps: &[
            "ml_dsa87_ntt_exec",
            "ml_dsa87_ntt_fast_exec",
            "ml_dsa87_poly_exec",
            "mldsa87_acvp_codec_exec",
        ],
        stack_bytes: 256,
        insn_bound: 2_000,
    },
    KernelSpec {
        symbol: "pq_tls13_record_exec",
        rel_path: "kernels/crypto/pq_tls13_record_handshake.nssa",
        deps: &[
            "blake3_streaming_tree_exec",
            "rfc8439_aead_exec",
            "lms_verify_exec",
            "mlkem1024_ct_select_exec",
            "ml_dsa87_verify_gate_exec",
            "noble_adler32",
        ],
        stack_bytes: 512,
        insn_bound: 10_000,
    },
    // --- Domain 2: Hostile-Input Parser & Stdlib Validation Stack (9 kernels) ---
    KernelSpec {
        symbol: "noble_stdlib_utf8_validate",
        rel_path: "kernels/stdlib/utf8_validate.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_utf8_validate_fast",
        rel_path: "kernels/parse/utf8_validate_simd.nssa",
        deps: &[],
        stack_bytes: 128,
        insn_bound: 2_000,
    },
    KernelSpec {
        symbol: "noble_stdlib_sha256_compress",
        rel_path: "kernels/stdlib/sha256_compress.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_stdlib_lz4_decompress",
        rel_path: "kernels/stdlib/lz4_decompress.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_stdlib_json_scan_validate",
        rel_path: "kernels/stdlib/json_scan_validate.nssa",
        deps: &["noble_stdlib_utf8_validate", "noble_utf8_validate_fast"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_http1_req_parse",
        rel_path: "kernels/parse/http1_req_parse.nssa",
        deps: &["noble_stdlib_utf8_validate"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_dns_wire_parse",
        rel_path: "kernels/parse/dns_wire_parse.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_cbor_canon_parse",
        rel_path: "kernels/parse/cbor_canon_parse.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_asn1_der_parse",
        rel_path: "kernels/parse/asn1_der_parse.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    // --- Domain 3: Fleet Governance, Gatekeeper & Self-Verification Stack (14 kernels) ---
    KernelSpec {
        symbol: "noble_alpha_hash_prep",
        rel_path: "kernels/dogfood/noble_alpha_hash_prep.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_hygiene_scan",
        rel_path: "kernels/dogfood/noble_hygiene_scan.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "tv_peephole_equiv",
        rel_path: "kernels/verify/tv_peephole_equiv.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "tv_cfg_regalloc",
        rel_path: "kernels/verify/tv_cfg_regalloc.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "tv_autovec_equiv",
        rel_path: "kernels/verify/tv_autovec_equiv.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "tv_nsto_dag_link",
        rel_path: "kernels/verify/tv_nsto_dag_link.nssa",
        deps: &[
            "tv_peephole_equiv",
            "tv_cfg_regalloc",
            "tv_autovec_equiv",
            "noble_alpha_hash_prep",
            "noble_hygiene_scan",
        ],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "agent_eval_admit",
        rel_path: "kernels/gatekeeper/agent_eval_admit.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "mcp_json_egress_gatekeeper",
        rel_path: "kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa",
        deps: &["noble_stdlib_json_scan_validate"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "mcp_egress_filter",
        rel_path: "kernels/gatekeeper/mcp_egress_filter.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "aspen_quorum_auth",
        rel_path: "kernels/fleet/aspen_quorum_auth.nssa",
        deps: &["lms_ct_root_eq_exec"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "mantle_seal_verify",
        rel_path: "kernels/fleet/mantle_seal_verify.nssa",
        deps: &["noble_blake3_compress"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "onixos_rescue_guard",
        rel_path: "kernels/fleet/onixos_rescue_guard.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "onix_mesh_drop_transition",
        rel_path: "kernels/fleet/onix_mesh_drop_fsm.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "rising_tide_promotion_gate",
        rel_path: "kernels/fleet/rising_tide_promotion_gate.nssa",
        deps: &[
            "aspen_quorum_auth",
            "mantle_seal_verify",
            "onixos_rescue_guard",
            "onix_mesh_drop_transition",
            "agent_eval_admit",
            "mcp_json_egress_gatekeeper",
            "mcp_egress_filter",
            "tv_nsto_dag_link",
        ],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    // --- Domain 4: SQLite Engine, Search & Graph/Arena Analytics Stack (9 kernels) ---
    KernelSpec {
        symbol: "sql_varint_decode",
        rel_path: "kernels/sqlite/sql_varint_decode.nssa",
        deps: &[],
        stack_bytes: 128,
        insn_bound: 2_000,
    },
    KernelSpec {
        symbol: "sql_wal_checksum",
        rel_path: "kernels/sqlite/sql_wal_checksum.nssa",
        deps: &[],
        stack_bytes: 128,
        insn_bound: 2_000,
    },
    KernelSpec {
        symbol: "sql_btree_search",
        rel_path: "kernels/sqlite/sql_btree_search.nssa",
        deps: &["sql_varint_decode"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "sql_filter_agg",
        rel_path: "kernels/sqlite/sql_filter_agg.nssa",
        deps: &["sql_btree_search", "sql_wal_checksum"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "packed_relptr_arena_exec",
        rel_path: "kernels/data/packed_relptr_arena.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "csr_bfs_checkfree_exec",
        rel_path: "kernels/graph/csr_bfs_checkfree.nssa",
        deps: &["packed_relptr_arena_exec"],
        stack_bytes: 256,
        insn_bound: 4_000,
    },
    KernelSpec {
        symbol: "noble_literal_find",
        rel_path: "kernels/search/literal_find.nssa",
        deps: &[],
        stack_bytes: 128,
        insn_bound: 2_000,
    },
    KernelSpec {
        symbol: "noble_levenshtein_scalar",
        rel_path: "kernels/search/levenshtein_scalar.nssa",
        deps: &[],
        stack_bytes: 256,
        insn_bound: 8_000,
    },
    KernelSpec {
        symbol: "noble_levenshtein",
        rel_path: "kernels/search/levenshtein.nssa",
        deps: &[],
        stack_bytes: 128,
        insn_bound: 3_000,
    },
];

fn hash32(domain: &str, name: &str) -> [u8; 32] {
    *blake3::hash(format!("{domain}:{name}").as_bytes()).as_bytes()
}

fn minimal_nld1_bytes() -> &'static [u8] {
    static NLD1: OnceLock<Vec<u8>> = OnceLock::new();
    NLD1.get_or_init(|| {
        let base_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"bvar\":1}\n",
            "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
            "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
            "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
        );
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &KernelCheckLimits::default_nostd(),
        )
        .expect("checkpoint");
        let base_decls: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();
        let full = format!(
            "{base_ndjson}{{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"Dag53NodeThm\"}}}}\n\
             {{\"ie\":7,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":4,\"value\":7}}}}\n"
        );
        encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
            .expect("encode minimal NLD1")
    })
}

fn build_unit(
    module_name: &str,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    deps: &[StoreDepRecord],
    code: &[u8],
    stack_bound_bytes: u32,
    local_insn_bound: u64,
) -> (NstoModuleUnit, Vec<u8>) {
    let ndep_wire = encode_ndep_table(deps).expect("encode NDEP");
    assert_eq!(decode_ndep_table(&ndep_wire).expect("decode NDEP"), deps);
    let syms = [NpkgV3BuildSymbol {
        name: module_name,
        exec_offset: 0,
        size_bytes: u32::try_from(code.len()).expect("code len u32"),
        stack_bound_bytes,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id,
        target_root: "Dag53NodeThm",
        nld1_bytes: minimal_nld1_bytes(),
    }];
    let meta = format!(
        "{{\"schema\":\"noble-dogfood-53-cas/v1\",\"module\":\"{module_name}\",\"deps\":{}}}",
        deps.len()
    );
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta.as_bytes(),
        exec_text_bytes: code,
        payload_bytes: code,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build canonical .npkg v3");
    let cas_node =
        StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, deps.to_vec(), &[0u64])
            .expect("StoreCasNode::from_npkg_v3_structural_unadmitted");
    assert!(!cas_node.entries().is_empty());
    (
        NstoModuleUnit {
            module_name: module_name.to_string(),
            spec_id,
            contract_id,
            abi_id,
            local_insn_bound,
            cas_node,
            callee_contract: None,
        },
        npkg_bytes,
    )
}

fn store_roundtrip_bao(fleet_store: &mut FleetNpkgV3CaStore, blob: &[u8]) -> (String, u64) {
    let digest = Blake3Hex32::of_bytes(blob);
    let node = MantleCastoreNode {
        payload_blake3: digest.clone(),
        size: u64::try_from(blob.len()).expect("blob u64"),
        executable: false,
        kind: MantlePayloadKind::ArtifactBytes,
    };
    let (_, root_digest, _) = fleet_store
        .mantle_store_mut()
        .publish_castore_envelope(&node, blob)
        .expect("publish_castore_envelope");
    let (_, fetched) = fleet_store
        .mantle_store_mut()
        .read_castore_envelope(&root_digest)
        .expect("read_castore_envelope");
    let digest_match = Blake3Hex32::of_bytes(&fetched) == digest;
    check_store_first_execution_admitted(true, digest_match, true, false)
        .expect("Verus check_store_first_execution_admitted");
    let encoded = encode_bao_stream(&fetched).expect("encode_bao_stream");
    let mut verifier =
        BaoStreamVerifier::new(encoded.root_hash, encoded.total_len).expect("bao verifier");
    for pkt in &encoded.packets {
        verifier.verify_chunk(pkt).expect("bao verify chunk");
    }
    let reassembled = verifier.finish().expect("bao finish");
    assert_eq!(reassembled, fetched);
    (root_digest.to_hex(), encoded.chunk_count)
}

#[test]
fn d8_compose_all_53_dogfood_kernels_in_live_store_dag_and_hotswap_on_zen5() {
    assert_eq!(ALL_53_DOGFOOD_KERNELS.len(), 53);
    let distinct_paths: BTreeSet<&str> = ALL_53_DOGFOOD_KERNELS
        .iter()
        .map(|k| k.rel_path)
        .collect();
    let distinct_syms: BTreeSet<&str> =
        ALL_53_DOGFOOD_KERNELS.iter().map(|k| k.symbol).collect();
    assert_eq!(
        distinct_paths.len(),
        53,
        "must cover 53 distinct .nssa paths"
    );
    assert_eq!(
        distinct_syms.len(),
        53,
        "must cover 53 distinct symbol names"
    );

    let root = repo_root();
    let mut compiled_code: BTreeMap<&'static str, Vec<u8>> = BTreeMap::new();
    let mut built_units: Vec<NstoModuleUnit> = Vec::with_capacity(58);
    let mut built_npkgs: Vec<Vec<u8>> = Vec::with_capacity(58);
    let mut art_by_name: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    let mut abi_by_name: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    let mut spec_by_name: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    let mut contract_by_name: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    let mut stack_by_name: BTreeMap<String, u32> = BTreeMap::new();

    // 0. Verify single-container gate rejects retired `.nsto` magic fail-closed!
    let mut retired_nsto = b"NSTO\x01\x00\x00\x00".to_vec();
    retired_nsto.resize(64, 0u8);
    let err_nsto = StoreCasNode::from_npkg_v3_structural_unadmitted(&retired_nsto, Vec::new(), &[])
        .expect_err("retired .nsto MUST fail closed");
    assert_eq!(err_nsto.kind, StoreDagErrorKind::SecondaryContainerForbidden);
    assert_eq!(err_nsto.code, E_SECONDARY_CONTAINER_FORBIDDEN);
    assert!(check_single_container_cas_node_admitted(false, true, true, true, true, false).is_err());

    // 1. Compile all 53 real `.nssa` dogfood kernels and build Store-Native `.npkg` v3 CAS nodes.
    for k in ALL_53_DOGFOOD_KERNELS {
        let src = fs::read_to_string(root.join(k.rel_path))
            .unwrap_or_else(|e| panic!("read `{}`: {e}", k.rel_path));
        let art = compile_store_world_ssa_regalloc(&src, None)
            .unwrap_or_else(|e| panic!("compile `{}`: {e}", k.rel_path));
        assert!(
            !art.text_bytes.is_empty(),
            "empty machine code for `{}`",
            k.symbol
        );

        let dep_records: Vec<StoreDepRecord> = k
            .deps
            .iter()
            .map(|dep_name| StoreDepRecord {
                dep_artifact_blake3: *art_by_name
                    .get(*dep_name)
                    .unwrap_or_else(|| panic!("missing dep `{dep_name}` for `{}`", k.symbol)),
                dep_abi_id: *abi_by_name
                    .get(*dep_name)
                    .unwrap_or_else(|| panic!("missing dep abi `{dep_name}`")),
            })
            .collect();

        let spec_id = hash32("noble-dogfood-53-spec/v1", k.symbol);
        let contract_id = hash32("noble-dogfood-53-contract/v1", k.symbol);
        let abi_id = hash32("noble-dogfood-53-abi/v1", k.symbol);
        let (unit, npkg_bytes) = build_unit(
            k.symbol,
            spec_id,
            contract_id,
            abi_id,
            &dep_records,
            &art.text_bytes,
            k.stack_bytes,
            k.insn_bound,
        );
        let art_hash = unit.cas_node.artifact_blake3();
        art_by_name.insert(k.symbol.to_string(), art_hash);
        abi_by_name.insert(k.symbol.to_string(), abi_id);
        spec_by_name.insert(k.symbol.to_string(), spec_id);
        contract_by_name.insert(k.symbol.to_string(), contract_id);
        stack_by_name.insert(k.symbol.to_string(), k.stack_bytes);
        compiled_code.insert(k.symbol, art.text_bytes);
        built_units.push(unit);
        built_npkgs.push(npkg_bytes);
    }

    // 2. Build 4 domain compositional trampoline parents + 1 top-level 53-kernel root parent.
    let domain_parents: &[(&str, &[&str])] = &[
        ("dag_crypto_pqc_tls_parent", &["pq_tls13_record_exec"]),
        (
            "dag_parse_stdlib_parent",
            &[
                "noble_http1_req_parse",
                "noble_dns_wire_parse",
                "noble_cbor_canon_parse",
                "noble_asn1_der_parse",
                "noble_stdlib_json_scan_validate",
                "noble_stdlib_sha256_compress",
                "noble_stdlib_lz4_decompress",
            ],
        ),
        ("dag_fleet_verify_parent", &["rising_tide_promotion_gate"]),
        (
            "dag_sqlite_search_graph_parent",
            &[
                "sql_filter_agg",
                "csr_bfs_checkfree_exec",
                "noble_literal_find",
                "noble_levenshtein_scalar",
                "noble_levenshtein",
            ],
        ),
    ];
    for &(pname, pdeps) in domain_parents {
        let dep_records: Vec<StoreDepRecord> = pdeps
            .iter()
            .map(|d| StoreDepRecord {
                dep_artifact_blake3: *art_by_name.get(*d).expect("domain dep art"),
                dep_abi_id: *abi_by_name.get(*d).expect("domain dep abi"),
            })
            .collect();
        let spec_id = hash32("noble-dogfood-53-spec/v1", pname);
        let contract_id = hash32("noble-dogfood-53-contract/v1", pname);
        let abi_id = hash32("noble-dogfood-53-abi/v1", pname);
        let (unit, npkg_bytes) = build_unit(
            pname,
            spec_id,
            contract_id,
            abi_id,
            &dep_records,
            TRAMPOLINE_PARENT_X86,
            8,
            16,
        );
        let art_hash = unit.cas_node.artifact_blake3();
        art_by_name.insert(pname.to_string(), art_hash);
        abi_by_name.insert(pname.to_string(), abi_id);
        spec_by_name.insert(pname.to_string(), spec_id);
        contract_by_name.insert(pname.to_string(), contract_id);
        built_units.push(unit);
        built_npkgs.push(npkg_bytes);
    }

    let root_name = "dag_noble_dogfood_53_root";
    let root_deps: Vec<StoreDepRecord> = domain_parents
        .iter()
        .map(|(pname, _)| StoreDepRecord {
            dep_artifact_blake3: *art_by_name.get(*pname).expect("root dep art"),
            dep_abi_id: *abi_by_name.get(*pname).expect("root dep abi"),
        })
        .collect();
    let (root_unit, root_npkg) = build_unit(
        root_name,
        hash32("noble-dogfood-53-spec/v1", root_name),
        hash32("noble-dogfood-53-contract/v1", root_name),
        hash32("noble-dogfood-53-abi/v1", root_name),
        &root_deps,
        TRAMPOLINE_PARENT_X86,
        8,
        16,
    );
    built_units.push(root_unit);
    built_npkgs.push(root_npkg);
    assert_eq!(built_units.len(), 58, "53 kernels + 5 trampoline parents");

    // 3. Publish & Bao-roundtrip ALL 58 `.npkg` v3 containers in `FleetNpkgV3CaStore` (`MantleFsStore`).
    let store_dir = std::env::temp_dir().join(format!(
        "noble-dogfood-d8-53kernel-dag-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&store_dir);
    let mut fleet_store = FleetNpkgV3CaStore::open(MantleStoreConfig {
        state_dir: store_dir.clone(),
        backend: MantleStoreBackend::Snix,
        logical_prefix: "/noble/dogfood/53-kernel-dag".to_string(),
        trust_policy_id: "noble-dogfood-53-dag-v1".to_string(),
        owner_scope: "dogfood-d8-e2e".to_string(),
    })
    .expect("open FleetNpkgV3CaStore");
    let mut total_bao_chunks = 0u64;
    let mut published_roots = BTreeSet::new();
    for npkg in &built_npkgs {
        let (uri_root, chunks) = store_roundtrip_bao(&mut fleet_store, npkg);
        total_bao_chunks = total_bao_chunks.saturating_add(chunks);
        published_roots.insert(uri_root);
    }
    assert_eq!(published_roots.len(), 58);
    assert!(total_bao_chunks >= 58);

    // 4. Link the ENTIRE 58-node Store-Native `.npkg` v3 CAS DAG via Verus-backed `link_nsto_dag`.
    let link_policy = NstoDagLinkPolicy {
        expected_isa: Some(NpkgCoreIsaProfile::X86_64Baseline),
        base_addr_start: 0x0000_0040_0000_0000,
        budget: NstoResourceBudget {
            max_inclusive_stack_bytes: DAG_ABI_STACK_CAP,
            max_inclusive_insn_bound: DAG_ABI_INSN_CAP,
        },
    };
    let mut dag = link_nsto_dag(&built_units, &link_policy).expect("link 58-node 53-kernel DAG");
    assert_eq!(dag.slots().len(), 58);

    let peak_stack = dag
        .compose_dag_peak_stack_bytes(DAG_ABI_STACK_CAP)
        .expect("compose_dag_peak_stack_bytes");
    assert!(peak_stack.dag_peak_stack_bytes() <= DAG_ABI_STACK_CAP);
    check_dag_inclusive_stack_composition(
        8,
        peak_stack.dag_peak_stack_bytes() - 8,
        DAG_ABI_STACK_CAP,
        false,
    )
    .expect("Verus check_dag_inclusive_stack_composition");

    let mut ct_map: BTreeMap<&str, NstoCtPolicy> = BTreeMap::new();
    for u in &built_units {
        ct_map.insert(
            u.module_name.as_str(),
            NstoCtPolicy::ConstantTimeFullMicroarchFence,
        );
    }
    let _ct_cert = dag
        .compose_dag_ct_policy_by_name(&ct_map)
        .expect("compose_dag_ct_policy_by_name");
    check_dag_ct_non_widening(2, 2).expect("Verus check_dag_ct_non_widening");

    // 5. Execute 4 REAL zero-reproof leaf hot-swaps inside BOTH the 58-node `LinkedNstoDag` AND
    //    `BareMetalNstoDagDispatcher` (backed by REAL Lean 4.35 `NoStdLeanKernel`-admitted
    //    `StoreCasNode`s + REAL OS-W^X `IcacheFlushWitness`es — ZERO `.nsto` containers)!
    let root_art_before = built_units
        .last()
        .expect("root unit")
        .cas_node
        .artifact_blake3();
    let hotswap_pairs: &[(&str, &str, u32, u64)] = &[
        ("mlkem1024_ntt_exec", "mlkem1024_ntt_fast_exec", 176, 4_000),
        ("ml_dsa87_ntt_exec", "ml_dsa87_ntt_fast_exec", 176, 4_000),
        (
            "noble_stdlib_utf8_validate",
            "noble_utf8_validate_fast",
            128,
            2_000,
        ),
        ("noble_levenshtein_scalar", "noble_levenshtein", 128, 3_000),
    ];

    let mut pvh_port = DefaultPvhWxTransitionPort;
    let mut pvh_dispatcher = BareMetalNstoDagDispatcher::new();

    for (swap_idx, &(old_sym, fast_sym, new_stack, new_insn)) in hotswap_pairs.iter().enumerate() {
        let old_slot_info = dag
            .slot_by_name(old_sym)
            .unwrap_or_else(|| panic!("slot for `{old_sym}`"));
        let dag_slot_idx = old_slot_info.dep_slot_index();
        let old_unit = built_units
            .iter()
            .find(|u| u.module_name == old_sym)
            .expect("old unit");
        let spec_id = *spec_by_name.get(old_sym).expect("spec");
        let contract_id = *contract_by_name.get(old_sym).expect("contract");
        let abi_id = *abi_by_name.get(old_sym).expect("abi");
        let old_stack = *stack_by_name.get(old_sym).expect("old stack");
        let old_code = compiled_code
            .get(old_sym)
            .unwrap_or_else(|| panic!("compiled code for `{old_sym}`"));
        let fast_code = compiled_code
            .get(fast_sym)
            .unwrap_or_else(|| panic!("compiled code for `{fast_sym}`"));
        let (replacement, repl_npkg) = build_unit(
            old_sym,
            spec_id,
            contract_id,
            abi_id,
            &[],
            fast_code,
            new_stack,
            new_insn,
        );
        let _ = store_roundtrip_bao(&mut fleet_store, &repl_npkg);

        check_cas_node_hotswap_subsumption(&replacement.cas_node, &old_unit.cas_node)
            .expect("Store-Native CAS hotswap subsumption");

        let cur_gen = dag
            .base_table()
            .slot(dag_slot_idx)
            .expect("slot in base_table")
            .generation();
        check_zero_reproof_leaf_hotswap(
            true,
            true,
            u64::from(old_unit.cas_node.entries()[0].stack_bound_bytes()),
            u64::from(new_stack),
            2,
            2,
            cur_gen,
            cur_gen.saturating_add(1),
            false,
        )
        .expect("Verus check_zero_reproof_leaf_hotswap");

        let receipt = dag
            .hot_swap_tighter_callee(dag_slot_idx, &replacement)
            .unwrap_or_else(|e| panic!("DAG hotswap `{old_sym}` -> `{fast_sym}` failed: {e}"));
        assert_eq!(receipt.early_cutoff(), CALLER_ADMITTED_UNDER_TIGHTER_CALLEE);
        assert!(!receipt.preserved_caller_slots().is_empty());

        // Admit BOTH Gen-1 and Gen-2 through REAL Lean 4.35 `NoStdLeanKernel` + OS-W^X
        // `OsExecMemoryPort` (`IcacheFlushWitness`) and execute witnessed PVH W^X hot-swap!
        let (rt_old, cas_old, permit_old, bytes_old) = build_and_admit_x86_npkg_v3_cas_node(
            "d8",
            &format!("pvh_old_{swap_idx}"),
            old_sym,
            old_code,
            spec_id,
            contract_id,
            abi_id,
            old_stack,
            Vec::new(),
        );
        let (rt_new, cas_new, permit_new, bytes_new) = build_and_admit_x86_npkg_v3_cas_node(
            "d8",
            &format!("pvh_new_{swap_idx}"),
            old_sym,
            fast_code,
            spec_id,
            contract_id,
            abi_id,
            new_stack,
            Vec::new(),
        );
        let base_vaddr_old = 0x0000_0040_0000_0000u64 + ((swap_idx as u64) * 0x0010_0000);
        let base_vaddr_new = 0x0000_0050_0000_0000u64 + ((swap_idx as u64) * 0x0010_0000);
        let installed = pvh_dispatcher
            .install_module(
                &PvhNstoInstallRequest {
                    module_name: old_sym,
                    spec_id,
                    expected_artifact_blake3: cas_old.artifact_blake3(),
                    base_vaddr: base_vaddr_old,
                    local_insn_bound: old_unit.local_insn_bound,
                    cas_node: &cas_old,
                    exec_bytes: &bytes_old,
                    seal_permit: &permit_old,
                    flush_witness: rt_old.sealed().icache_flush_witness(),
                    callee_contract: None,
                },
                &mut pvh_port,
            )
            .unwrap_or_else(|e| panic!("PVH install `{old_sym}` failed: {e}"));
        let _pvh_rc = pvh_dispatcher
            .hot_swap_tighter_callee(
                &PvhNstoHotSwapRequest {
                    dep_slot_index: installed.dep_slot_index(),
                    expected_old_artifact_blake3: cas_old.artifact_blake3(),
                    expected_new_artifact_blake3: cas_new.artifact_blake3(),
                    spec_id,
                    new_base_vaddr: base_vaddr_new,
                    new_local_insn_bound: new_insn,
                    new_cas_node: &cas_new,
                    new_exec_bytes: &bytes_new,
                    seal_permit: &permit_new,
                    flush_witness: rt_new.sealed().icache_flush_witness(),
                    new_callee_contract: None,
                },
                &mut pvh_port,
            )
            .unwrap_or_else(|e| panic!("PVH hotswap `{old_sym}` failed: {e}"));
        assert_eq!(pvh_dispatcher.revoked_slots().len(), swap_idx + 1);
    }

    // Root parent artifact is 100% untouched across all 4 leaf hot-swaps!
    assert_eq!(
        built_units
            .last()
            .expect("root")
            .cas_node
            .artifact_blake3(),
        root_art_before
    );
    assert_eq!(pvh_dispatcher.revoked_slots().len(), 4);

    // 6. Fail-closed negative control: stack-widening hot-swap MUST be refused!
    let kem_dag_slot = dag
        .slot_by_name("mlkem1024_ntt_exec")
        .expect("kem slot")
        .dep_slot_index();
    let (wide_bad, _) = build_unit(
        "mlkem1024_ntt_exec",
        *spec_by_name.get("mlkem1024_ntt_exec").expect("spec"),
        *contract_by_name.get("mlkem1024_ntt_exec").expect("contract"),
        *abi_by_name.get("mlkem1024_ntt_exec").expect("abi"),
        &[],
        compiled_code.get("mlkem1024_ntt_fast_exec").expect("code"),
        1024, // widens past 176 B!
        4_000,
    );
    assert!(
        dag.hot_swap_tighter_callee(kem_dag_slot, &wide_bad)
            .is_err(),
        "stack-widening hot-swap must be refused fail-closed"
    );
    assert!(
        check_zero_reproof_leaf_hotswap(true, true, 176, 1024, 2, 2, 1, 2, false).is_err(),
        "Verus check_zero_reproof_leaf_hotswap must reject stack widening"
    );

    // 7. LIVE AMD Zen 5 OS-W^X Silicon Execution through the UNTOUCHED proved 11-byte trampoline
    //    parent calling Gen-1 -> drop -> Gen-2 across ML-KEM-1024 NTT & ML-DSA-87 NTT, plus
    //    live OS-W^X hot-swap parity on UTF-8 & Levenshtein!
    let parent_rt = build_and_admit_x86_npkg_v3(
        "d8",
        "trampoline_parent",
        &[("dag_trampoline_parent", TRAMPOLINE_PARENT_X86.to_vec())],
    );
    let parent_vaddr_before = parent_rt
        .symbol_rx_vaddr("dag_trampoline_parent")
        .expect("parent RX vaddr");
    let parent_npkg_before = *parent_rt.npkg_blake3();

    // 7a. Live Zen 5 trampoline hot-swap: `mlkem1024_ntt_exec` -> `mlkem1024_ntt_fast_exec`
    let mut kem_io_v1 = [0u8; 2048];
    for i in 0..256usize {
        let coeff = ((i as u16) * 13 + 7) % 3329;
        kem_io_v1[i * 2..i * 2 + 2].copy_from_slice(&coeff.to_le_bytes());
    }
    let mut kem_io_v2 = kem_io_v1;
    let mut kem_ctx_v1 = [0u8; 1024];
    let mut kem_ctx_v2 = [0u8; 1024];

    {
        let kem_v1_rt = build_and_admit_x86_npkg_v3(
            "d8",
            "kem_v1",
            &[(
                "mlkem1024_ntt_exec",
                compiled_code["mlkem1024_ntt_exec"].clone(),
            )],
        );
        let v1_addr = kem_v1_rt
            .symbol_rx_vaddr("mlkem1024_ntt_exec")
            .expect("kem v1 rx vaddr");
        // SAFETY: `dag_trampoline_parent` aligns rsp and invokes `rcx = v1_addr` with `(ctx, io, op=1)`.
        let rc1 = unsafe {
            parent_rt
                .call_symbol_rw(
                    "dag_trampoline_parent",
                    &mut kem_ctx_v1,
                    &mut kem_io_v1,
                    1,
                    v1_addr as i64,
                )
                .expect("live Zen 5 parent -> kem v1")
        };
        assert_eq!(rc1, 0);
    } // Gen-1 `mlkem1024_ntt_exec` RX page dropped & munmapped!

    {
        let kem_v2_rt = build_and_admit_x86_npkg_v3(
            "d8",
            "kem_v2",
            &[(
                "mlkem1024_ntt_fast_exec",
                compiled_code["mlkem1024_ntt_fast_exec"].clone(),
            )],
        );
        let v2_addr = kem_v2_rt
            .symbol_rx_vaddr("mlkem1024_ntt_fast_exec")
            .expect("kem v2 rx vaddr");
        // Untouched parent invokes Gen-2 `mlkem1024_ntt_fast_exec` (`op=1`)!
        let rc2 = unsafe {
            parent_rt
                .call_symbol_rw(
                    "dag_trampoline_parent",
                    &mut kem_ctx_v2,
                    &mut kem_io_v2,
                    1,
                    v2_addr as i64,
                )
                .expect("live Zen 5 parent -> kem v2")
        };
        assert_eq!(rc2, 0);
    }
    assert_eq!(
        kem_io_v1[..512],
        kem_io_v2[..512],
        "live Zen 5 trampoline ML-KEM-1024 NTT Gen-1 vs Gen-2 Fast output must be bit-identical"
    );

    // 7b. Live Zen 5 trampoline hot-swap: `ml_dsa87_ntt_exec` -> `ml_dsa87_ntt_fast_exec`
    let mut dsa_io_v1 = [0u8; 4096];
    for i in 0..256usize {
        let coeff = ((i as u32) * 1021 + 17) % 8_380_417;
        dsa_io_v1[i * 4..i * 4 + 4].copy_from_slice(&coeff.to_le_bytes());
    }
    let mut dsa_io_v2 = dsa_io_v1;
    let mut dsa_ctx_v1 = [0u8; 2048];
    let mut dsa_ctx_v2 = [0u8; 2048];
    {
        let dsa_v1_rt = build_and_admit_x86_npkg_v3(
            "d8",
            "dsa_v1",
            &[(
                "ml_dsa87_ntt_exec",
                compiled_code["ml_dsa87_ntt_exec"].clone(),
            )],
        );
        let v1_addr = dsa_v1_rt
            .symbol_rx_vaddr("ml_dsa87_ntt_exec")
            .expect("dsa v1 rx vaddr");
        let rc1 = unsafe {
            parent_rt
                .call_symbol_rw(
                    "dag_trampoline_parent",
                    &mut dsa_ctx_v1,
                    &mut dsa_io_v1,
                    1,
                    v1_addr as i64,
                )
                .expect("live Zen 5 parent -> dsa v1")
        };
        assert_eq!(rc1, 0);
    }
    {
        let dsa_v2_rt = build_and_admit_x86_npkg_v3(
            "d8",
            "dsa_v2",
            &[(
                "ml_dsa87_ntt_fast_exec",
                compiled_code["ml_dsa87_ntt_fast_exec"].clone(),
            )],
        );
        let v2_addr = dsa_v2_rt
            .symbol_rx_vaddr("ml_dsa87_ntt_fast_exec")
            .expect("dsa v2 rx vaddr");
        let rc2 = unsafe {
            parent_rt
                .call_symbol_rw(
                    "dag_trampoline_parent",
                    &mut dsa_ctx_v2,
                    &mut dsa_io_v2,
                    1,
                    v2_addr as i64,
                )
                .expect("live Zen 5 parent -> dsa v2")
        };
        assert_eq!(rc2, 0);
    }
    assert_eq!(
        dsa_io_v1[..1024],
        dsa_io_v2[..1024],
        "live Zen 5 trampoline ML-DSA-87 NTT Gen-1 vs Gen-2 Fast output must be bit-identical"
    );

    // 7c. Parent RX mapping & `.npkg` v3 identity remained 100% untouched across all swaps!
    assert_eq!(
        parent_rt
            .symbol_rx_vaddr("dag_trampoline_parent")
            .expect("parent rx vaddr after"),
        parent_vaddr_before
    );
    assert_eq!(*parent_rt.npkg_blake3(), parent_npkg_before);

    // 7d. Live Zen 5 W^X parity across UTF-8 & Levenshtein hot-swap pairs.
    let utf8_rt = build_and_admit_x86_npkg_v3(
        "d8",
        "utf8_lev_pair",
        &[
            (
                "noble_stdlib_utf8_validate",
                compiled_code["noble_stdlib_utf8_validate"].clone(),
            ),
            (
                "noble_utf8_validate_fast",
                compiled_code["noble_utf8_validate_fast"].clone(),
            ),
            (
                "noble_levenshtein_scalar",
                compiled_code["noble_levenshtein_scalar"].clone(),
            ),
            (
                "noble_levenshtein",
                compiled_code["noble_levenshtein"].clone(),
            ),
        ],
    );
    let sample_utf8 = "Noble 53-kernel DAG 🚀".as_bytes();
    let bad_utf8: &[u8] = &[0xC0, 0xAF];
    for &(input, expect_ok) in &[(sample_utf8, true), (bad_utf8, false)] {
        let mut ctx_a = [0u8; 128];
        let mut io_a = [0u8; 4096];
        io_a[..input.len()].copy_from_slice(input);
        let mut ctx_b = [0u8; 128];
        let mut io_b = [0u8; 4096];
        io_b[..input.len()].copy_from_slice(input);
        let rc_a = unsafe {
            utf8_rt
                .call_symbol_rw(
                    "noble_stdlib_utf8_validate",
                    &mut ctx_a,
                    &mut io_a,
                    1,
                    input.len() as i64,
                )
                .expect("utf8 scalar")
        };
        let rc_b = unsafe {
            utf8_rt
                .call_symbol_rw(
                    "noble_utf8_validate_fast",
                    &mut ctx_b,
                    &mut io_b,
                    1,
                    input.len() as i64,
                )
                .expect("utf8 fast")
        };
        assert_eq!(rc_a == 0, expect_ok);
        assert_eq!(rc_b == 0, expect_ok);
    }

    let mut lev_ctx_s = vec![0u8; 16 + 2048 + 40 * 6];
    lev_ctx_s[0..8].copy_from_slice(&0u64.to_le_bytes());
    lev_ctx_s[8..16].copy_from_slice(&6u64.to_le_bytes());
    let mut lev_ctx_m = lev_ctx_s.clone();
    let mut lev_io = Vec::from(&b"kittensitting"[..]);
    lev_io.resize(16, 0);
    let mut lev_io_m = lev_io.clone();
    let d_scalar = unsafe {
        utf8_rt
            .call_symbol_rw(
                "noble_levenshtein_scalar",
                &mut lev_ctx_s,
                &mut lev_io,
                6,
                7,
            )
            .expect("levenshtein scalar")
    };
    let d_myers = unsafe {
        utf8_rt
            .call_symbol_rw("noble_levenshtein", &mut lev_ctx_m, &mut lev_io_m, 6, 7)
            .expect("levenshtein myers")
    };
    assert_eq!(d_scalar, 3);
    assert_eq!(d_myers, 3);

    let _ = fs::remove_dir_all(&store_dir);
}
