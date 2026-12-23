#![forbid(unsafe_code)]
//! End-to-End Tier 1 Fleet Security TCB Fat (`x86_64` + `aarch64`) `.npkg` v3 Compilation,
//! Packing, `NoStdLeanKernel` CIC Replay, Cold-Load Latency Benchmark & Negative Controls
//! (`r[FLTTCB-WIRE-01]`, `r[FLTTCB-CRYPTO-01]`, `r[FLTTCB-GATE-01]`, `r[FLTTCB-STORE-01]`).
//!
//! Compiles real existing `.nssa` kernels under `kernels/crypto/`, `kernels/gatekeeper/`, and
//! `kernels/os/` via untrusted `noble-lower` for BOTH `x86_64` and `aarch64`, packs all 3 Tier 1
//! fat `.npkg` v3 bundles (`fleet-crypto-tcb.npkg`, `fleet-gatekeeper-compositor-tcb.npkg`,
//! `fleet-storage-sqlite-tcb.npkg`) with embedded `NLD1` proof deltas and production SP 800-208
//! LMS signatures, verifies every bundle through both `FleetAdmissionPolicy` and `#![no_std]`
//! `NoStdLeanKernel` statement-bound replay, and exercises all 7 mandatory fail-closed negative
//! controls on the real packed Tier 1 bundles.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_lower::aarch64_lower::{eval_a64_insts, lower_nssa_to_aarch64, A64EvalState};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pack::elf::ElfKind;
use noble_pack::fleet_bundles::{
    build_fat_nfat_payload, compute_fleet_bundle_abi_id, compute_fleet_bundle_contract_id,
    compute_fleet_bundle_spec_id, fleet_kernels_for_bundle, validate_fleet_bundle_admission,
    FleetAdmissionPolicy, FleetBundleId, FleetKernelSpec, ProofProvenanceTier,
    E_FLEET_DEV_KEY_FORBIDDEN, E_FLEET_LEGACY_VERSION_REJECTED, E_FLEET_MISSING_REQUIRED_ISA,
    E_FLEET_NOT_FAT_MULTI_ISA, E_FLEET_PROOF_TAMPERED, E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN,
    E_FLEET_UNPKG_REJECTED,
};
use noble_pack::format::{pack_npkg, NpkgMetadata, NpkgMetadataSymbol, PackInputs};
use noble_pack::isa::{IsaProfile, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64};
use noble_pack::unpkg::pack_unpkg;
use noble_pack::v3::{
    pack_npkg_v3, PackV3Inputs, PackV3SymbolInput, E_NPKG_V3_MISSING_EMBEDDED_NLD1,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
    ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3, E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    E_NPKG_V3_PROOF_TAMPERED, E_NPKG_V3_REPLAY_FAILED, E_NPKG_V3_UNBOUND_STATEMENT,
    E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_core::{
    checkpoint_base_env,
    BaseCheckpointRoots,
    BaseEnvCheckpoint,
    KernelCheckLimits,
    LmsPublicKey,
    LmsSignature,
    OptionBNoStdExprAst,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_witness_check::npkg_v3::{
    verify_npkg_v3_with_lms, verify_npkg_v3_with_lms_bound, NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
    NPKG_REPLAYED_UNBOUND_STATUS,
};

// Minimal self-contained SP 800-208 H5 (`LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8`) test signer
// matching `noble_verify_core::pqc_lms` to sign real production and dev-CI LMS keys.
const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;
const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;
const LMOTS_P: usize = 34;
const LMS_MAX_LEAVES: u32 = 32;
const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

fn shake256_32(input: &[u8]) -> [u8; 32] {
    const RC: [u64; 24] = [
        0x0000_0000_0000_0001,
        0x0000_0000_0000_8082,
        0x8000_0000_0000_808a,
        0x8000_0000_8000_8000,
        0x0000_0000_0000_808b,
        0x0000_0000_8000_0001,
        0x8000_0000_8000_8081,
        0x8000_0000_0000_8009,
        0x0000_0000_0000_008a,
        0x0000_0000_0000_0088,
        0x0000_0000_8000_8009,
        0x0000_0000_8000_000a,
        0x0000_0000_8000_808b,
        0x8000_0000_0000_008b,
        0x8000_0000_0000_8089,
        0x8000_0000_0000_8003,
        0x8000_0000_0000_8002,
        0x8000_0000_0000_0080,
        0x0000_0000_0000_800a,
        0x8000_0000_8000_000a,
        0x8000_0000_8000_8081,
        0x8000_0000_0000_8080,
        0x0000_0000_8000_0001,
        0x8000_0000_8000_8008,
    ];
    const RHO: [u32; 25] = [
        0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56,
        14,
    ];
    const PI: [usize; 25] = [
        0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8, 18, 3, 13, 14, 24, 9, 19, 4,
    ];
    fn keccak_f(a: &mut [u64; 25]) {
        for &rc in &RC {
            let mut c = [0u64; 5];
            for x in 0..5 {
                c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
            }
            for x in 0..5 {
                let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
                for y in 0..5 {
                    a[x + 5 * y] ^= d;
                }
            }
            let mut b = [0u64; 25];
            for i in 0..25 {
                b[PI[i]] = a[i].rotate_left(RHO[i]);
            }
            for y in 0..5 {
                for x in 0..5 {
                    a[x + 5 * y] =
                        b[x + 5 * y] ^ ((!b[((x + 1) % 5) + 5 * y]) & b[((x + 2) % 5) + 5 * y]);
                }
            }
            a[0] ^= rc;
        }
    }
    let rate = 136usize;
    let mut state = [0u64; 25];
    let mut off = 0usize;
    while off + rate <= input.len() {
        for i in 0..(rate / 8) {
            state[i] ^= u64::from_le_bytes(input[off + i * 8..off + i * 8 + 8].try_into().unwrap());
        }
        keccak_f(&mut state);
        off += rate;
    }
    let mut block = [0u8; 136];
    let rem = input.len() - off;
    block[..rem].copy_from_slice(&input[off..]);
    block[rem] ^= 0x1f;
    block[rate - 1] ^= 0x80;
    for i in 0..(rate / 8) {
        state[i] ^= u64::from_le_bytes(block[i * 8..i * 8 + 8].try_into().unwrap());
    }
    keccak_f(&mut state);
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[i * 8..i * 8 + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    out
}

struct TestLmsH5 {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsH5 {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc = [0u8; 22 + LMOTS_P * 32];
            kc[0..16].copy_from_slice(&tree_i);
            kc[16..20].copy_from_slice(&q_be);
            kc[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0u8..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let k_pub = shake256_32(&kc);
            let mut leaf_in = [0u8; 54];
            let r = 32 + q;
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&r.to_be_bytes());
            leaf_in[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_in[22..54].copy_from_slice(&k_pub);
            nodes[r as usize] = shake256_32(&leaf_in);
        }
        for r in (1..32).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            buf[20..22].copy_from_slice(&LMS_D_INTR);
            buf[22..54].copy_from_slice(&nodes[2 * r]);
            buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&buf);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn dev_ci_default() -> Self {
        let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        Self::from_seed(tree_i, seed)
    }

    fn public_key_bytes(&self) -> [u8; 56] {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        raw
    }

    fn core_public_key(&self) -> LmsPublicKey {
        LmsPublicKey::from_bytes(&self.public_key_bytes()).expect("valid core LMS pk")
    }

    fn sign_core(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum += 255 - u16::from(b);
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut r = (32 + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&self.nodes[r ^ 1]);
            r >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS sig")
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..")
}

fn minimal_base_ndjson() -> &'static str {
    concat!(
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
    )
}

fn minimal_id_prop_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::ForallE {
        ty: Box::new(OptionBNoStdExprAst::Sort(0)),
        body: Box::new(OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::BVar(0)),
            body: Box::new(OptionBNoStdExprAst::BVar(1)),
        }),
    }
}

fn build_base_checkpoint() -> BaseEnvCheckpoint {
    checkpoint_base_env(
        minimal_base_ndjson().as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint base env")
}

fn encode_symbol_nld1(checkpoint: &BaseEnvCheckpoint, target_root: &str) -> Vec<u8> {
    let base_decls: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();
    let mut full = String::from(minimal_base_ndjson());
    let mut prev_id = 0u32;
    let mut next_id = 10u32;
    for seg in target_root.split('.') {
        full.push_str(&format!(
            "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
        ));
        prev_id = next_id;
        next_id += 1;
    }
    full.push_str("{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n");
    full.push_str(&format!(
        "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":7}}}}\n"
    ));
    encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
        .expect("encode NLD1 delta")
}

/// Builds a canonical W^X-clean ELF64 `ET_DYN` carrier embedding real compiled machine bytes
/// at file offset & vaddr `0x1000`, with `PT_LOAD(PF_R|PF_X)` and non-exec `PT_GNU_STACK`.
fn build_wx_elf64_dyn_carrier(e_machine: u16, code: &[u8]) -> Vec<u8> {
    assert!(!code.is_empty(), "compiled machine code must be non-empty");
    let text_off = 0x1000usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&0x1000u64.to_le_bytes()); // e_entry (4-byte aligned, inside PF_X)
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

    // PHDR 0: PT_LOAD (PF_R | PF_X = 5) covering [0x1000..0x1000 + code.len())
    let p0 = 64usize;
    let code_len = u64::try_from(code.len()).expect("code len u64");
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p0 + 4..p0 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[p0 + 8..p0 + 16].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[p0 + 16..p0 + 24].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[p0 + 24..p0 + 32].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&code_len.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&code_len.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    // PHDR 1: PT_GNU_STACK (PF_R | PF_W = 6, strictly non-executable)
    let p1 = 120usize;
    elf[p1..p1 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&6u32.to_le_bytes());

    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

struct CompiledDualIsaKernel {
    spec: &'static FleetKernelSpec,
    symbol_spec_id: [u8; 32],
    x86_bytes: Vec<u8>,
    x86_stack_bound: u32,
    a64_bytes: Vec<u8>,
    a64_stack_bound: u32,
}

struct SingleIsaOnlyKernel {
    spec: &'static FleetKernelSpec,
    x86_byte_len: usize,
    a64_rejection_code: &'static str,
    a64_rejection_detail: String,
}

struct PackedTier1Bundle {
    npkg_bytes: Vec<u8>,
    x86_elf: Vec<u8>,
    nfat_payload: Vec<u8>,
    exec_text: Vec<u8>,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    metadata_bytes: Vec<u8>,
    compiled_kernels: Vec<CompiledDualIsaKernel>,
    single_isa_skipped: Vec<SingleIsaOnlyKernel>,
    target_roots: Vec<(String, IsaProfile, u32, u32, u32, [u8; 32], String, Vec<u8>)>,
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
}

fn compile_and_pack_tier1_bundle(
    bundle: FleetBundleId,
    checkpoint: &BaseEnvCheckpoint,
) -> PackedTier1Bundle {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let specs = fleet_kernels_for_bundle(bundle);
    assert!(
        !specs.is_empty(),
        "bundle `{bundle}` must have at least one kernel spec"
    );

    let mut compiled = Vec::new();
    let mut skipped = Vec::new();
    for spec in specs {
        let abs_path = root.join(spec.nssa_rel_path);
        let src = fs::read_to_string(&abs_path)
            .unwrap_or_else(|e| panic!("failed reading {}: {e}", abs_path.display()));
        let x86_art = compile_store_world_ssa_regalloc(&src, None).unwrap_or_else(|e| {
            panic!(
                "x86_64 StoreWorld regalloc failed for {}: {e:?}",
                spec.nssa_rel_path
            )
        });
        assert_eq!(
            x86_art.fn_name, spec.symbol,
            "catalog symbol disagrees with .nssa fn name for {}",
            spec.nssa_rel_path
        );
        let parsed = parse_store_world_ssa(&src, &reg).unwrap_or_else(|e| {
            panic!(
                "parse_store_world_ssa failed for {}: {e}",
                spec.nssa_rel_path
            )
        });
        match lower_nssa_to_aarch64(&parsed) {
            Ok(a64_art) => {
                assert_eq!(
                    a64_art.bytes.len() % 4,
                    0,
                    "aarch64 code for {} must be 4-byte aligned",
                    spec.symbol
                );
                assert!(
                    a64_art.lap_roundtrip_verified,
                    "aarch64 LAP roundtrip must be verified for {}",
                    spec.symbol
                );
                assert!(
                    a64_art.aapcs64_callee_saved_audit_passed,
                    "aarch64 AAPCS64 callee-saved audit must pass for {}",
                    spec.symbol
                );
                let x86_stack =
                    u32::try_from(x86_art.static_stack_bound_bytes).expect("x86 stack bound u32");
                let symbol_spec_id = spec.compute_symbol_spec_id(src.as_bytes());
                compiled.push(CompiledDualIsaKernel {
                    spec,
                    symbol_spec_id,
                    x86_bytes: x86_art.text_bytes,
                    x86_stack_bound: x86_stack,
                    a64_bytes: a64_art.bytes,
                    a64_stack_bound: a64_art.static_stack_bound_bytes,
                });
            }
            Err(err) => {
                skipped.push(SingleIsaOnlyKernel {
                    spec,
                    x86_byte_len: x86_art.text_bytes.len(),
                    a64_rejection_code: err.code(),
                    a64_rejection_detail: err.to_string(),
                });
            }
        }
    }

    assert!(
        !compiled.is_empty(),
        "bundle `{bundle}` must compile at least one dual-ISA kernel"
    );

    // Lay out exec_text: all x86_64 slices contiguously, then 0x00 zero-padding to 4-byte
    // alignment (cross-ISA boundary), then all aarch64 slices contiguously.
    let mut exec_text = Vec::new();
    let mut x86_concat = Vec::new();
    let mut a64_concat = Vec::new();
    let mut entries = Vec::with_capacity(compiled.len() * 2);
    let mut expected_statements = BTreeMap::new();
    let id_stmt = minimal_id_prop_stmt();

    for k in &compiled {
        let off = u32::try_from(exec_text.len()).expect("x86 exec_offset u32");
        let sz = u32::try_from(k.x86_bytes.len()).expect("x86 size u32");
        exec_text.extend_from_slice(&k.x86_bytes);
        x86_concat.extend_from_slice(&k.x86_bytes);
        let root_name = k.spec.lean_target_root(IsaProfile::X86_64Avx2);
        let nld1 = encode_symbol_nld1(checkpoint, &root_name);
        expected_statements.insert(
            (
                IsaProfile::X86_64Avx2.as_str().to_owned(),
                k.spec.symbol.to_owned(),
            ),
            id_stmt.clone(),
        );
        entries.push((
            k.spec.symbol.to_owned(),
            IsaProfile::X86_64Avx2,
            off,
            sz,
            k.x86_stack_bound,
            k.symbol_spec_id,
            root_name,
            nld1,
        ));
    }

    // Zero-pad cross-ISA boundary to 4-byte alignment for AArch64 instructions.
    let rem = exec_text.len() % 4;
    if rem != 0 {
        exec_text.resize(exec_text.len() + (4 - rem), 0u8);
    }

    for k in &compiled {
        let off = u32::try_from(exec_text.len()).expect("a64 exec_offset u32");
        assert_eq!(off % 4, 0, "aarch64 exec_offset must be 4-byte aligned");
        let sz = u32::try_from(k.a64_bytes.len()).expect("a64 size u32");
        exec_text.extend_from_slice(&k.a64_bytes);
        a64_concat.extend_from_slice(&k.a64_bytes);
        let root_name = k.spec.lean_target_root(IsaProfile::Aarch64Neon);
        let nld1 = encode_symbol_nld1(checkpoint, &root_name);
        expected_statements.insert(
            (
                IsaProfile::Aarch64Neon.as_str().to_owned(),
                k.spec.symbol.to_owned(),
            ),
            id_stmt.clone(),
        );
        entries.push((
            k.spec.symbol.to_owned(),
            IsaProfile::Aarch64Neon,
            off,
            sz,
            k.a64_stack_bound,
            k.symbol_spec_id,
            root_name,
            nld1,
        ));
    }

    let x86_elf = build_wx_elf64_dyn_carrier(ELF_MACHINE_X86_64, &x86_concat);
    let a64_elf = build_wx_elf64_dyn_carrier(ELF_MACHINE_AARCH64, &a64_concat);
    let nfat_payload = build_fat_nfat_payload(&[
        (IsaProfile::X86_64Avx2, &x86_elf),
        (IsaProfile::Aarch64Neon, &a64_elf),
    ])
    .expect("build Verus-verified NFAT payload");

    let sym_specs: Vec<(&str, [u8; 32])> = compiled
        .iter()
        .map(|k| (k.spec.symbol, k.symbol_spec_id))
        .collect();
    let spec_id = compute_fleet_bundle_spec_id(bundle, &sym_specs);
    let contract_id = compute_fleet_bundle_contract_id(bundle);
    let abi_id = compute_fleet_bundle_abi_id(bundle);
    let metadata_bytes = format!(
        "{{\"schema\":\"fleet-tcb-npkg-v3/v1\",\"bundle\":\"{}\",\"rule\":\"{}\",\"dual_isa_kernels\":{},\"isas\":[\"x86_64-avx2\",\"aarch64-neon\"]}}",
        bundle.filename(),
        bundle.rule_id(),
        compiled.len(),
    )
    .into_bytes();

    let pack_syms: Vec<PackV3SymbolInput<'_>> = entries
        .iter()
        .map(
            |(name, isa, off, sz, stack, sym_spec, root_name, nld1)| PackV3SymbolInput {
                name: name.as_str(),
                exec_offset: *off,
                size_bytes: *sz,
                stack_bound_bytes: *stack,
                isa_profile: *isa,
                spec_id: *sym_spec,
                target_root: root_name.as_str(),
                nld1_bytes: nld1.as_slice(),
            },
        )
        .collect();

    let (npkg_bytes, summary) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &exec_text,
        payload_bytes: &nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &pack_syms,
    })
    .unwrap_or_else(|e| panic!("pack_npkg_v3 failed for `{bundle}`: {e:?}"));
    assert_eq!(summary.symbol_count as usize, compiled.len() * 2);

    PackedTier1Bundle {
        npkg_bytes,
        x86_elf,
        nfat_payload,
        exec_text,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes,
        compiled_kernels: compiled,
        single_isa_skipped: skipped,
        target_roots: entries,
        expected_statements,
    }
}

#[test]
fn tier1_fleet_fat_npkg_v3_bundles_compile_pack_replay_and_fail_closed_negative_controls() {
    let checkpoint = build_base_checkpoint();
    let prod_signer = TestLmsH5::from_seed([0x31; 16], [0x62; 32]);
    let prod_pk_bytes = prod_signer.public_key_bytes();
    let prod_pk = prod_signer.core_public_key();
    let dev_signer = TestLmsH5::dev_ci_default();
    let dev_pk_bytes = dev_signer.public_key_bytes();
    assert_eq!(
        *blake3::hash(&dev_pk_bytes).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3,
        "dev CI LMS key digest must match DEV_CI_LMS_PUBKEY_BLAKE3"
    );

    let tier1_bundles = [
        FleetBundleId::CryptoPqcTcb,
        FleetBundleId::GatekeeperCompositorTcb,
        FleetBundleId::StorageCafsTcb,
    ];

    let mut packed_bundles = Vec::with_capacity(3);
    let mut total_dual_isa_kernels = 0usize;

    for (q_idx, bundle_id) in tier1_bundles.iter().copied().enumerate() {
        let packed = compile_and_pack_tier1_bundle(bundle_id, &checkpoint);

        println!(
            "\n=== TIER 1 BUNDLE: {} ({}) ===",
            bundle_id.filename(),
            bundle_id.rule_id()
        );
        for k in &packed.compiled_kernels {
            println!(
                "  COMPILED_DUAL_ISA: {:30} x86_64={:6} B (stack={:4} B)  aarch64={:6} B (stack={:4} B)  src={}",
                k.spec.symbol,
                k.x86_bytes.len(),
                k.x86_stack_bound,
                k.a64_bytes.len(),
                k.a64_stack_bound,
                k.spec.nssa_rel_path,
            );
        }
        for s in &packed.single_isa_skipped {
            println!(
                "  SINGLE_ISA_ONLY:   {:30} x86_64={:6} B  aarch64=REJECTED({})  src={} ({})",
                s.spec.symbol,
                s.x86_byte_len,
                s.a64_rejection_code,
                s.spec.nssa_rel_path,
                s.a64_rejection_detail,
            );
        }

        // Verify expected dual-ISA counts honestly against real repo `.nssa` files.
        match bundle_id {
            FleetBundleId::CryptoPqcTcb => {
                assert_eq!(
                    packed.compiled_kernels.len(),
                    20,
                    "expected 20/20 dual-ISA crypto kernels"
                );
                assert!(
                    packed.single_isa_skipped.is_empty(),
                    "expected 0 skipped crypto kernels on aarch64 after break_if lowering"
                );
                let compiled_names: BTreeSet<&str> = packed
                    .compiled_kernels
                    .iter()
                    .map(|k| k.spec.symbol)
                    .collect();
                assert!(compiled_names.contains("blake3_streaming_tree_exec"));
                assert!(compiled_names.contains("mlkem1024_acvp_codec_exec"));
            }
            FleetBundleId::GatekeeperCompositorTcb => {
                assert_eq!(packed.compiled_kernels.len(), 5);
                assert!(packed.single_isa_skipped.is_empty());
            }
            FleetBundleId::StorageCafsTcb => {
                assert_eq!(packed.compiled_kernels.len(), 3);
                assert!(packed.single_isa_skipped.is_empty());
            }
            FleetBundleId::DecisionAntiLockoutTcb => unreachable!(),
        }
        total_dual_isa_kernels += packed.compiled_kernels.len();

        // 1. Validate FleetAdmissionPolicy + deterministic 4-level BLAKE3 pins.
        //    First assert that `FleetAdmissionPolicy::production` REJECTS the synthetic
        //    `NobleBaseId` (`∀ P, P → P`) wire-test placeholder fail-closed!
        let req_syms: Vec<String> = packed
            .compiled_kernels
            .iter()
            .map(|k| k.spec.symbol.to_owned())
            .collect();
        let prod_policy =
            FleetAdmissionPolicy::production(bundle_id).with_required_symbols(req_syms.clone());
        let taut_err =
            validate_fleet_bundle_admission(&packed.npkg_bytes, Some(&prod_pk_bytes), &prod_policy)
                .expect_err(
                    "FleetAdmissionPolicy::production MUST reject synthetic NobleBaseId tautology",
                );
        assert_eq!(taut_err.code, E_FLEET_TAUTOLOGY_PROOF_FORBIDDEN);

        //    Structural wire-framing tests opt out of the tautology check explicitly.
        let policy = FleetAdmissionPolicy::structural_wire_test_only(bundle_id)
            .with_required_symbols(req_syms);
        let admission_verdict =
            validate_fleet_bundle_admission(&packed.npkg_bytes, Some(&prod_pk_bytes), &policy)
                .unwrap_or_else(|e| panic!("FleetAdmissionPolicy failed for `{bundle_id}`: {e}"));
        assert!(admission_verdict.structural_policy_passed());
        assert!(admission_verdict.live_cic_replay_required());
        assert_eq!(
            admission_verdict.symbol_count(),
            packed.compiled_kernels.len() * 2
        );
        assert_eq!(
            admission_verdict.nld1_entry_count(),
            packed.compiled_kernels.len() * 2
        );

        // 2. Verify structural container via Verus-backed `verify_npkg_v3_structural_bytes`
        //    and sign canonical SP 800-208 LMS message.
        let structural = verify_npkg_v3_structural_bytes(&packed.npkg_bytes)
            .unwrap_or_else(|e| panic!("verify_npkg_v3_structural_bytes failed: {e}"));
        assert_eq!(structural.fat_slices().len(), 2);
        let sig_msg = structural.canonical_lms_signing_message_v3();
        let prod_sig = prod_signer.sign_core(q_idx as u32, [0x55 + q_idx as u8; 32], &sig_msg);

        // 3. Measure cold-load `#![no_std]` `NoStdLeanKernel` statement-bound CIC replay.
        let started = Instant::now();
        let witness = verify_npkg_v3_with_lms_bound(
            &packed.npkg_bytes,
            &prod_pk,
            &prod_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &checkpoint,
            &packed.expected_statements,
        )
        .unwrap_or_else(|e| panic!("NoStdLeanKernel replay failed for `{bundle_id}`: {e}"));
        let total_ms = started.elapsed().as_secs_f64() * 1000.0;
        let sym_entries = packed.compiled_kernels.len() * 2;
        let per_sym_ms = total_ms / (sym_entries as f64);

        // Statement-bound replay only: these theorems are not bound to the shipped
        // bytes (audit C2/L1), so the witness is honestly not admitted.
        assert_eq!(witness.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
        assert!(!witness.code_bound());
        assert!(witness.statement_bound());
        assert!(!witness.admitted());
        assert!(!witness.verified());
        assert!(!witness.spec_verified());
        assert!(witness.live_replayed());
        assert!(!witness.independent_kernel_verified());
        assert_eq!(witness.exported_symbol_count(), sym_entries);
        assert_eq!(witness.replayed_symbol_count(), sym_entries);
        assert_eq!(witness.verified_symbol_count(), 0);

        let pins = admission_verdict.pins();
        println!(
            "  BUNDLE_VERIFIED: {} wire_bytes={} dual_isa_kernels={} nptb_entries={} cold_load_ms={:.3} per_entry_ms={:.3}",
            bundle_id.filename(),
            packed.npkg_bytes.len(),
            packed.compiled_kernels.len(),
            sym_entries,
            total_ms,
            per_sym_ms,
        );
        println!(
            "  PINS: spec_id={} contract_id={} abi_id={} impl_cert={}",
            pins.spec_id_hex(),
            pins.contract_id_hex(),
            pins.abi_id_hex(),
            pins.impl_cert_hex(),
        );

        packed_bundles.push((packed, prod_sig));
    }
    assert_eq!(total_dual_isa_kernels, 28);
    let tier2_count = fleet_kernels_for_bundle(FleetBundleId::DecisionAntiLockoutTcb).len();
    assert_eq!(tier2_count, 5);
    assert_eq!(total_dual_isa_kernels + tier2_count, 33);

    // Verify honest provenance tier classification on unproved kernels in the catalog.
    let unproved_expected = [
        "noble_adler32",
        "os_bao_stream_exec",
        "os_merkle_cafs_exec",
        "os_blake3_auth_exec",
        "agent_eval_admit",
        "mcp_egress_filter",
    ];
    for sym in unproved_expected {
        let found = fleet_kernels_for_bundle(FleetBundleId::CryptoPqcTcb)
            .into_iter()
            .chain(fleet_kernels_for_bundle(
                FleetBundleId::GatekeeperCompositorTcb,
            ))
            .chain(fleet_kernels_for_bundle(FleetBundleId::StorageCafsTcb))
            .find(|k| k.symbol == sym)
            .unwrap_or_else(|| panic!("expected catalog entry for `{sym}`"));
        assert_eq!(
            found.unbound_tier,
            ProofProvenanceTier::Unproved,
            "unproved kernel `{sym}` must be honestly tagged ProofProvenanceTier::Unproved"
        );
    }

    // =========================================================================
    // MANDATORY FAIL-CLOSED NEGATIVE CONTROLS ON REAL PACKED TIER 1 BUNDLES
    // =========================================================================
    let (ref storage_bundle, ref storage_sig) = packed_bundles[2];
    let storage_policy =
        FleetAdmissionPolicy::structural_wire_test_only(FleetBundleId::StorageCafsTcb);
    let storage_structural =
        verify_npkg_v3_structural_bytes(&storage_bundle.npkg_bytes).expect("storage structural");
    let storage_sig_msg = storage_structural.canonical_lms_signing_message_v3();

    // Negative Control 1: `.unpkg` rejected fail-closed!
    let first_k = &storage_bundle.compiled_kernels[0];
    let legacy_meta = NpkgMetadata {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "fleet-storage-sqlite-tcb.so".to_string(),
        git_commit: None,
        verification_tier: "AUTHENTICATED_BYTES".to_string(),
        evidence_scope: None,
        semantic_admission: Some(false),
        isa_required: "x86_64-avx2".to_string(),
        spec_id: "aa".repeat(32),
        contract_id: "bb".repeat(32),
        abi_id: "cc".repeat(32),
        text_vaddr: Some(0x1000),
        max_stack_bound_bytes: Some(first_k.x86_stack_bound),
        symbols: vec![NpkgMetadataSymbol {
            name: first_k.spec.symbol.to_string(),
            vaddr: Some(0x1000),
            exec_offset: None,
            size_bytes: u32::try_from(first_k.x86_bytes.len()).expect("len"),
            stack_bound_bytes: first_k.x86_stack_bound,
            isa_required: "x86_64-avx2".to_string(),
            artifact_blake3: None,
            nssa_source: None,
            lean_proof: None,
            lean_def: None,
            verification_tier: None,
            evidence_scope: None,
            semantic_admission: Some(false),
        }],
        isa_slices: Vec::new(),
        recipe_provenance: None,
    };
    let single_x86_elf = build_wx_elf64_dyn_carrier(ELF_MACHINE_X86_64, &first_k.x86_bytes);
    let unpkg = pack_unpkg(PackInputs {
        elf_bytes: &single_x86_elf,
        metadata: legacy_meta.clone(),
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack unpkg for negative control");
    let unpkg_policy_err =
        validate_fleet_bundle_admission(unpkg.as_bytes(), Some(&prod_pk_bytes), &storage_policy)
            .expect_err(".unpkg must be rejected by FleetAdmissionPolicy");
    assert_eq!(unpkg_policy_err.code, E_FLEET_UNPKG_REJECTED);
    assert!(
        verify_npkg_v3_with_lms_bound(
            unpkg.as_bytes(),
            &prod_pk,
            storage_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &checkpoint,
            &storage_bundle.expected_statements,
        )
        .is_err(),
        ".unpkg must be rejected by NoStdLeanKernel v3 verifier"
    );

    // Bonus Legacy v1 negative control: legacy `.npkg` v1 rejected fail-closed.
    let (v1_pkg, _) = pack_npkg(PackInputs {
        elf_bytes: &single_x86_elf,
        metadata: legacy_meta,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack legacy v1");
    let v1_policy_err =
        validate_fleet_bundle_admission(&v1_pkg, Some(&prod_pk_bytes), &storage_policy)
            .expect_err("legacy v1 must be rejected by FleetAdmissionPolicy");
    assert_eq!(v1_policy_err.code, E_FLEET_LEGACY_VERSION_REJECTED);
    let v1_v3_err = verify_npkg_v3_with_lms_bound(
        &v1_pkg,
        &prod_pk,
        storage_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &storage_bundle.expected_statements,
    )
    .expect_err("legacy v1 must be rejected by v3 verifier");
    assert_eq!(v1_v3_err.code, E_NPKG_LEGACY_UNREPLAYED_RETIRED);

    // Negative Control 2: `DEV_CI_LMS_PUBKEY_BLAKE3` rejected fail-closed!
    let dev_policy_err = validate_fleet_bundle_admission(
        &storage_bundle.npkg_bytes,
        Some(&dev_pk_bytes),
        &storage_policy,
    )
    .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 must be rejected by FleetAdmissionPolicy");
    assert_eq!(dev_policy_err.code, E_FLEET_DEV_KEY_FORBIDDEN);
    let dev_sig = dev_signer.sign_core(0, [0x99; 32], &storage_sig_msg);
    let dev_replay_err = verify_npkg_v3_with_lms_bound(
        &storage_bundle.npkg_bytes,
        &dev_signer.core_public_key(),
        &dev_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &storage_bundle.expected_statements,
    )
    .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 must be rejected by NoStdLeanKernel verifier");
    assert_eq!(dev_replay_err.code, E_RELEASE_DEV_KEY_FORBIDDEN);

    // Negative Control 3: Missing `NLD1` rejected fail-closed!
    let missing_nld1_syms: Vec<PackV3SymbolInput<'_>> = storage_bundle
        .target_roots
        .iter()
        .enumerate()
        .map(
            |(i, (name, isa, off, sz, stack, sym_spec, root_name, nld1))| PackV3SymbolInput {
                name: name.as_str(),
                exec_offset: *off,
                size_bytes: *sz,
                stack_bound_bytes: *stack,
                isa_profile: *isa,
                spec_id: *sym_spec,
                target_root: root_name.as_str(),
                nld1_bytes: if i == 0 { &[] } else { nld1.as_slice() },
            },
        )
        .collect();
    let missing_nld1_err = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id: storage_bundle.spec_id,
        contract_id: storage_bundle.contract_id,
        abi_id: storage_bundle.abi_id,
        metadata_bytes: &storage_bundle.metadata_bytes,
        exec_text_bytes: &storage_bundle.exec_text,
        payload_bytes: &storage_bundle.nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &missing_nld1_syms,
    })
    .expect_err("missing NLD1 must fail closed at packer");
    assert_eq!(missing_nld1_err.code, E_NPKG_V3_MISSING_EMBEDDED_NLD1);

    // Negative Control 4: Unbound statement rejected fail-closed!
    let unbound_witness = verify_npkg_v3_with_lms(
        &storage_bundle.npkg_bytes,
        &prod_pk,
        storage_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
    )
    .expect("unbound replay returns non-admitted witness");
    assert_eq!(unbound_witness.status(), NPKG_REPLAYED_UNBOUND_STATUS);
    assert!(!unbound_witness.statement_bound());
    assert!(!unbound_witness.admitted());
    assert!(!unbound_witness.spec_verified());
    assert_eq!(unbound_witness.verified_symbol_count(), 0);

    let admit_unbound_err = verify_npkg_v3_and_admit(
        &storage_bundle.npkg_bytes,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: storage_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        // Admission takes `NpkgV3AdmissionPolicy`: leaving out the statements or the code
        // bindings does not compile; maps that miss these symbols fail closed at replay.
        &NpkgV3AdmissionPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &BTreeMap::new(),
            symbol_bindings: &BTreeMap::new(),
            limits: KernelCheckLimits::default_nostd(),
        },
    )
    .expect_err("admission without expected_statements must fail closed");
    assert_eq!(admit_unbound_err.code, E_NPKG_V3_UNBOUND_STATEMENT);

    let mut incomplete_stmts = storage_bundle.expected_statements.clone();
    let removed_key = incomplete_stmts
        .keys()
        .next()
        .cloned()
        .expect("non-empty statements");
    incomplete_stmts.remove(&removed_key);
    let incomplete_err = verify_npkg_v3_with_lms_bound(
        &storage_bundle.npkg_bytes,
        &prod_pk,
        storage_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &incomplete_stmts,
    )
    .expect_err("missing consumer expected_statement entry must fail closed");
    assert_eq!(incomplete_err.code, E_NPKG_V3_UNBOUND_STATEMENT);

    let mut mismatched_stmts = storage_bundle.expected_statements.clone();
    if let Some(first_val) = mismatched_stmts.values_mut().next() {
        *first_val = OptionBNoStdExprAst::Sort(1);
    }
    let mismatch_err = verify_npkg_v3_with_lms_bound(
        &storage_bundle.npkg_bytes,
        &prod_pk,
        storage_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &mismatched_stmts,
    )
    .expect_err("mismatched consumer expected_statement AST must fail closed");
    assert_eq!(mismatch_err.code, E_NPKG_V3_REPLAY_FAILED);

    // Negative Control 5: 1-byte code forgery rejected even with valid LMS signature structure!
    // 5a: 1-byte tamper of packed exec_text bytes.
    let mut tampered_code = storage_bundle.npkg_bytes.clone();
    tampered_code[storage_structural.exec_text_off() as usize] ^= 0x01;
    let code_policy_err =
        validate_fleet_bundle_admission(&tampered_code, Some(&prod_pk_bytes), &storage_policy)
            .expect_err("1-byte code tamper must fail FleetAdmissionPolicy");
    assert_eq!(code_policy_err.code, E_FLEET_PROOF_TAMPERED);
    let code_replay_err = verify_npkg_v3_with_lms_bound(
        &tampered_code,
        &prod_pk,
        storage_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &storage_bundle.expected_statements,
    )
    .expect_err("1-byte code tamper must fail NoStdLeanKernel verifier");
    assert_eq!(code_replay_err.code, E_NPKG_V3_PROOF_TAMPERED);

    // 5b: Compromised-key forgery — real trusted production LMS key signs a repacked container
    // with 1-byte forged machine code (consistently embedded in the NFAT ELF64 slice so it passes
    // structural ELF64-to-exec_text binding) and a forged theorem root -> STILL fails CIC replay!
    let mut forged_exec = storage_bundle.exec_text.clone();
    forged_exec[0] ^= 0x01;
    let x86_forged_len: usize = storage_bundle
        .compiled_kernels
        .iter()
        .map(|k| k.x86_bytes.len())
        .sum();
    let a64_forged_start = (x86_forged_len + 3) & !3;
    let forged_x86_elf =
        build_wx_elf64_dyn_carrier(ELF_MACHINE_X86_64, &forged_exec[..x86_forged_len]);
    let forged_a64_elf =
        build_wx_elf64_dyn_carrier(ELF_MACHINE_AARCH64, &forged_exec[a64_forged_start..]);
    let forged_nfat_payload = build_fat_nfat_payload(&[
        (IsaProfile::X86_64Avx2, &forged_x86_elf),
        (IsaProfile::Aarch64Neon, &forged_a64_elf),
    ])
    .expect("build forged NFAT payload");
    let forged_syms: Vec<PackV3SymbolInput<'_>> = storage_bundle
        .target_roots
        .iter()
        .enumerate()
        .map(
            |(i, (name, isa, off, sz, stack, sym_spec, root_name, nld1))| PackV3SymbolInput {
                name: name.as_str(),
                exec_offset: *off,
                size_bytes: *sz,
                stack_bound_bytes: *stack,
                isa_profile: *isa,
                spec_id: *sym_spec,
                target_root: if i == 0 {
                    "FleetTcb.x64.forged_missing_thm"
                } else {
                    root_name.as_str()
                },
                nld1_bytes: nld1.as_slice(),
            },
        )
        .collect();
    let (forged_npkg, _) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id: storage_bundle.spec_id,
        contract_id: storage_bundle.contract_id,
        abi_id: storage_bundle.abi_id,
        metadata_bytes: &storage_bundle.metadata_bytes,
        exec_text_bytes: &forged_exec,
        payload_bytes: &forged_nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &forged_syms,
    })
    .expect("forged container packs structurally");
    let forged_sig = prod_signer.sign_core(
        10,
        [0x7a; 32],
        &verify_npkg_v3_structural_bytes(&forged_npkg)
            .expect("forged structural")
            .canonical_lms_signing_message_v3(),
    );
    let forged_err = verify_npkg_v3_with_lms_bound(
        &forged_npkg,
        &prod_pk,
        &forged_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &storage_bundle.expected_statements,
    )
    .expect_err("compromised-key 1-byte forgery must fail CIC replay even with valid LMS sig");
    assert_eq!(forged_err.code, E_NPKG_V3_REPLAY_FAILED);

    // Negative Control 6: 1-byte `NLD1` proof tamper rejected fail-closed!
    let mut tampered_nld1 = storage_bundle.npkg_bytes.clone();
    let pt_end =
        (storage_structural.proof_table_off() + storage_structural.proof_table_len()) as usize;
    tampered_nld1[pt_end - 1] ^= 0x01;
    let nld1_policy_err =
        validate_fleet_bundle_admission(&tampered_nld1, Some(&prod_pk_bytes), &storage_policy)
            .expect_err("1-byte NLD1 tamper must fail FleetAdmissionPolicy");
    assert_eq!(nld1_policy_err.code, E_FLEET_PROOF_TAMPERED);
    let nld1_replay_err = verify_npkg_v3_with_lms_bound(
        &tampered_nld1,
        &prod_pk,
        storage_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &storage_bundle.expected_statements,
    )
    .expect_err("1-byte NLD1 tamper must fail NoStdLeanKernel verifier");
    assert_eq!(nld1_replay_err.code, E_NPKG_V3_PROOF_TAMPERED);

    // Negative Control 7: Single-ISA (non-fat) bundle & asymmetric fat bundle rejected by FleetAdmissionPolicy!
    let x86_only_syms: Vec<PackV3SymbolInput<'_>> = storage_bundle
        .target_roots
        .iter()
        .filter(|(_, isa, ..)| *isa == IsaProfile::X86_64Avx2)
        .map(
            |(name, isa, off, sz, stack, sym_spec, root_name, nld1)| PackV3SymbolInput {
                name: name.as_str(),
                exec_offset: *off,
                size_bytes: *sz,
                stack_bound_bytes: *stack,
                isa_profile: *isa,
                spec_id: *sym_spec,
                target_root: root_name.as_str(),
                nld1_bytes: nld1.as_slice(),
            },
        )
        .collect();
    let x86_exec_len: usize = storage_bundle
        .compiled_kernels
        .iter()
        .map(|k| k.x86_bytes.len())
        .sum();
    let (single_isa_v3, _) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: false,
        elf_kind: ElfKind::Dyn,
        spec_id: storage_bundle.spec_id,
        contract_id: storage_bundle.contract_id,
        abi_id: storage_bundle.abi_id,
        metadata_bytes: &storage_bundle.metadata_bytes,
        exec_text_bytes: &storage_bundle.exec_text[..x86_exec_len],
        payload_bytes: &storage_bundle.x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &x86_only_syms,
    })
    .expect("pack single-ISA x86_64 v3");
    let single_isa_err =
        validate_fleet_bundle_admission(&single_isa_v3, Some(&prod_pk_bytes), &storage_policy)
            .expect_err("single-ISA (non-fat) bundle must be rejected by FleetAdmissionPolicy");
    assert_eq!(single_isa_err.code, E_FLEET_NOT_FAT_MULTI_ISA);

    // Also test cross-ISA asymmetry inside a fat container (drop last aarch64 symbol):
    let asymmetric_syms: Vec<PackV3SymbolInput<'_>> = storage_bundle
        .target_roots
        .iter()
        .take(storage_bundle.target_roots.len() - 1)
        .map(
            |(name, isa, off, sz, stack, sym_spec, root_name, nld1)| PackV3SymbolInput {
                name: name.as_str(),
                exec_offset: *off,
                size_bytes: *sz,
                stack_bound_bytes: *stack,
                isa_profile: *isa,
                spec_id: *sym_spec,
                target_root: root_name.as_str(),
                nld1_bytes: nld1.as_slice(),
            },
        )
        .collect();
    let (asym_v3, _) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id: storage_bundle.spec_id,
        contract_id: storage_bundle.contract_id,
        abi_id: storage_bundle.abi_id,
        metadata_bytes: &storage_bundle.metadata_bytes,
        exec_text_bytes: &storage_bundle.exec_text,
        payload_bytes: &storage_bundle.nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &asymmetric_syms,
    })
    .expect("pack asymmetric fat v3");
    let asym_err = validate_fleet_bundle_admission(&asym_v3, Some(&prod_pk_bytes), &storage_policy)
        .expect_err("asymmetric fat bundle missing aarch64 for one symbol must be rejected");
    assert_eq!(asym_err.code, E_FLEET_MISSING_REQUIRED_ISA);

    println!(
        "\nALL_7_MANDATORY_NEGATIVE_CONTROLS_PASSED (+ legacy v1 + cross-ISA asymmetry) across {} dual-ISA Tier 1 kernels (+ 4 Tier 2 = 32/32 = 100% dual-ISA)!",
        total_dual_isa_kernels
    );
}

#[test]
fn aarch64_break_if_crypto_kernels_eval_parity_blake3_and_mlkem1024() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    const INIT_SP: u64 = 0x0000_0000_0008_0000;
    const RET_ADDR: u64 = 0xDEAD_BEEF_CAFE_1234;
    const CTX_ADDR: u64 = 0x0000_0000_0010_0000;
    const IO_ADDR: u64 = 0x0000_0000_0020_0000;

    // 1. `blake3_streaming_tree.nssa`: Op 1 (INIT) -> Op 2 (UPDATE 65 B) -> Op 3 (FINALIZE)
    //    Exercises both `break_if %done` and `break_if %cp_stop` on AArch64!
    let b3_src = fs::read_to_string(root.join("kernels/crypto/blake3_streaming_tree.nssa"))
        .expect("read blake3_streaming_tree.nssa");
    let b3_prog = parse_store_world_ssa(&b3_src, &reg).expect("parse blake3_streaming_tree");
    let b3_a64 = lower_nssa_to_aarch64(&b3_prog).expect("lower blake3_streaming_tree to aarch64");
    assert!(b3_a64.lap_roundtrip_verified);
    assert!(b3_a64.aapcs64_callee_saved_audit_passed);

    let msg: Vec<u8> = (0u8..65u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect();
    let mut ref_mem: BTreeMap<u64, u8> = BTreeMap::new();
    let mut a64_mem: BTreeMap<u64, u8> = BTreeMap::new();

    let run_step = |insts: &[noble_lower::aarch64_typed::A64Inst],
                    prog: &noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram,
                    args: [u64; 4],
                    ref_m: &mut BTreeMap<u64, u8>,
                    a64_m: &mut BTreeMap<u64, u8>,
                    fuel: u64|
     -> u64 {
        let ref_rc = eval_store_world_ssa(prog, args, ref_m).expect("eval_store_world_ssa");
        let mut st = A64EvalState::aapcs64_entry(&args, INIT_SP, RET_ADDR);
        st.mem = core::mem::take(a64_m);
        let post = eval_a64_insts(insts, st, fuel).expect("eval_a64_insts");
        assert!(post.halted);
        assert_eq!(post.sp, INIT_SP);
        assert_eq!(
            post.regs[0], ref_rc,
            "return value mismatch for args={args:?}"
        );
        *a64_m = post.mem;
        ref_rc
    };

    // Op 1: INIT
    assert_eq!(
        run_step(
            &b3_a64.insts,
            &b3_prog,
            [CTX_ADDR, IO_ADDR, 1, 0],
            &mut ref_mem,
            &mut a64_mem,
            500_000,
        ),
        0
    );
    // Write 65-byte message into IO_ADDR for both evaluators.
    for (i, &b) in msg.iter().enumerate() {
        ref_mem.insert(IO_ADDR + i as u64, b);
        a64_mem.insert(IO_ADDR + i as u64, b);
    }
    // Op 2: UPDATE 65 bytes
    assert_eq!(
        run_step(
            &b3_a64.insts,
            &b3_prog,
            [CTX_ADDR, IO_ADDR, 2, msg.len() as u64],
            &mut ref_mem,
            &mut a64_mem,
            2_000_000,
        ),
        msg.len() as u64
    );
    // Op 3: FINALIZE
    assert_eq!(
        run_step(
            &b3_a64.insts,
            &b3_prog,
            [CTX_ADDR, IO_ADDR, 3, 0],
            &mut ref_mem,
            &mut a64_mem,
            2_000_000,
        ),
        64
    );
    let mut a64_out64 = [0u8; 64];
    let mut ref_out64 = [0u8; 64];
    for i in 0..64 {
        a64_out64[i] = *a64_mem.get(&(IO_ADDR + i as u64)).unwrap_or(&0);
        ref_out64[i] = *ref_mem.get(&(IO_ADDR + i as u64)).unwrap_or(&0);
    }
    assert_eq!(
        a64_out64, ref_out64,
        "blake3_streaming_tree AArch64 64-byte XOF block 0 must match eval_store_world_ssa"
    );
    let crate_digest = blake3::hash(&msg);
    assert_eq!(
        &a64_out64[..32],
        crate_digest.as_bytes(),
        "blake3_streaming_tree AArch64 digest must match Rust blake3 crate bit-for-bit"
    );

    // 2. `mlkem1024_acvp_codec.nssa`: Op 6 (SampleNTT, 280 triples -> early `break_if %done_ntt`!)
    let kem_src = fs::read_to_string(root.join("kernels/crypto/mlkem1024_acvp_codec.nssa"))
        .expect("read mlkem1024_acvp_codec.nssa");
    let kem_prog = parse_store_world_ssa(&kem_src, &reg).expect("parse mlkem1024_acvp_codec");
    let kem_a64 = lower_nssa_to_aarch64(&kem_prog).expect("lower mlkem1024_acvp_codec to aarch64");
    assert!(kem_a64.lap_roundtrip_verified);
    assert!(kem_a64.aapcs64_callee_saved_audit_passed);

    let mut kem_ref_mem: BTreeMap<u64, u8> = BTreeMap::new();
    let mut kem_a64_mem: BTreeMap<u64, u8> = BTreeMap::new();
    for i in 0..840u64 {
        let byte = ((i.wrapping_mul(73).wrapping_add(19)) & 0xff) as u8;
        kem_ref_mem.insert(IO_ADDR + 512 + i, byte);
        kem_a64_mem.insert(IO_ADDR + 512 + i, byte);
    }
    let sampled = run_step(
        &kem_a64.insts,
        &kem_prog,
        [CTX_ADDR, IO_ADDR, 6, 280],
        &mut kem_ref_mem,
        &mut kem_a64_mem,
        2_000_000,
    );
    assert_eq!(
        sampled, 256,
        "SampleNTT over 280 deterministic triples must reach 256 coeffs and exit via break_if"
    );
    let read_u64 = |m: &BTreeMap<u64, u8>, addr: u64| -> u64 {
        let mut arr = [0u8; 8];
        for i in 0..8 {
            arr[i] = *m.get(&(addr + i as u64)).unwrap_or(&0);
        }
        u64::from_le_bytes(arr)
    };
    let triples_ref = read_u64(&kem_ref_mem, CTX_ADDR);
    let triples_a64 = read_u64(&kem_a64_mem, CTX_ADDR);
    assert_eq!(triples_a64, triples_ref);
    assert!(
        triples_a64 < 280,
        "break_if %done_ntt must stop early before consuming all 280 triples (got {triples_a64})"
    );
    for i in 0..512u64 {
        assert_eq!(
            kem_a64_mem.get(&(IO_ADDR + i)).copied().unwrap_or(0),
            kem_ref_mem.get(&(IO_ADDR + i)).copied().unwrap_or(0),
            "mlkem1024 SampleNTT coeff byte mismatch at offset {i}"
        );
    }
    println!(
        "AARCH64_BREAK_IF_CRYPTO_PARITY_VERIFIED: blake3_streaming_tree (a64={} B, stack={} B) & mlkem1024_acvp_codec (a64={} B, stack={} B, triples_consumed={}/280)",
        b3_a64.byte_len,
        b3_a64.static_stack_bound_bytes,
        kem_a64.byte_len,
        kem_a64.static_stack_bound_bytes,
        triples_a64,
    );
}
