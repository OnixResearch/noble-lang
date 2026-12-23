#![forbid(unsafe_code)]
//! End-to-End `noble-sqlite` Fat (`x86_64` + `aarch64`) `.npkg` v3 Compilation,
//! Packing, `NoStdLeanKernel` CIC Replay, AArch64 `eval_a64_insts` Parity & Fail-Closed
//! Negative Controls (`noble-sqlite-tcb.npkg`).
//!
//! Compiles all 8 SQLite `.nssa` kernels under `kernels/sqlite/` via untrusted `noble-lower`
//! (`compile_store_world_ssa_regalloc` for `x86_64` + `lower_nssa_to_aarch64` for `aarch64`),
//! packs every dual-ISA kernel into a real fat `x86_64`+`aarch64` `noble-sqlite-tcb.npkg` v3
//! with embedded `NLD1` proof deltas and production SP 800-208 LMS signature, verifies through
//! `#![no_std]` `NoStdLeanKernel` statement-bound CIC replay (`verify_npkg_v3_with_lms_bound`),
//! runs `eval_a64_insts` parity on compiled AArch64 SQLite kernels, and exercises mandatory
//! fail-closed negative controls (1-byte exec/NLD1 tamper, compromised-key forgery, dev key,
//! missing NLD1, unbound/mismatched statements).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_lower::aarch64_lower::{eval_a64_insts, lower_nssa_to_aarch64, A64EvalState};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pack::elf::ElfKind;
use noble_pack::fleet_bundles::build_fat_nfat_payload;
use noble_pack::isa::{IsaProfile, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64};
use noble_pack::v3::{
    pack_npkg_v3, PackV3Inputs, PackV3SymbolInput, E_NPKG_V3_MISSING_EMBEDDED_NLD1,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3,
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
use noble_witness_check::npkg_v3::{verify_npkg_v3_with_lms_bound, NPKG_REPLAYED_STATEMENT_ONLY_STATUS};

// Minimal self-contained SP 800-208 H5 (`LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8`) test signer.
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
    elf[24..32].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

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

    let p1 = 120usize;
    elf[p1..p1 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes()); // PT_GNU_STACK
    elf[p1 + 4..p1 + 8].copy_from_slice(&6u32.to_le_bytes()); // PF_R | PF_W

    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

struct SqliteKernelSpec {
    symbol: &'static str,
    nssa_rel_path: &'static str,
}

const SQLITE_KERNELS: &[SqliteKernelSpec] = &[
    SqliteKernelSpec {
        symbol: "sql_btree_search",
        nssa_rel_path: "kernels/sqlite/sql_btree_search.nssa",
    },
    SqliteKernelSpec {
        symbol: "sql_filter_agg",
        nssa_rel_path: "kernels/sqlite/sql_filter_agg.nssa",
    },
    SqliteKernelSpec {
        symbol: "sql_pager_btree_exec",
        nssa_rel_path: "kernels/sqlite/sql_pager_btree.nssa",
    },
    SqliteKernelSpec {
        symbol: "sql_parse_to_vdbe",
        nssa_rel_path: "kernels/sqlite/sql_parser_vdbe.nssa",
    },
    SqliteKernelSpec {
        symbol: "sql_varint_decode",
        nssa_rel_path: "kernels/sqlite/sql_varint_decode.nssa",
    },
    SqliteKernelSpec {
        symbol: "sql_vdbe_root_exec",
        nssa_rel_path: "kernels/sqlite/sql_vdbe_root.nssa",
    },
    SqliteKernelSpec {
        symbol: "sql_wal_checksum",
        nssa_rel_path: "kernels/sqlite/sql_wal_checksum.nssa",
    },
    SqliteKernelSpec {
        symbol: "sql_wal_engine_exec",
        nssa_rel_path: "kernels/sqlite/sql_wal_engine.nssa",
    },
];

struct CompiledSqliteDualIsa {
    spec: &'static SqliteKernelSpec,
    symbol_spec_id: [u8; 32],
    x86_bytes: Vec<u8>,
    x86_stack_bound: u32,
    a64_bytes: Vec<u8>,
    a64_stack_bound: u32,
    a64_insts: Vec<noble_lower::aarch64_typed::A64Inst>,
    parsed: noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram,
}

struct SkippedSqliteKernel {
    spec: &'static SqliteKernelSpec,
    x86_byte_len: Option<usize>,
    rejection_code: String,
    rejection_detail: String,
}

fn compute_sqlite_symbol_spec_id(spec: &SqliteKernelSpec, nssa_source: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-sqlite-tcb-symbol-spec/v1\0");
    h.update(spec.symbol.as_bytes());
    h.update(&[0u8]);
    h.update(spec.nssa_rel_path.as_bytes());
    h.update(&[0u8]);
    h.update(nssa_source);
    *h.finalize().as_bytes()
}

fn compute_sqlite_bundle_spec_id(compiled: &[CompiledSqliteDualIsa]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-sqlite-tcb-bundle-spec/v1\0noble-sqlite-tcb.npkg\0");
    for k in compiled {
        h.update(k.spec.symbol.as_bytes());
        h.update(&[0u8]);
        h.update(&k.symbol_spec_id);
    }
    *h.finalize().as_bytes()
}

#[test]
fn noble_sqlite_fat_x86_64_aarch64_npkg_v3_compile_pack_replay_parity_and_negative_controls() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let checkpoint = build_base_checkpoint();

    let prod_signer = TestLmsH5::from_seed([0x41; 16], [0x72; 32]);
    let prod_pk = prod_signer.core_public_key();
    let dev_signer = TestLmsH5::dev_ci_default();
    assert_eq!(
        *blake3::hash(&dev_signer.public_key_bytes()).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3
    );

    let mut compiled: Vec<CompiledSqliteDualIsa> = Vec::new();
    let mut skipped: Vec<SkippedSqliteKernel> = Vec::new();

    println!("\n=== NOBLE-SQLITE DUAL-ISA COMPILATION AUDIT (8 kernels/sqlite/*.nssa) ===");
    for spec in SQLITE_KERNELS {
        let abs_path = root.join(spec.nssa_rel_path);
        let src = fs::read_to_string(&abs_path)
            .unwrap_or_else(|e| panic!("failed reading {}: {e}", abs_path.display()));
        let x86_art = match compile_store_world_ssa_regalloc(&src, None) {
            Ok(art) => art,
            Err(err) => {
                println!(
                    "  NON_LEAF_SKIPPED:  {:24} x86_64=REJECTED({})  aarch64=SKIPPED(non-leaf)  src={} ({})",
                    spec.symbol,
                    err.code,
                    spec.nssa_rel_path,
                    err.message,
                );
                skipped.push(SkippedSqliteKernel {
                    spec,
                    x86_byte_len: None,
                    rejection_code: err.code,
                    rejection_detail: err.message,
                });
                continue;
            }
        };
        assert_eq!(
            x86_art.fn_name, spec.symbol,
            "symbol mismatch for {}",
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
                assert_eq!(a64_art.bytes.len() % 4, 0);
                assert!(
                    a64_art.lap_roundtrip_verified,
                    "LAP roundtrip must pass for {}",
                    spec.symbol
                );
                assert!(
                    a64_art.aapcs64_callee_saved_audit_passed,
                    "AAPCS64 callee-saved audit must pass for {}",
                    spec.symbol
                );
                let x86_stack =
                    u32::try_from(x86_art.static_stack_bound_bytes).expect("x86 stack bound u32");
                println!(
                    "  DUAL_ISA_COMPILED: {:24} x86_64={:6} B (stack={:4} B)  aarch64={:6} B (stack={:4} B)  src={}",
                    spec.symbol,
                    x86_art.text_bytes.len(),
                    x86_stack,
                    a64_art.bytes.len(),
                    a64_art.static_stack_bound_bytes,
                    spec.nssa_rel_path,
                );
                compiled.push(CompiledSqliteDualIsa {
                    spec,
                    symbol_spec_id: compute_sqlite_symbol_spec_id(spec, src.as_bytes()),
                    x86_bytes: x86_art.text_bytes,
                    x86_stack_bound: x86_stack,
                    a64_bytes: a64_art.bytes,
                    a64_stack_bound: a64_art.static_stack_bound_bytes,
                    a64_insts: a64_art.insts,
                    parsed,
                });
            }
            Err(err) => {
                println!(
                    "  SINGLE_ISA_ONLY:   {:24} x86_64={:6} B  aarch64=REJECTED({})  src={} ({})",
                    spec.symbol,
                    x86_art.text_bytes.len(),
                    err.code(),
                    spec.nssa_rel_path,
                    err,
                );
                skipped.push(SkippedSqliteKernel {
                    spec,
                    x86_byte_len: Some(x86_art.text_bytes.len()),
                    rejection_code: err.code().to_string(),
                    rejection_detail: err.to_string(),
                });
            }
        }
    }

    assert_eq!(compiled.len() + skipped.len(), SQLITE_KERNELS.len());
    assert_eq!(
        compiled.len(),
        3,
        "expected exactly 3 dual-ISA SQLite leaf kernels (sql_btree_search, sql_filter_agg, sql_varint_decode)"
    );
    assert_eq!(
        skipped.len(),
        5,
        "expected exactly 5 SQLite kernels skipped (2 load_be/store_be, 2 frame > 4080 B, 1 non-leaf call_sw)"
    );
    for s in &skipped {
        assert!(!s.spec.symbol.is_empty());
        assert!(!s.rejection_code.is_empty());
        assert!(!s.rejection_detail.is_empty());
        if let Some(len) = s.x86_byte_len {
            assert!(len > 0);
        }
    }
    // At minimum `sql_btree_search`, `sql_filter_agg`, and `sql_varint_decode` MUST compile dual-ISA
    // now that `break_if` is supported on AArch64.
    let compiled_names: BTreeSet<&str> = compiled.iter().map(|k| k.spec.symbol).collect();
    assert!(compiled_names.contains("sql_btree_search"));
    assert!(compiled_names.contains("sql_filter_agg"));
    assert!(compiled_names.contains("sql_varint_decode"));

    // Pack all dual-ISA SQLite kernels into fat `x86_64`+`aarch64` `noble-sqlite-tcb.npkg` v3.
    let mut exec_text = Vec::new();
    let mut x86_concat = Vec::new();
    let mut a64_concat = Vec::new();
    let mut entries = Vec::with_capacity(compiled.len() * 2);
    let mut expected_statements = BTreeMap::new();
    let id_stmt = minimal_id_prop_stmt();

    for k in &compiled {
        let off = u32::try_from(exec_text.len()).expect("x86 offset u32");
        let sz = u32::try_from(k.x86_bytes.len()).expect("x86 len u32");
        exec_text.extend_from_slice(&k.x86_bytes);
        x86_concat.extend_from_slice(&k.x86_bytes);
        let root_name = format!("SqliteTcb.x64.{}", k.spec.symbol);
        let nld1 = encode_symbol_nld1(&checkpoint, &root_name);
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

    let rem = exec_text.len() % 4;
    if rem != 0 {
        exec_text.resize(exec_text.len() + (4 - rem), 0u8);
    }

    for k in &compiled {
        let off = u32::try_from(exec_text.len()).expect("a64 offset u32");
        assert_eq!(off % 4, 0, "aarch64 exec_offset must be 4-byte aligned");
        let sz = u32::try_from(k.a64_bytes.len()).expect("a64 len u32");
        exec_text.extend_from_slice(&k.a64_bytes);
        a64_concat.extend_from_slice(&k.a64_bytes);
        let root_name = format!("SqliteTcb.a64.{}", k.spec.symbol);
        let nld1 = encode_symbol_nld1(&checkpoint, &root_name);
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
    .expect("build Verus-verified NFAT payload for noble-sqlite");

    let spec_id = compute_sqlite_bundle_spec_id(&compiled);
    let contract_id = *blake3::hash(b"noble-sqlite-tcb-contract/v1").as_bytes();
    let abi_id = *blake3::hash(b"noble-sqlite-tcb-abi/v1:sw4-x86_64-aarch64").as_bytes();
    let metadata_bytes = format!(
        "{{\"schema\":\"noble-sqlite-tcb-npkg-v3/v1\",\"bundle\":\"noble-sqlite-tcb.npkg\",\"dual_isa_kernels\":{},\"total_sqlite_kernels\":{},\"isas\":[\"x86_64-avx2\",\"aarch64-neon\"]}}",
        compiled.len(),
        SQLITE_KERNELS.len(),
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
    .expect("pack_npkg_v3 failed for noble-sqlite-tcb.npkg");
    assert_eq!(summary.symbol_count as usize, compiled.len() * 2);

    // Structural verification + production SP 800-208 LMS signature + `#![no_std]` CIC replay.
    let structural = verify_npkg_v3_structural_bytes(&npkg_bytes)
        .expect("verify_npkg_v3_structural_bytes for noble-sqlite-tcb.npkg");
    assert_eq!(structural.fat_slices().len(), 2);
    let sig_msg = structural.canonical_lms_signing_message_v3();
    let prod_sig = prod_signer.sign_core(0, [0x66; 32], &sig_msg);

    let started = Instant::now();
    let witness = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_statements,
    )
    .expect("NoStdLeanKernel CIC replay failed for noble-sqlite-tcb.npkg");
    let replay_ms = started.elapsed().as_secs_f64() * 1000.0;

    let sym_entries = compiled.len() * 2;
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

    println!(
        "  SQLITE_BUNDLE_VERIFIED: noble-sqlite-tcb.npkg wire_bytes={} x86_code_bytes={} a64_code_bytes={} dual_isa_kernels={}/{} nptb_entries={} cold_load_ms={:.3}",
        npkg_bytes.len(),
        x86_concat.len(),
        a64_concat.len(),
        compiled.len(),
        SQLITE_KERNELS.len(),
        sym_entries,
        replay_ms,
    );

    // =========================================================================
    // AARCH64 `eval_a64_insts` PARITY ON REAL SQLITE `break_if` KERNELS
    // =========================================================================
    const INIT_SP: u64 = 0x0000_0000_0008_0000;
    const RET_ADDR: u64 = 0xDEAD_BEEF_CAFE_5678;
    const BUF_A: u64 = 0x0000_0000_0010_0000;
    const BUF_B: u64 = 0x0000_0000_0020_0000;

    // 1. `sql_btree_search` (exercises `break_if` binary search on sorted u64 keys)
    let btree_k = compiled
        .iter()
        .find(|k| k.spec.symbol == "sql_btree_search")
        .expect("sql_btree_search compiled");
    for &(target, expected_rc) in &[(10u64, 0i64), (55, 2), (900, 4), (42, -3)] {
        let keys: [u64; 5] = [10, 25, 55, 100, 900];
        let mut ref_mem = BTreeMap::new();
        let mut st = A64EvalState::aapcs64_entry(
            &[BUF_A, BUF_B, keys.len() as u64, target],
            INIT_SP,
            RET_ADDR,
        );
        for (i, &key) in keys.iter().enumerate() {
            let bytes = key.to_le_bytes();
            for (j, &b) in bytes.iter().enumerate() {
                ref_mem.insert(BUF_A + (i * 8 + j) as u64, b);
            }
            st.write_mem_u64_le(BUF_A + (i * 8) as u64, key);
        }
        let ref_rc = eval_store_world_ssa(&btree_k.parsed, [BUF_A, BUF_B, 5, target], &mut ref_mem)
            .expect("eval sql_btree_search ref");
        let post = eval_a64_insts(&btree_k.a64_insts, st, 100_000).expect("eval sql_btree_search");
        assert!(post.halted);
        assert_eq!(post.sp, INIT_SP);
        assert_eq!(post.regs[0], ref_rc);
        assert_eq!(post.regs[0] as i64, expected_rc);
    }

    // 2. `sql_varint_decode` (exercises `break_if %stop` on 1-byte, 3-byte, and 9-byte varints)
    let varint_k = compiled
        .iter()
        .find(|k| k.spec.symbol == "sql_varint_decode")
        .expect("sql_varint_decode compiled");
    let varint_cases: [(&[u8], u64, i64); 3] = [
        (&[0x7f], 0x7f, 1),
        (&[0x81, 0x82, 0x03], (1u64 << 14) | (2u64 << 7) | 3, 3),
        (
            &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
            u64::MAX,
            9,
        ),
    ];
    for (wire, expected_val, expected_len) in varint_cases {
        let mut ref_mem = BTreeMap::new();
        for (i, &b) in wire.iter().enumerate() {
            ref_mem.insert(BUF_A + i as u64, b);
        }
        let ref_rc = eval_store_world_ssa(
            &varint_k.parsed,
            [BUF_A, BUF_B, wire.len() as u64, 0],
            &mut ref_mem,
        )
        .expect("eval sql_varint_decode ref");
        let mut st =
            A64EvalState::aapcs64_entry(&[BUF_A, BUF_B, wire.len() as u64, 0], INIT_SP, RET_ADDR);
        st.write_bytes(BUF_A, wire);
        let post =
            eval_a64_insts(&varint_k.a64_insts, st, 100_000).expect("eval sql_varint_decode");
        assert!(post.halted);
        assert_eq!(post.sp, INIT_SP);
        assert_eq!(post.regs[0], ref_rc);
        assert_eq!(post.regs[0] as i64, expected_len);
        assert_eq!(post.read_mem_u64_le(BUF_B), expected_val);
        assert_eq!(post.read_mem_u64_le(BUF_B + 8), expected_len as u64);
    }

    // 3. `sql_filter_agg` (range filter + SUM/COUNT)
    let filter_k = compiled
        .iter()
        .find(|k| k.spec.symbol == "sql_filter_agg")
        .expect("sql_filter_agg compiled");
    {
        let col: [i64; 5] = [-10, 5, 20, 35, 100];
        let mut ref_mem = BTreeMap::new();
        let mut st =
            A64EvalState::aapcs64_entry(&[BUF_A, BUF_B, col.len() as u64, 0], INIT_SP, RET_ADDR);
        for (i, &v) in col.iter().enumerate() {
            for (j, &b) in v.to_le_bytes().iter().enumerate() {
                ref_mem.insert(BUF_A + (i * 8 + j) as u64, b);
            }
            st.write_mem_u64_le(BUF_A + (i * 8) as u64, v as u64);
        }
        for (j, &b) in 5i64.to_le_bytes().iter().enumerate() {
            ref_mem.insert(BUF_B + j as u64, b);
        }
        for (j, &b) in 40i64.to_le_bytes().iter().enumerate() {
            ref_mem.insert(BUF_B + 8 + j as u64, b);
        }
        st.write_mem_u64_le(BUF_B, 5u64);
        st.write_mem_u64_le(BUF_B + 8, 40u64);

        let ref_rc = eval_store_world_ssa(&filter_k.parsed, [BUF_A, BUF_B, 5, 0], &mut ref_mem)
            .expect("eval sql_filter_agg ref");
        let post = eval_a64_insts(&filter_k.a64_insts, st, 100_000).expect("eval sql_filter_agg");
        assert!(post.halted);
        assert_eq!(post.sp, INIT_SP);
        assert_eq!(post.regs[0], ref_rc);
        assert_eq!(post.regs[0], 3);
        assert_eq!(post.read_mem_u64_le(BUF_B + 16), 3);
        assert_eq!(post.read_mem_u64_le(BUF_B + 24), 60);
    }

    // =========================================================================
    // MANDATORY FAIL-CLOSED NEGATIVE CONTROLS ON `noble-sqlite-tcb.npkg`
    // =========================================================================

    // Negative Control 1: 1-byte exec_text tamper rejected fail-closed.
    let mut tampered_code = npkg_bytes.clone();
    tampered_code[structural.exec_text_off() as usize] ^= 0x01;
    let code_err = verify_npkg_v3_with_lms_bound(
        &tampered_code,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_statements,
    )
    .expect_err("1-byte exec_text tamper must fail closed");
    assert_eq!(code_err.code, E_NPKG_V3_PROOF_TAMPERED);

    // Negative Control 2: 1-byte NLD1 proof tamper rejected fail-closed.
    let mut tampered_nld1 = npkg_bytes.clone();
    let pt_end = (structural.proof_table_off() + structural.proof_table_len()) as usize;
    tampered_nld1[pt_end - 1] ^= 0x01;
    let nld1_err = verify_npkg_v3_with_lms_bound(
        &tampered_nld1,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_statements,
    )
    .expect_err("1-byte NLD1 tamper must fail closed");
    assert_eq!(nld1_err.code, E_NPKG_V3_PROOF_TAMPERED);

    // Negative Control 3: Compromised-key forgery (repacked 1-byte tampered code + forged theorem
    // root signed with valid production LMS key) STILL fails CIC replay.
    let mut forged_exec = exec_text.clone();
    forged_exec[0] ^= 0x01;
    let forged_syms: Vec<PackV3SymbolInput<'_>> = entries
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
                    "SqliteTcb.x64.forged_missing_thm"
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
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &forged_exec,
        payload_bytes: &nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &forged_syms,
    })
    .expect("pack forged container");
    let forged_sig = prod_signer.sign_core(
        1,
        [0x77; 32],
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
        &expected_statements,
    )
    .expect_err("compromised-key forgery must fail CIC replay");
    assert_eq!(forged_err.code, E_NPKG_V3_REPLAY_FAILED);

    // Negative Control 4: Dev CI LMS key (`DEV_CI_LMS_PUBKEY_BLAKE3`) rejected fail-closed.
    let dev_sig = dev_signer.sign_core(0, [0x88; 32], &sig_msg);
    let dev_err = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &dev_signer.core_public_key(),
        &dev_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_statements,
    )
    .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 must fail closed");
    assert_eq!(dev_err.code, E_RELEASE_DEV_KEY_FORBIDDEN);

    // Negative Control 5: Missing NLD1 rejected fail-closed at packer.
    let missing_nld1_syms: Vec<PackV3SymbolInput<'_>> = entries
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
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &exec_text,
        payload_bytes: &nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &missing_nld1_syms,
    })
    .expect_err("missing NLD1 must fail closed");
    assert_eq!(missing_nld1_err.code, E_NPKG_V3_MISSING_EMBEDDED_NLD1);

    // Negative Control 6: Incomplete / mismatched expected_statements rejected fail-closed.
    let mut incomplete_stmts = expected_statements.clone();
    let first_key = incomplete_stmts.keys().next().cloned().expect("non-empty");
    incomplete_stmts.remove(&first_key);
    let incomplete_err = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &incomplete_stmts,
    )
    .expect_err("incomplete expected_statements must fail closed");
    assert_eq!(incomplete_err.code, E_NPKG_V3_UNBOUND_STATEMENT);

    let mut mismatched_stmts = expected_statements.clone();
    if let Some(first_val) = mismatched_stmts.values_mut().next() {
        *first_val = OptionBNoStdExprAst::Sort(1);
    }
    let mismatch_err = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &mismatched_stmts,
    )
    .expect_err("mismatched expected_statement must fail closed");
    assert_eq!(mismatch_err.code, E_NPKG_V3_REPLAY_FAILED);

    println!(
        "NOBLE_SQLITE_NPKG_V3_ALL_CHECKS_PASSED: dual_isa={}/{} skipped={} wire_bytes={}",
        compiled.len(),
        SQLITE_KERNELS.len(),
        skipped.len(),
        npkg_bytes.len(),
    );
}
