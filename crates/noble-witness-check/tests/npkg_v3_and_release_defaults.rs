//! End-to-End Integration & Benchmark Suite for `.npkg` v3 Mandatory Embedded `NLD1` Replay,
//! Default `spec_verified` Release Bundles, Dev-Key Firewall, and Verus-Verified `EM_RISCV = 243`
//! (`r[NPKGV3-WIRE-01]`, `r[NPKGV3-LOADER-01]`, `r[NPKGV3-PACK-01]`, `r[RELDEF-BUNDLE-01]`,
//! `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`, `r[RV64-NPKG-01]`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use noble_pcc::pqc_lms::LmsPublicKey as PccLmsPublicKey;
use noble_pcc_elf_core::elf64_loader::{
    parse_elf64_header_for_isa, validate_isa_code_slice, TargetIsa, ELF64_EHDR_SIZE,
    ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_RISCV, EM_X86_64, ET_DYN, EV_CURRENT,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes,
    NpkgV3Auth,
    NpkgV3ReplayPolicy,
    ReleaseKeyCustodyProfile,
    DEV_CI_LMS_PUBKEY_BLAKE3,
    E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1,
    E_NPKG_V3_PROOF_TAMPERED,
    E_NPKG_V3_REPLAY_FAILED,
    E_RELEASE_DEV_KEY_FORBIDDEN,
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::{
    checkpoint_base_env,
    encode_hex,
    BaseCheckpointRoots,
    BaseEnvCheckpoint,
    KernelCheckLimits,
    LmsPublicKey,
    LmsSignature,
    NpkgCoreIsaProfile,
    NpkgElfKind,
    NpkgFatLayoutMode,
    OptionBNoStdExprAst,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_code_bind_fixture::{CodeBindFixture, A64_ZERO_RET, A64_ROOT, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_witness_check::npkg_v3::{
    check_pcc_lms_key_for_release, validate_safe_nld1_path_component, verify_npkg_v3_with_lms,
    verify_npkg_v3_with_lms_bound, verify_npkg_v3_with_lms_code_bound,
    verify_npkg_v3_with_nostd_replay, NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
    NPKG_REPLAYED_UNBOUND_STATUS, NPKG_SPEC_VERIFIED_STATUS,
};

// Minimal self-contained SP 800-208 H5 (`LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8`) test signer
// matching `noble_pcc::pqc_lms` so integration tests sign real production & dev-CI keys.
const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;
const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;
const LMOTS_P: usize = 34;
const LMS_MAX_LEAVES: u32 = 32;
const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

fn shake256_32(input: &[u8]) -> [u8; 32] {
    // Pure Keccak-f[1600] SHAKE256(32 bytes) matching RFC 8554 / SP 800-208.
    const RC: [u64; 24] = [
        0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808a,
        0x8000_0000_8000_8000, 0x0000_0000_0000_808b, 0x0000_0000_8000_0001,
        0x8000_0000_8000_8081, 0x8000_0000_0000_8009, 0x0000_0000_0000_008a,
        0x0000_0000_0000_0088, 0x0000_0000_8000_8009, 0x0000_0000_8000_000a,
        0x0000_0000_8000_808b, 0x8000_0000_0000_008b, 0x8000_0000_0000_8089,
        0x8000_0000_0000_8003, 0x8000_0000_0000_8002, 0x8000_0000_0000_0080,
        0x0000_0000_0000_800a, 0x8000_0000_8000_000a, 0x8000_0000_8000_8081,
        0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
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
        Self { tree_i, seed, nodes }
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

    fn pcc_public_key(&self) -> PccLmsPublicKey {
        PccLmsPublicKey::from_bytes(&self.public_key_bytes()).expect("valid pcc LMS pk")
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

fn build_base_and_symbol_deltas(
    theorem_names: &[&str],
) -> (BaseEnvCheckpoint, Vec<(String, Vec<u8>)>) {
    let base_ndjson = minimal_base_ndjson();
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint base env");
    let base_decls: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();
    let mut out = Vec::with_capacity(theorem_names.len());
    for &thm in theorem_names {
        let parts: Vec<&str> = thm.split('.').collect();
        let mut full = String::from(base_ndjson);
        let mut prev_id = 0u32;
        let mut next_id = 10u32;
        for seg in parts {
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
        let nld1 = encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
            .expect("encode NLD1");
        out.push((thm.to_owned(), nld1));
    }
    (checkpoint, out)
}

fn make_mock_elf64_with_exec(e_machine: u16, entry: u64, exec_bytes: &[u8]) -> Vec<u8> {
    // Minimal well-formed W^X ELF64 ET_DYN carrier: 1 PF_R|PF_X PT_LOAD covering [entry..entry+exec_bytes.len())
    // and 1 non-executable PT_GNU_STACK.
    let exec_len = exec_bytes.len().max(1);
    let mut buf = vec![0u8; 0x1000 + exec_len];
    buf[0..4].copy_from_slice(&ELF_MAGIC);
    buf[4] = ELFCLASS64;
    buf[5] = ELFDATA2LSB;
    buf[6] = EV_CURRENT;
    buf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
    buf[24..32].copy_from_slice(&entry.to_le_bytes());
    buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes()); // e_phoff = 64
    buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

    // phdr[0]: PT_LOAD (PF_R | PF_X = 5), p_offset = 0x1000, p_vaddr = entry, filesz = memsz = exec_len
    let p0 = ELF64_EHDR_SIZE;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p0 + 4..p0 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[p0 + 8..p0 + 16].copy_from_slice(&0x1000u64.to_le_bytes()); // p_offset
    buf[p0 + 16..p0 + 24].copy_from_slice(&entry.to_le_bytes()); // p_vaddr
    buf[p0 + 24..p0 + 32].copy_from_slice(&entry.to_le_bytes()); // p_paddr
    buf[p0 + 32..p0 + 40].copy_from_slice(&(exec_len as u64).to_le_bytes()); // p_filesz
    buf[p0 + 40..p0 + 48].copy_from_slice(&(exec_len as u64).to_le_bytes()); // p_memsz
    buf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes()); // p_align

    // phdr[1]: PT_GNU_STACK (PF_R | PF_W = 6, non-executable)
    let p1 = ELF64_EHDR_SIZE + usize::from(ELF64_PHENTSIZE);
    buf[p1..p1 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes()); // PT_GNU_STACK
    buf[p1 + 4..p1 + 8].copy_from_slice(&6u32.to_le_bytes()); // PF_R | PF_W

    buf[0x1000..0x1000 + exec_bytes.len()].copy_from_slice(exec_bytes);
    buf
}

fn make_mock_elf64(e_machine: u16, entry: u64) -> Vec<u8> {
    make_mock_elf64_with_exec(e_machine, entry, &[0u8; 0x1000])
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

fn temp_test_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("noble-w6-{tag}-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("mkdir temp dir");
    dir
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

#[test]
fn npkg_v3_14_symbol_cold_load_benchmark_and_full_clean_room_negative_controls() {
    let sym_names: [&str; 14] = [
        "noble_blake3_compress",
        "noble_chacha20_block",
        "noble_poly1305_mac",
        "noble_sha256_compress",
        "noble_sha512_compress",
        "noble_keccak_f1600",
        "noble_aes128_enc",
        "noble_ghash_mul",
        "noble_x25519_scalarmult",
        "noble_ed25519_verify",
        "noble_mlkem_ntt",
        "noble_mlkem_invntt",
        "noble_hkdf_expand",
        "noble_hmac_sha256",
    ];
    let roots: Vec<String> = sym_names
        .iter()
        .map(|s| format!("NobleCrypto.{s}_spec_verified"))
        .collect();
    let root_refs: Vec<&str> = roots.iter().map(String::as_str).collect();
    let (checkpoint, deltas) = build_base_and_symbol_deltas(&root_refs);

    let mut exec_text = Vec::with_capacity(14 * 16);
    for i in 0..14u8 {
        let mut block = [0x90u8; 16];
        block[0] = 0xb8;
        block[1] = i;
        block[15] = 0xc3;
        exec_text.extend_from_slice(&block);
    }
    let payload = make_mock_elf64_with_exec(EM_X86_64, 0x1000, &exec_text);
    let spec_id = *blake3::hash(b"noble-crypto-v3-spec").as_bytes();
    let contract_id = *blake3::hash(b"noble-crypto-v3-contract").as_bytes();
    let abi_id = *blake3::hash(b"noble-crypto-v3-abi").as_bytes();
    let meta = br#"{"schema":"npkg-v3-metadata/v1","package":"libnoble_crypto","symbols":14}"#;

    let build_syms: Vec<NpkgV3BuildSymbol<'_>> = sym_names
        .iter()
        .enumerate()
        .map(|(i, &name)| NpkgV3BuildSymbol {
            name,
            exec_offset: (i as u32) * 16,
            size_bytes: 16,
            stack_bound_bytes: 64,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: *blake3::hash(name.as_bytes()).as_bytes(),
            target_root: deltas[i].0.as_str(),
            nld1_bytes: deltas[i].1.as_slice(),
        })
        .collect();

    let npkg_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &build_syms,
    })
    .expect("build 14-symbol .npkg v3");

    let prod_signer = TestLmsH5::from_seed([0x41; 16], [0x52; 32]);
    let prod_pk = prod_signer.core_public_key();
    let structural = verify_npkg_v3_structural_bytes(&npkg_v3).expect("structural v3");
    let sig_msg = structural.canonical_lms_signing_message_v3();
    let prod_sig = prod_signer.sign_core(0, [0x77; 32], &sig_msg);

    // 0. Unbound replay (`verify_npkg_v3_with_lms`, `expected_statements: None`) MUST NEVER
    //    mint `admitted = true` or `spec_verified = true` (P0-1)!
    let unbound_witness = verify_npkg_v3_with_lms(
        &npkg_v3,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
    )
    .expect("unbound replay completes structurally");
    assert_eq!(unbound_witness.status(), NPKG_REPLAYED_UNBOUND_STATUS);
    assert!(!unbound_witness.statement_bound());
    assert!(!unbound_witness.admitted());
    assert!(!unbound_witness.verified());
    assert!(!unbound_witness.spec_verified());
    assert!(!unbound_witness.independent_kernel_verified());
    assert_eq!(unbound_witness.verified_symbol_count(), 0);
    assert_eq!(unbound_witness.replayed_symbol_count(), 14);

    // 1. Cold-load + full 14-symbol statement-bound `#![no_std]` NoStdLeanKernel CIC replay.
    //    `∀ P, P → P` matches the statement but says nothing about the symbols' bytes, so the
    //    witness is replayed and statement-bound but never spec_verified or admitted (audit C2).
    let mut expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let id_stmt = minimal_id_prop_stmt();
    for &name in &sym_names {
        expected_stmts.insert(
            (NpkgCoreIsaProfile::X86_64Avx2.as_str().to_owned(), name.to_owned()),
            id_stmt.clone(),
        );
    }
    let started = Instant::now();
    let witness = verify_npkg_v3_with_lms_bound(
        &npkg_v3,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_stmts,
    )
    .expect("14-symbol statement-bound .npkg v3 must replay cleanly");
    let total_ms = started.elapsed().as_secs_f64() * 1000.0;
    let per_sym_ms = total_ms / 14.0;
    println!(
        "BENCHMARK_NPKG_V3_14_SYMBOLS: total_ms={total_ms:.3} mean_per_symbol_ms={per_sym_ms:.3} wire_bytes={}",
        npkg_v3.len()
    );
    assert_eq!(witness.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    assert!(witness.statement_bound());
    assert!(witness.authenticated());
    assert!(!witness.code_bound());
    assert!(!witness.admitted());
    assert!(!witness.verified());
    assert!(!witness.spec_verified());
    assert!(witness.live_replayed());
    // Single-kernel NoStdLeanKernel replay is NOT triple-kernel verified (P1-4).
    assert!(!witness.independent_kernel_verified());
    assert_eq!(witness.exported_symbol_count(), 14);
    assert_eq!(witness.replayed_symbol_count(), 14);
    assert_eq!(witness.verified_symbol_count(), 0);
    if !cfg!(debug_assertions) {
        assert!(
            total_ms < 25.0,
            "14-symbol cold-load replay exceeded 25 ms SLA: {total_ms:.3} ms"
        );
        assert!(
            per_sym_ms < 5.0,
            "per-symbol replay exceeded 5 ms SLA: {per_sym_ms:.3} ms"
        );
    }

    // 2. Compromised-key forgery negative test: REAL trusted production LMS key signs a forged
    //    .npkg v3 whose embedded proof points to a non-existent theorem -> MUST FAIL CLOSED!
    let mut forged_syms = build_syms.clone();
    forged_syms[7].target_root = "NobleCrypto.forged_missing_thm";
    let forged_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &forged_syms,
    })
    .expect("forged packs structurally");
    let forged_sig = prod_signer.sign_core(
        1,
        [0x88; 32],
        &verify_npkg_v3_structural_bytes(&forged_npkg)
            .unwrap()
            .canonical_lms_signing_message_v3(),
    );
    let forged_err = verify_npkg_v3_with_lms(
        &forged_npkg,
        &prod_pk,
        &forged_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
    )
    .expect_err("compromised-key forgery MUST fail CIC replay");
    assert_eq!(forged_err.code, E_NPKG_V3_REPLAY_FAILED);

    // 3. 1-bit `.npkg` executable code tamper MUST fail closed
    let mut tampered_exec = npkg_v3.clone();
    tampered_exec[structural.exec_text_off() as usize] ^= 0x01;
    let exec_err = verify_npkg_v3_with_lms(
        &tampered_exec,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
    )
    .expect_err("1-bit exec_text tamper MUST fail closed");
    assert_eq!(exec_err.code, E_NPKG_V3_PROOF_TAMPERED);

    // 4. 1-bit `.nld1` / embedded proof_table tamper MUST fail closed
    let mut tampered_nld1 = npkg_v3.clone();
    let pt_end = (structural.proof_table_off() + structural.proof_table_len()) as usize;
    tampered_nld1[pt_end - 1] ^= 0x01;
    let nld1_err = verify_npkg_v3_with_lms(
        &tampered_nld1,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
    )
    .expect_err("1-bit embedded NLD1 tamper MUST fail closed");
    assert_eq!(nld1_err.code, E_NPKG_V3_PROOF_TAMPERED);

    // 5. Missing-symbol embedded NLD1 refused at producer (`E_NPKG_V3_MISSING_EMBEDDED_NLD1`)
    let mut missing_syms = build_syms.clone();
    missing_syms[13].nld1_bytes = &[];
    let missing_err = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &missing_syms,
    })
    .expect_err("missing NLD1 must fail producer");
    assert_eq!(missing_err.code, E_NPKG_V3_MISSING_EMBEDDED_NLD1);

    // 6. Dev CI LMS key (`DEV_CI_LMS_PUBKEY_BLAKE3`) refused fail-closed (`E_RELEASE_DEV_KEY_FORBIDDEN`)
    let dev_signer = TestLmsH5::dev_ci_default();
    assert_eq!(
        *blake3::hash(&dev_signer.public_key_bytes()).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3
    );
    let dev_pcc_err = check_pcc_lms_key_for_release(
        &dev_signer.pcc_public_key(),
        ReleaseKeyCustodyProfile::ProductionRelease,
    )
    .expect_err("dev CI key must be rejected by PCC firewall");
    assert_eq!(dev_pcc_err.code, E_RELEASE_DEV_KEY_FORBIDDEN);

    let dev_sig = dev_signer.sign_core(0, [0x99; 32], &sig_msg);
    let dev_err = verify_npkg_v3_with_lms(
        &npkg_v3,
        &dev_signer.core_public_key(),
        &dev_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
    )
    .expect_err("dev CI key must be rejected in ProductionRelease custody");
    assert_eq!(dev_err.code, E_RELEASE_DEV_KEY_FORBIDDEN);

    // 7. Legacy v1 & v2 containers refused fail-closed (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`)
    for fixture in ["v1_single_isa.npkg", "v2_fat_multi_isa.npkg"] {
        let bytes = fs::read(repo_root().join("tests/npkg-conformance-v1/fixtures").join(fixture))
            .expect("read legacy fixture");
        let leg_err = verify_npkg_v3_with_lms(
            &bytes,
            &prod_pk,
            &prod_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &checkpoint,
        )
        .expect_err("legacy v1/v2 must fail in v3 path");
        assert_eq!(leg_err.code, E_NPKG_LEGACY_UNREPLAYED_RETIRED, "{fixture}");
    }

    // 8. CLI `--release` default unreplayed refusal (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`)
    //    AND `--strict-v3` legacy refusal via the real compiled `noble-witness-check` binary!
    let bin = env!("CARGO_BIN_EXE_noble-witness-check");
    let v1_fixture = repo_root().join("tests/npkg-conformance-v1/fixtures/v1_single_isa.npkg");
    let tmp = temp_test_dir("cli-defaults");
    let dev_pk_json = tmp.join("dev-ci-pubkey.json");
    let raw_dev_pk = dev_signer.public_key_bytes();
    let dev_pk_hex: String = raw_dev_pk.iter().map(|b| format!("{b:02x}")).collect();
    fs::write(
        &dev_pk_json,
        format!("{{\"pubkey_hex\":\"{dev_pk_hex}\",\"algorithm\":\"LMS_SHAKE_M32_H5\"}}"),
    )
    .expect("write dev pk json");

    let prod_pk_json = tmp.join("prod-pubkey.json");
    let raw_prod_pk = prod_signer.public_key_bytes();
    let prod_pk_hex: String = raw_prod_pk.iter().map(|b| format!("{b:02x}")).collect();
    fs::write(
        &prod_pk_json,
        format!("{{\"pubkey_hex\":\"{prod_pk_hex}\",\"algorithm\":\"LMS_SHAKE_M32_H5\"}}"),
    )
    .expect("write prod pk json");

    // 8a. CLI `--release` with dev CI key MUST reject with E_RELEASE_DEV_KEY_FORBIDDEN
    let cli_devkey = Command::new(bin)
        .args([
            "verify-npkg",
            "--release",
            "--npkg",
            v1_fixture.to_str().unwrap(),
            "--pubkey-json",
            dev_pk_json.to_str().unwrap(),
        ])
        .output()
        .expect("run noble-witness-check --release with dev key");
    assert!(!cli_devkey.status.success());
    let combined_dev = format!(
        "{}{}",
        String::from_utf8_lossy(&cli_devkey.stdout),
        String::from_utf8_lossy(&cli_devkey.stderr)
    );
    assert!(
        combined_dev.contains(E_RELEASE_DEV_KEY_FORBIDDEN),
        "expected {E_RELEASE_DEV_KEY_FORBIDDEN}, got: {combined_dev}"
    );

    // 8b. CLI `--release` with prod key and NO proof replay MUST reject with E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT
    let cli_unreplayed = Command::new(bin)
        .args([
            "verify-npkg",
            "--release",
            "--npkg",
            v1_fixture.to_str().unwrap(),
            "--pubkey-json",
            prod_pk_json.to_str().unwrap(),
        ])
        .output()
        .expect("run noble-witness-check --release without proofs");
    assert!(
        !cli_unreplayed.status.success(),
        "--release without proof replay must exit non-zero"
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&cli_unreplayed.stdout),
        String::from_utf8_lossy(&cli_unreplayed.stderr)
    );
    assert!(
        combined.contains(E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT),
        "expected {E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT}, got: {combined}"
    );

    // 8c. CLI `--strict-v3` on legacy v1 MUST reject with E_NPKG_LEGACY_UNREPLAYED_RETIRED
    let cli_strict_v3 = Command::new(bin)
        .args([
            "verify-npkg",
            "--strict-v3",
            "--npkg",
            v1_fixture.to_str().unwrap(),
            "--pubkey-json",
            prod_pk_json.to_str().unwrap(),
        ])
        .output()
        .expect("run noble-witness-check --strict-v3 on v1");
    assert!(!cli_strict_v3.status.success());
    let combined_v3 = format!(
        "{}{}",
        String::from_utf8_lossy(&cli_strict_v3.stdout),
        String::from_utf8_lossy(&cli_strict_v3.stderr)
    );
    assert!(
        combined_v3.contains(E_NPKG_LEGACY_UNREPLAYED_RETIRED),
        "expected {E_NPKG_LEGACY_UNREPLAYED_RETIRED}, got: {combined_v3}"
    );

    // 8d. P0-2 CLI `.npkg` v3 auth enforcement: wrong LMS key, missing approval, wrong --target-isa,
    //     and PinnedSpecPolicy mismatch MUST ALL fail closed!
    let base_ndjson_file = tmp.join("base.ndjson");
    fs::write(&base_ndjson_file, minimal_base_ndjson()).expect("write base.ndjson");
    let v3_unsigned_path = tmp.join("unsigned.v3.npkg");
    fs::write(&v3_unsigned_path, &npkg_v3).expect("write unsigned v3");

    // Empty approval section with --pubkey-json MUST fail closed (never drop req.auth!)
    let cli_v3_missing_sig = Command::new(bin)
        .args([
            "verify-npkg",
            "--release",
            "--npkg",
            v3_unsigned_path.to_str().unwrap(),
            "--pubkey-json",
            prod_pk_json.to_str().unwrap(),
            "--base-ndjson",
            base_ndjson_file.to_str().unwrap(),
        ])
        .output()
        .expect("run verify-npkg on unsigned v3");
    assert!(!cli_v3_missing_sig.status.success());

    // Build signed v3 with embedded LMS signature in `approval_slice`:
    // Wait: approval_slice is NOT covered by canonical_lms_signing_message_v3? Let's verify:
    // header_blake3 covers approval_blake3, so we sign the exact container whose approval_slice holds
    // the signature? No: canonical_lms_signing_message_v3 binds spec/contract/abi/artifact/exec/proof_table
    // (NOT approval_blake3!), so embedding `sig.to_bytes()` in `approval_bytes` preserves the exact
    // canonical_lms_signing_message_v3!
    let signed_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &prod_sig.to_bytes(),
        symbols: &build_syms,
    })
    .expect("build signed v3 with embedded approval");
    let v3_signed_path = tmp.join("signed.v3.npkg");
    fs::write(&v3_signed_path, &signed_v3).expect("write signed v3");

    // Wrong LMS key MUST fail closed on signed v3!
    let other_signer = TestLmsH5::from_seed([0x91; 16], [0x92; 32]);
    let other_pk_hex: String = other_signer
        .public_key_bytes()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let other_pk_json = tmp.join("other-pubkey.json");
    fs::write(
        &other_pk_json,
        format!("{{\"pubkey_hex\":\"{other_pk_hex}\",\"algorithm\":\"LMS_SHAKE_M32_H5\"}}"),
    )
    .expect("write other pk json");
    let cli_v3_wrong_pk = Command::new(bin)
        .args([
            "verify-npkg",
            "--release",
            "--npkg",
            v3_signed_path.to_str().unwrap(),
            "--pubkey-json",
            other_pk_json.to_str().unwrap(),
            "--base-ndjson",
            base_ndjson_file.to_str().unwrap(),
        ])
        .output()
        .expect("run verify-npkg with wrong key on v3");
    assert!(!cli_v3_wrong_pk.status.success());

    // Wrong --target-isa MUST fail closed on signed v3!
    let cli_v3_wrong_isa = Command::new(bin)
        .args([
            "verify-npkg",
            "--release",
            "--npkg",
            v3_signed_path.to_str().unwrap(),
            "--pubkey-json",
            prod_pk_json.to_str().unwrap(),
            "--base-ndjson",
            base_ndjson_file.to_str().unwrap(),
            "--target-isa",
            "aarch64-neon",
        ])
        .output()
        .expect("run verify-npkg with wrong target-isa on v3");
    assert!(!cli_v3_wrong_isa.status.success());

    // Valid signed v3 with matching prod LMS key + --target-isa succeeds AND honestly reports
    // `admitted: false` (since CLI does not supply consumer-owned `expected_statements`).
    let cli_v3_ok = Command::new(bin)
        .args([
            "verify-npkg",
            "--release",
            "--npkg",
            v3_signed_path.to_str().unwrap(),
            "--pubkey-json",
            prod_pk_json.to_str().unwrap(),
            "--base-ndjson",
            base_ndjson_file.to_str().unwrap(),
            "--target-isa",
            "x86_64-avx2",
        ])
        .output()
        .expect("run verify-npkg on signed v3");
    assert!(
        cli_v3_ok.status.success(),
        "valid signed v3 CLI failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cli_v3_ok.stdout),
        String::from_utf8_lossy(&cli_v3_ok.stderr)
    );
    let cli_v3_stdout = String::from_utf8_lossy(&cli_v3_ok.stdout);
    assert!(cli_v3_stdout.contains("\"admitted\": false"));
    assert!(cli_v3_stdout.contains("\"auth_mode\": \"lms_pubkey\""));

    // N3: a consumer-pinned base closure must match the `--base-ndjson` checkpoint.
    let base_closure = checkpoint_base_env(
        minimal_base_ndjson().as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint minimal base")
    .closure_blake3();
    let run_with_pin = |pin_hex: &str| {
        Command::new(bin)
            .args([
                "verify-npkg",
                "--release",
                "--npkg",
                v3_signed_path.to_str().unwrap(),
                "--pubkey-json",
                prod_pk_json.to_str().unwrap(),
                "--base-ndjson",
                base_ndjson_file.to_str().unwrap(),
                "--base-closure-blake3",
                pin_hex,
                "--target-isa",
                "x86_64-avx2",
            ])
            .output()
            .expect("run verify-npkg with a base closure pin")
    };
    let pinned_ok = run_with_pin(&encode_hex(&base_closure));
    assert!(
        pinned_ok.status.success(),
        "matching base closure pin must pass: {}",
        String::from_utf8_lossy(&pinned_ok.stderr)
    );
    let mut wrong_closure = base_closure;
    wrong_closure[0] ^= 0x01;
    let pinned_bad = run_with_pin(&encode_hex(&wrong_closure));
    assert!(!pinned_bad.status.success());
    let pinned_bad_out = format!(
        "{}{}",
        String::from_utf8_lossy(&pinned_bad.stdout),
        String::from_utf8_lossy(&pinned_bad.stderr)
    );
    assert!(
        pinned_bad_out.contains(noble_witness_check::npkg_v3::E_NPKG_V3_BASE_CLOSURE_MISMATCH),
        "expected base closure mismatch, got: {pinned_bad_out}"
    );

    // P1-2 path-traversal component sanitizer MUST reject every traversal & control payload.
    for bad in ["", ".", "..", "../evil", "a/b", "a\\b", "foo..bar", "sym\0x", "bad name"] {
        let err = validate_safe_nld1_path_component(bad, "symbol name")
            .expect_err("unsafe path component must be rejected");
        assert_eq!(err.code, "E_WITNESS_INVALID_PATH_COMPONENT", "bad={bad:?}");
    }
    assert!(validate_safe_nld1_path_component("noble_add_u32", "symbol name").is_ok());
    assert!(validate_safe_nld1_path_component("x86_64-avx2", "symbol isa").is_ok());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn riscv64_em_riscv_243_verus_alignment_and_npkg_v3_slice_controls() {
    // 1. Verus-verified `EM_RISCV = 243` ELF64 header + 4-byte code slice alignment
    let rv_elf = make_mock_elf64(EM_RISCV, 0x1000);
    let parsed = parse_elf64_header_for_isa(&rv_elf, TargetIsa::Riscv64)
        .expect("Verus parse_elf64_header_for_isa must admit valid EM_RISCV=243");
    assert_eq!(parsed.e_type, ET_DYN);
    assert_eq!(parsed.e_entry, 0x1000);
    assert!(validate_isa_code_slice(TargetIsa::Riscv64, 0, 8, 16).is_ok());
    assert!(
        validate_isa_code_slice(TargetIsa::Riscv64, 2, 4, 16).is_err(),
        "2-byte misaligned riscv64 slice must be rejected by Verus"
    );
    let x86_elf = make_mock_elf64(EM_X86_64, 0x1000);
    assert!(
        parse_elf64_header_for_isa(&x86_elf, TargetIsa::Riscv64).is_err(),
        "EM_X86_64 masquerading as EM_RISCV must be rejected by Verus"
    );

    // 2. End-to-end RISC-V 64 `.npkg` v3 build & unconditional NLD1 replay
    let (checkpoint, deltas) = build_base_and_symbol_deltas(&["NobleRv64.add_spec"]);
    let rv_code = [0x13u8, 0x00, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00]; // nop; ret
    let rv_v3_elf = make_mock_elf64_with_exec(EM_RISCV, 0x1000, &rv_code);
    let syms = [NpkgV3BuildSymbol {
        name: "noble_rv64_add",
        exec_offset: 0,
        size_bytes: 8,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::Riscv64,
        spec_id: *blake3::hash(b"rv64-add-spec").as_bytes(),
        target_root: deltas[0].0.as_str(),
        nld1_bytes: deltas[0].1.as_slice(),
    }];
    let rv_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"rv64-add-spec").as_bytes(),
        contract_id: *blake3::hash(b"rv64-add-contract").as_bytes(),
        abi_id: *blake3::hash(b"rv64-add-abi").as_bytes(),
        metadata_bytes: br#"{"isa":"riscv64"}"#,
        exec_text_bytes: &rv_code,
        payload_bytes: &rv_v3_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("pack valid riscv64 .npkg v3");

    let mut rv_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    rv_stmts.insert(
        (
            NpkgCoreIsaProfile::Riscv64.as_str().to_owned(),
            "noble_rv64_add".to_owned(),
        ),
        minimal_id_prop_stmt(),
    );
    let witness = verify_npkg_v3_with_nostd_replay(
        &rv_v3,
        &NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        },
        &NpkgV3ReplayPolicy {
            symbol_bindings: None,
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(&rv_stmts),
            limits: KernelCheckLimits::default_nostd(),
        },
    )
    .expect("replay valid statement-bound riscv64 .npkg v3");
    // Keyless with no byte pin and a theorem that never mentions the bytes: replayed only.
    assert!(witness.statement_bound());
    assert!(!witness.authenticated());
    assert!(!witness.code_bound());
    assert!(!witness.admitted());
    assert_eq!(witness.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    assert_eq!(witness.symbol_proofs()[0].isa_profile(), "riscv64");

    // 3. Cross-ISA mismatch (`EM_X86_64` ELF inside `riscv64` `.npkg` v3) MUST fail closed!
    let cross_isa_err = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"rv64-add-spec").as_bytes(),
        contract_id: *blake3::hash(b"rv64-add-contract").as_bytes(),
        abi_id: *blake3::hash(b"rv64-add-abi").as_bytes(),
        metadata_bytes: br#"{"isa":"riscv64"}"#,
        exec_text_bytes: &rv_code,
        payload_bytes: &x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect_err("EM_X86_64 ELF in riscv64 .npkg v3 MUST fail closed");
    assert!(!cross_isa_err.code.is_empty());
}

#[test]
fn live_lean_435_export_to_nld1_npkg_v3_end_to_end_replay() {
    // Resolve `lean` & `leanexport` strictly via PATH (zero hardcoded store paths).
    let lean_ok = Command::new("lean").arg("--version").output().is_ok();
    let export_ok = Command::new("leanexport").arg("--help").output().is_ok();
    if !lean_ok || !export_ok {
        eprintln!("skipping live Lean 4.35 export test: lean/leanexport not on PATH");
        return;
    }

    let tmp = temp_test_dir("live-lean435-v3");
    let base_lean = tmp.join("NobleLiveBase.lean");
    let thm_lean = tmp.join("NobleLiveThm.lean");

    fs::write(
        &base_lean,
        "theorem nobleLiveBaseId (P : Prop) (h : P) : P := h\n",
    )
    .expect("write base lean");
    fs::write(
        &thm_lean,
        "import NobleLiveBase\ntheorem nobleLiveV3Spec (P : Prop) (h : P) : P := nobleLiveBaseId P h\n",
    )
    .expect("write thm lean");

    let st1 = Command::new("lean")
        .current_dir(&tmp)
        .args(["-R", ".", "-o", "NobleLiveBase.olean", "NobleLiveBase.lean"])
        .status()
        .expect("run lean on base");
    assert!(st1.success(), "lean compile base failed");

    let st2 = Command::new("lean")
        .current_dir(&tmp)
        .env("LEAN_PATH", &tmp)
        .args(["-R", ".", "-o", "NobleLiveThm.olean", "NobleLiveThm.lean"])
        .status()
        .expect("run lean on thm");
    assert!(st2.success(), "lean compile thm failed");

    let base_exp = Command::new("leanexport")
        .current_dir(&tmp)
        .env("LEAN_PATH", &tmp)
        .args(["--format=ndjson", "NobleLiveBase", "--", "nobleLiveBaseId"])
        .output()
        .expect("run leanexport on base");
    assert!(
        base_exp.status.success(),
        "leanexport base failed: {}",
        String::from_utf8_lossy(&base_exp.stderr)
    );
    let full_exp = Command::new("leanexport")
        .current_dir(&tmp)
        .env("LEAN_PATH", &tmp)
        .args(["--format=ndjson", "NobleLiveThm", "--", "nobleLiveV3Spec"])
        .output()
        .expect("run leanexport on thm");
    assert!(
        full_exp.status.success(),
        "leanexport thm failed: {}",
        String::from_utf8_lossy(&full_exp.stderr)
    );

    let checkpoint = checkpoint_base_env(
        &base_exp.stdout,
        BaseCheckpointRoots::AllDeclsInDag,
        16 * 1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint live Lean 4.35 base");
    let base_decls: BTreeSet<String> = ["nobleLiveBaseId".to_string()].into_iter().collect();
    let full_text = String::from_utf8(full_exp.stdout).expect("utf8 leanexport");
    let nld1 = encode_delta_from_text_export(&full_text, &base_decls, checkpoint.closure_blake3())
        .expect("encode live Lean 4.35 NLD1");

    let exec_text = [0x90u8, 0x90, 0x90, 0xc3];
    let payload = make_mock_elf64_with_exec(EM_X86_64, 0x1000, &exec_text);
    let syms = [NpkgV3BuildSymbol {
        name: "noble_live_lean_kernel",
        exec_offset: 0,
        size_bytes: 4,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: *blake3::hash(b"live-lean435-spec").as_bytes(),
        target_root: "nobleLiveV3Spec",
        nld1_bytes: &nld1,
    }];
    let npkg_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"live-lean435-spec").as_bytes(),
        contract_id: *blake3::hash(b"live-lean435-contract").as_bytes(),
        abi_id: *blake3::hash(b"live-lean435-abi").as_bytes(),
        metadata_bytes: br#"{"source":"live-lean-4.35"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("pack live Lean 4.35 .npkg v3");

    let prod_signer = TestLmsH5::from_seed([0x61; 16], [0x72; 32]);
    let sig_msg = verify_npkg_v3_structural_bytes(&npkg_v3)
        .unwrap()
        .canonical_lms_signing_message_v3();
    let sig = prod_signer.sign_core(0, [0xaa; 32], &sig_msg);
    let mut live_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    live_stmts.insert(
        (
            NpkgCoreIsaProfile::X86_64Baseline.as_str().to_owned(),
            "noble_live_lean_kernel".to_owned(),
        ),
        minimal_id_prop_stmt(),
    );
    let witness = verify_npkg_v3_with_lms_bound(
        &npkg_v3,
        &prod_signer.core_public_key(),
        &sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &live_stmts,
    )
    .expect("live Lean 4.35 .npkg v3 must replay");
    // `(P : Prop) → P → P` is real Lean output but says nothing about the 4 symbol bytes.
    assert!(witness.statement_bound());
    assert!(!witness.code_bound());
    assert!(!witness.admitted());
    assert!(!witness.spec_verified());
    assert_eq!(witness.symbol_proofs()[0].target_root(), "nobleLiveV3Spec");
    assert!(witness.symbol_proofs()[0].axioms_used().is_empty());
    assert!(witness.symbol_proofs()[0].target_axioms_used().is_empty());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn code_bound_fat_npkg_v3_is_the_only_spec_verified_witness() {
    // Real Lean 4.35 theorems about the exact x86-64 and AArch64 symbol bytes, with the
    // consumer's meaning pins derived from its own specification build.
    let fx = CodeBindFixture::get();
    let x86_code: &[u8] = X86_ZERO_RET_FORMS[0];
    let a64_off = 8usize;
    let mut exec_text = vec![0u8; a64_off + A64_ZERO_RET.len()];
    exec_text[..x86_code.len()].copy_from_slice(x86_code);
    exec_text[a64_off..].copy_from_slice(&A64_ZERO_RET);
    let nld1 = &fx.proof_for(x86_code).nld1;
    let syms = [
        NpkgV3BuildSymbol {
            name: "noble_zero_ret",
            exec_offset: 0,
            size_bytes: x86_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(b"code-bound-x86").as_bytes(),
            target_root: X86_ROOT,
            nld1_bytes: nld1,
        },
        NpkgV3BuildSymbol {
            name: "noble_zero_ret",
            exec_offset: a64_off as u32,
            size_bytes: A64_ZERO_RET.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: *blake3::hash(b"code-bound-a64").as_bytes(),
            target_root: A64_ROOT,
            nld1_bytes: nld1,
        },
    ];
    let x86_elf = make_mock_elf64_with_exec(EM_X86_64, 0x1000, x86_code);
    let a64_elf = make_mock_elf64_with_exec(
        noble_pcc_elf_core::elf64_loader::EM_AARCH64,
        0x1000,
        &A64_ZERO_RET,
    );
    let payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_elf),
    ]);
    let npkg_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"code-bound-spec").as_bytes(),
        contract_id: *blake3::hash(b"code-bound-contract").as_bytes(),
        abi_id: *blake3::hash(b"code-bound-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"npkg-v3-code-bound-witness-test/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("pack code-bound fat .npkg v3");

    let signer = TestLmsH5::from_seed([0x5c; 16], [0x6d; 32]);
    let msg = verify_npkg_v3_structural_bytes(&npkg_v3)
        .expect("structural")
        .canonical_lms_signing_message_v3();
    let sig = signer.sign_core(0, [0x3e; 32], &msg);
    let x86_key = (
        NpkgCoreIsaProfile::X86_64Baseline.as_str().to_owned(),
        "noble_zero_ret".to_owned(),
    );
    let a64_key = (
        NpkgCoreIsaProfile::Aarch64Neon.as_str().to_owned(),
        "noble_zero_ret".to_owned(),
    );
    let stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = [
        (x86_key.clone(), CodeBindFixture::x86_statement()),
        (a64_key.clone(), CodeBindFixture::a64_statement()),
    ]
    .into_iter()
    .collect();
    let bindings = [
        (x86_key, fx.x86_binding()),
        (a64_key, fx.a64_binding()),
    ]
    .into_iter()
    .collect();

    let witness = verify_npkg_v3_with_lms_code_bound(
        &npkg_v3,
        &signer.core_public_key(),
        &sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &fx.checkpoint,
        &stmts,
        &bindings,
    )
    .expect("code-bound fat .npkg v3 must be spec_verified");
    assert_eq!(witness.status(), NPKG_SPEC_VERIFIED_STATUS);
    assert!(witness.statement_bound() && witness.code_bound() && witness.authenticated());
    assert!(witness.spec_verified() && witness.admitted() && witness.verified());
    assert_eq!(witness.verified_symbol_count(), 2);
    for proof in witness.symbol_proofs() {
        let pin = proof
            .meaning_closure_blake3()
            .expect("code-bound symbol carries its meaning pin");
        let want = if proof.isa_profile() == "aarch64-neon" {
            fx.a64_pin
        } else {
            fx.x86_pin
        };
        assert_eq!(pin, blake3::Hash::from_bytes(want).to_hex().as_str());
        assert!(proof.target_axioms_used().is_empty());
    }

    // The same package through the statement-only entry point is never spec_verified.
    let stmt_only = verify_npkg_v3_with_lms_bound(
        &npkg_v3,
        &signer.core_public_key(),
        &sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &fx.checkpoint,
        &stmts,
    )
    .expect("statement-only replay");
    assert_eq!(stmt_only.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    assert!(!stmt_only.admitted());
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    use noble_verify_core::npkg_core::{
        NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
    };
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = out.len().div_ceil(16) * 16;
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }
    out
}

fn ast_to_policy_json(ast: &OptionBNoStdExprAst) -> serde_json::Value {
    match ast {
        OptionBNoStdExprAst::Const(s) => serde_json::json!({ "const": s }),
        OptionBNoStdExprAst::NatVal(s) => serde_json::json!({ "nat": s }),
        OptionBNoStdExprAst::StrVal(s) => serde_json::json!({ "str": s }),
        OptionBNoStdExprAst::BVar(u) => serde_json::json!({ "bvar": u }),
        OptionBNoStdExprAst::Sort(u) => serde_json::json!({ "sort": u }),
        OptionBNoStdExprAst::App(f, a) => {
            serde_json::json!({ "app": [ast_to_policy_json(f), ast_to_policy_json(a)] })
        }
        OptionBNoStdExprAst::Lam { ty, body } => {
            serde_json::json!({ "lam": [ast_to_policy_json(ty), ast_to_policy_json(body)] })
        }
        OptionBNoStdExprAst::ForallE { ty, body } => {
            serde_json::json!({ "forall": [ast_to_policy_json(ty), ast_to_policy_json(body)] })
        }
        OptionBNoStdExprAst::ConstLevels(s, _) => serde_json::json!({ "const": s }),
        OptionBNoStdExprAst::LetE { .. } | OptionBNoStdExprAst::Proj { .. } => {
            panic!("unexpected AST node in CodeBindFixture statement")
        }
    }
}

#[test]
fn keyless_v3_admission_requires_out_of_band_exec_and_artifact_pins_and_rejects_elf_tamper() {
    let fx = CodeBindFixture::get();
    let x86_code: &[u8] = X86_ZERO_RET_FORMS[0];
    let nld1 = &fx.proof_for(x86_code).nld1;
    let x86_elf = make_mock_elf64_with_exec(EM_X86_64, 0x1000, x86_code);

    let sym_spec = *blake3::hash(b"m5-keyless-x86-sym-spec").as_bytes();
    let pkg_spec = *blake3::hash(b"m5-keyless-pkg-spec").as_bytes();
    let pkg_contract = *blake3::hash(b"m5-keyless-pkg-contract").as_bytes();
    let pkg_abi = *blake3::hash(b"m5-keyless-pkg-abi").as_bytes();
    let syms = [NpkgV3BuildSymbol {
        name: "noble_zero_ret",
        exec_offset: 0,
        size_bytes: x86_code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: sym_spec,
        target_root: X86_ROOT,
        nld1_bytes: nld1,
    }];
    let build_pkg = |payload: &[u8]| {
        build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: pkg_spec,
            contract_id: pkg_contract,
            abi_id: pkg_abi,
            metadata_bytes: br#"{"schema":"npkg-v3-m5-keyless-test/v1"}"#,
            exec_text_bytes: x86_code,
            payload_bytes: payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("build keyless v3 package")
    };

    let honest_npkg = build_pkg(&x86_elf);
    let honest_st = verify_npkg_v3_structural_bytes(&honest_npkg).expect("structural");
    let honest_exec_hex = encode_hex(honest_st.exec_text_blake3());
    let honest_art_hex = encode_hex(honest_st.artifact_blake3());
    let x86_sym_art_hex = encode_hex(honest_st.proof_entries()[0].artifact_blake3());

    // Tamper 1 non-executable byte inside the ELF64 payload (unused padding between phdr and 0x1000):
    // ELF64 remains valid W^X and symbol `rx_bytes` + `exec_text` remain 100% identical!
    let mut tampered_elf = x86_elf.clone();
    tampered_elf[0x0800] ^= 0x55;
    assert_ne!(
        blake3::hash(&tampered_elf).as_bytes(),
        blake3::hash(&x86_elf).as_bytes()
    );
    let tampered_npkg = build_pkg(&tampered_elf);

    let tmp = temp_test_dir("m5-keyless-v3-pins");
    let honest_npkg_path = tmp.join("honest.v3.npkg");
    let tampered_npkg_path = tmp.join("tampered_elf.v3.npkg");
    let base_path = tmp.join("base.ndjson");
    let policy_path = tmp.join("admission_policy.json");
    fs::write(&honest_npkg_path, &honest_npkg).expect("write honest npkg");
    fs::write(&tampered_npkg_path, &tampered_npkg).expect("write tampered npkg");
    fs::write(&base_path, fx.base_ndjson.as_bytes()).expect("write base ndjson");

    let x86_binding = fx.x86_binding();
    let policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": [{
            "isa": NpkgCoreIsaProfile::X86_64Baseline.as_str(),
            "symbol": "noble_zero_ret",
            "spec_id": encode_hex(&sym_spec),
            "expected_statement": ast_to_policy_json(&CodeBindFixture::x86_statement()),
            "code_def": x86_binding.code_def,
            "code_layout": "flat_u8",
            "meaning_closure_blake3": encode_hex(&x86_binding.meaning_closure_blake3),
        }]
    });
    fs::write(
        &policy_path,
        serde_json::to_string_pretty(&policy_json).expect("policy json"),
    )
    .expect("write policy");

    let base_pins = serde_json::json!({
        "schema": "noble-pinned-spec-manifest/v2",
        "witness": "none",
        "abi_id": encode_hex(&pkg_abi),
        "contract_id": encode_hex(&pkg_contract),
        "symbols": {
            "noble_zero_ret": {
                "artifact_blake3": x86_sym_art_hex,
                "exec_offset": 0,
            }
        }
    });

    let mut full_pins = base_pins.clone();
    full_pins["expected_exec_text_blake3"] = serde_json::json!(honest_exec_hex);
    full_pins["expected_artifact_blake3"] = serde_json::json!(honest_art_hex);

    let mut exec_only_pins = base_pins.clone();
    exec_only_pins["expected_exec_text_blake3"] = serde_json::json!(honest_exec_hex);

    let mut wrong_exec_pins = full_pins.clone();
    wrong_exec_pins["expected_exec_text_blake3"] = serde_json::json!("ab".repeat(32));

    let full_pins_path = tmp.join("full_pins.json");
    let missing_pins_path = tmp.join("missing_top_pins.json");
    let exec_only_pins_path = tmp.join("exec_only_pins.json");
    let wrong_exec_pins_path = tmp.join("wrong_exec_pins.json");
    fs::write(&full_pins_path, serde_json::to_string_pretty(&full_pins).unwrap()).unwrap();
    fs::write(&missing_pins_path, serde_json::to_string_pretty(&base_pins).unwrap()).unwrap();
    fs::write(&exec_only_pins_path, serde_json::to_string_pretty(&exec_only_pins).unwrap()).unwrap();
    fs::write(&wrong_exec_pins_path, serde_json::to_string_pretty(&wrong_exec_pins).unwrap()).unwrap();

    let bin = env!("CARGO_BIN_EXE_noble-witness-check");
    let run_admit = |npkg_p: &Path, pins_p: &Path| {
        Command::new(bin)
            .args([
                "verify-npkg",
                "--release",
                "--npkg",
                npkg_p.to_str().unwrap(),
                "--pinned-spec-manifest",
                pins_p.to_str().unwrap(),
                "--base-ndjson",
                base_path.to_str().unwrap(),
                "--admission-policy-json",
                policy_path.to_str().unwrap(),
            ])
            .output()
            .expect("spawn noble-witness-check")
    };

    // 1. Positive: out-of-band expected_exec_text_blake3 + expected_artifact_blake3 pins admit cleanly.
    let ok_out = run_admit(&honest_npkg_path, &full_pins_path);
    assert!(
        ok_out.status.success(),
        "honest keyless v3 with full top-level pins must admit:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let ok_json: serde_json::Value =
        serde_json::from_slice(&ok_out.stdout).expect("parse positive JSON");
    assert_eq!(ok_json["admitted"], true);
    assert_eq!(ok_json["verified"], true);
    assert_eq!(ok_json["live_replayed"], true);
    assert_eq!(ok_json["status"], "verified_live_replayed");
    assert_eq!(ok_json["code_bound"], true);
    assert_eq!(ok_json["authenticated"], true);
    assert_eq!(ok_json["auth_mode"], "pinned_spec_id_zero_key");

    // 2. Negative: manifest missing top-level expected_exec_text_blake3 & expected_artifact_blake3
    //    MUST fail closed (zero untrusted header self-echo!).
    let missing_out = run_admit(&honest_npkg_path, &missing_pins_path);
    assert!(
        !missing_out.status.success(),
        "missing top-level pins must never admit keyless v3"
    );
    let missing_combined = format!(
        "{}{}",
        String::from_utf8_lossy(&missing_out.stdout),
        String::from_utf8_lossy(&missing_out.stderr)
    );
    assert!(
        missing_combined.contains("E_NPKG_V3_UNAUTHENTICATED"),
        "expected E_NPKG_V3_UNAUTHENTICATED, got: {missing_combined}"
    );

    // 3. Negative: manifest with only expected_exec_text_blake3 (missing expected_artifact_blake3)
    //    MUST also fail closed with E_NPKG_V3_UNAUTHENTICATED.
    let exec_only_out = run_admit(&honest_npkg_path, &exec_only_pins_path);
    assert!(!exec_only_out.status.success());
    let exec_only_combined = format!(
        "{}{}",
        String::from_utf8_lossy(&exec_only_out.stdout),
        String::from_utf8_lossy(&exec_only_out.stderr)
    );
    assert!(
        exec_only_combined.contains("E_NPKG_V3_UNAUTHENTICATED"),
        "expected E_NPKG_V3_UNAUTHENTICATED for partial pins, got: {exec_only_combined}"
    );

    // 4. Negative: ELF64 payload tampered while symbol rx_bytes & exec_text stay identical
    //    MUST fail closed with E_NPKG_V3_ARTIFACT_BINDING_MISMATCH!
    let tamper_out = run_admit(&tampered_npkg_path, &full_pins_path);
    assert!(
        !tamper_out.status.success(),
        "tampered ELF64 payload must fail closed even when symbol rx_bytes match"
    );
    let tamper_combined = format!(
        "{}{}",
        String::from_utf8_lossy(&tamper_out.stdout),
        String::from_utf8_lossy(&tamper_out.stderr)
    );
    assert!(
        tamper_combined.contains("E_NPKG_V3_ARTIFACT_BINDING_MISMATCH"),
        "expected E_NPKG_V3_ARTIFACT_BINDING_MISMATCH, got: {tamper_combined}"
    );

    // 5. Negative: mismatched expected_exec_text_blake3 pin MUST fail closed with
    //    E_NPKG_V3_ARTIFACT_BINDING_MISMATCH.
    let wrong_exec_out = run_admit(&honest_npkg_path, &wrong_exec_pins_path);
    assert!(!wrong_exec_out.status.success());
    let wrong_exec_combined = format!(
        "{}{}",
        String::from_utf8_lossy(&wrong_exec_out.stdout),
        String::from_utf8_lossy(&wrong_exec_out.stderr)
    );
    assert!(
        wrong_exec_combined.contains("E_NPKG_V3_ARTIFACT_BINDING_MISMATCH"),
        "expected E_NPKG_V3_ARTIFACT_BINDING_MISMATCH for wrong exec pin, got: {wrong_exec_combined}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
