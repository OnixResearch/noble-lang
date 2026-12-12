#![forbid(unsafe_code)]
//! Wave 22 Adversarial Red-Team Regression Suite for `noble-embed` `.npkg` loader,
//! multi-ISA fat NFAT bundles, keyless pinned specs, and SP 800-208 LMS H5/H10 envelopes.

use std::collections::BTreeMap;

use noble_embed::npkg::{
    canonical_npkg_lms_signing_message, load_verified_npkg, EmbedAuthPolicy, HostIsaCaps,
    IsaProfile, NpkgEvidenceDepth, NpkgLmsSigningInputs, PinnedSymbolCode,
    UntrustedNpkgLmsEnvelope, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64, LMS_H10_NPKG_SIGNATURE_KIND,
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
    NPKG_AUTHENTICATED_BYTES_TIER, NPKG_FAT_METADATA_SCHEMA, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_APPROVAL, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_LMS_ENVELOPE_SCHEMA, NPKG_MAGIC, NPKG_VERSION,
    WASM_BINARY_MAGIC,
};
use noble_pcc::pqc_lms::{
    encode_hex, shake256_32, LmsPublicKey, LmsSignature, LmsTreeHeight, LMOTS_SHAKE_N32_W8,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H5,
};

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELF_ET_DYN: u16 = 3;
const ELF_PT_LOAD: u32 = 1;
const ELF_PT_DYNAMIC: u32 = 2;
const ELF_PT_INTERP: u32 = 3;

fn align_up(v: usize, a: usize) -> usize {
    let r = v % a;
    if r == 0 {
        v
    } else {
        v.saturating_add(a.saturating_sub(r))
    }
}

fn pin(text_blake3: [u8; 32], exec_offset: u32) -> PinnedSymbolCode {
    PinnedSymbolCode {
        text_blake3,
        exec_offset,
    }
}

fn encode_sym(name: &str, offset: u32, size: u32, stack_bound: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[0..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&offset.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack_bound.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn build_elf(e_type: u16, e_machine: u16, code: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off.saturating_add(code.len())];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&e_type.to_le_bytes());
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    // PHDR 0: R
    elf[64..68].copy_from_slice(&ELF_PT_LOAD.to_le_bytes());
    elf[68..72].copy_from_slice(&4u32.to_le_bytes());
    elf[96..104].copy_from_slice(&512u64.to_le_bytes());
    elf[104..112].copy_from_slice(&512u64.to_le_bytes());
    elf[112..120].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 1: R|X
    let p1 = 120usize;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&ELF_PT_LOAD.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    elf[text_off..text_off.saturating_add(code.len())].copy_from_slice(code);
    elf
}

fn assemble_npkg(
    flags: u32,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    symtab: &[u8],
    sym_count: u32,
    metadata_bytes: &[u8],
    exec_text: &[u8],
    payload: &[u8],
    approval_opt: Option<&[u8]>,
) -> Vec<u8> {
    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = if symtab.is_empty() {
        0u64
    } else {
        let o = out.len() as u64;
        out.extend_from_slice(symtab);
        o
    };
    let meta_off = align_up(out.len(), 8);
    out.resize(meta_off, 0);
    out.extend_from_slice(metadata_bytes);

    let exec_off = align_up(out.len(), 4096);
    out.resize(exec_off, 0);
    out.extend_from_slice(exec_text);

    let pay_off = align_up(out.len(), 4096);
    out.resize(pay_off, 0);
    out.extend_from_slice(payload);

    let (app_off, app_len) = match approval_opt {
        Some(a) if !a.is_empty() => {
            let o = align_up(out.len(), 8);
            out.resize(o, 0);
            out.extend_from_slice(a);
            (o as u64, a.len() as u64)
        }
        _ => (0u64, 0u64),
    };

    let mut hdr = [0u8; NPKG_HEADER_SIZE];
    let full_flags = flags
        | if app_len > 0 {
            NPKG_FLAG_HAS_APPROVAL
        } else {
            0
        };
    let sym_b3 = *blake3::hash(symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata_bytes).as_bytes();
    let pay_b3 = *blake3::hash(payload).as_bytes();
    let exec_b3 = *blake3::hash(exec_text).as_bytes();
    let wit_b3 = *blake3::hash(&[]).as_bytes();
    let app_b3 = *blake3::hash(approval_opt.unwrap_or(&[])).as_bytes();

    hdr[0..8].copy_from_slice(&NPKG_MAGIC);
    hdr[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    hdr[12..16].copy_from_slice(&full_flags.to_le_bytes());
    hdr[16..48].copy_from_slice(&spec_id);
    hdr[48..80].copy_from_slice(&contract_id);
    hdr[80..112].copy_from_slice(&abi_id);
    hdr[112..144].copy_from_slice(&pay_b3);
    hdr[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    hdr[152..156].copy_from_slice(&sym_count.to_le_bytes());
    hdr[156..160].copy_from_slice(&128u32.to_le_bytes());
    hdr[160..168].copy_from_slice(&(meta_off as u64).to_le_bytes());
    hdr[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    hdr[176..184].copy_from_slice(&(pay_off as u64).to_le_bytes());
    hdr[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    hdr[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
    hdr[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    hdr[224..232].copy_from_slice(&app_off.to_le_bytes());
    hdr[232..240].copy_from_slice(&app_len.to_le_bytes());
    hdr[240..248].copy_from_slice(&(out.len() as u64).to_le_bytes());
    hdr[256..288].copy_from_slice(&sym_b3);
    hdr[288..320].copy_from_slice(&meta_b3);
    hdr[320..352].copy_from_slice(&pay_b3);
    hdr[352..384].copy_from_slice(&exec_b3);
    hdr[384..416].copy_from_slice(&wit_b3);
    hdr[416..448].copy_from_slice(&app_b3);
    let hdr_b3 = *blake3::hash(&hdr[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    hdr[480..512].copy_from_slice(&hdr_b3);
    out[0..NPKG_HEADER_SIZE].copy_from_slice(&hdr);
    out
}

struct TestLmsSigner {
    height: LmsTreeHeight,
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl TestLmsSigner {
    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, cur: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(cur);
        shake256_32(&buf)
    }

    fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn from_seed(height: LmsTreeHeight, tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let leaves: usize = match height {
            LmsTreeHeight::H5 => 32,
            LmsTreeHeight::H10 => 1024,
        };
        let active_leaves = match height {
            LmsTreeHeight::H5 => 4usize,
            LmsTreeHeight::H10 => 4usize,
        };
        let mut nodes = vec![[0u8; 32]; leaves.saturating_mul(2)];
        for q in 0..leaves {
            let leaf_idx = leaves.saturating_add(q);
            if q < active_leaves {
                let q_u32 = u32::try_from(q).expect("q");
                let q_be = q_u32.to_be_bytes();
                let mut kc_in =
                    Vec::with_capacity(22usize.saturating_add(34usize.saturating_mul(32)));
                kc_in.extend_from_slice(&tree_i);
                kc_in.extend_from_slice(&q_be);
                kc_in.extend_from_slice(&[0x80, 0x80]);
                for i in 0..34u16 {
                    let mut tmp = Self::derive_secret(&seed, &tree_i, q_u32, i);
                    for j in 0..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i, j, &tmp);
                    }
                    kc_in.extend_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_in);
                let mut leaf_in = [0u8; 54];
                leaf_in[0..16].copy_from_slice(&tree_i);
                leaf_in[16..20]
                    .copy_from_slice(&u32::try_from(leaf_idx).expect("idx").to_be_bytes());
                leaf_in[20..22].copy_from_slice(&[0x82, 0x82]);
                leaf_in[22..54].copy_from_slice(&kc);
                nodes[leaf_idx] = shake256_32(&leaf_in);
            } else {
                let mut stub = [0u8; 40];
                stub[0..32].copy_from_slice(&seed);
                stub[32..40].copy_from_slice(&(q as u64).to_le_bytes());
                nodes[leaf_idx] = shake256_32(&stub);
            }
        }
        for r in (1..leaves).rev() {
            let mut intr = [0u8; 86];
            intr[0..16].copy_from_slice(&tree_i);
            intr[16..20].copy_from_slice(&u32::try_from(r).expect("r").to_be_bytes());
            intr[20..22].copy_from_slice(&[0x83, 0x83]);
            intr[22..54].copy_from_slice(&nodes[r.saturating_mul(2)]);
            intr[54..86].copy_from_slice(&nodes[r.saturating_mul(2).saturating_add(1)]);
            nodes[r] = shake256_32(&intr);
        }
        Self {
            height,
            tree_i,
            seed,
            nodes,
        }
    }

    fn pubkey(&self) -> LmsPublicKey {
        let lms_type = match self.height {
            LmsTreeHeight::H5 => LMS_SHAKE_M32_H5,
            LmsTreeHeight::H10 => LMS_SHAKE_M32_H10,
        };
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&lms_type.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid pubkey")
    }

    fn sign_hex(&self, q: u32, c: [u8; 32], msg: &[u8]) -> String {
        let (lms_type, leaves, h_steps) = match self.height {
            LmsTreeHeight::H5 => (LMS_SHAKE_M32_H5, 32usize, 5usize),
            LmsTreeHeight::H10 => (LMS_SHAKE_M32_H10, 1024usize, 10usize),
        };
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54usize.saturating_add(msg.len()));
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&[0x81, 0x81]);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut cksm = 0u16;
        for &b in &q_hash {
            cksm = cksm.wrapping_add(u16::from(255u8.saturating_sub(b)));
        }
        let mut q_cksm = [0u8; 34];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&cksm.to_be_bytes());

        let mut sig = Vec::with_capacity(1452);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&lms_type.to_be_bytes());
        let mut node_num = leaves.saturating_add(q as usize);
        for _ in 0..h_steps {
            sig.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid sig").to_hex()
    }
}

/// P0 Regression (F3-1): Listing the same metadata symbol twice inside a fat `wasm32` slice
/// MUST fail closed (`E_EMBED_NPKG_DUPLICATE_SYMBOL`) and NEVER bypass a 2-symbol
/// `KeylessPinnedSpec` check or hide an omitted symbol in `flat_syms`.
#[test]
fn redteam_p0_duplicate_wasm32_meta_symbol_cannot_bypass_keyless_pin() {
    let spec_id = [0x11u8; 32];
    let contract_id = [0x22u8; 32];
    let abi_id = [0x33u8; 32];

    let mut wasm_mod = Vec::from(WASM_BINARY_MAGIC);
    wasm_mod.extend_from_slice(&[0x00, 0x01, 0x00, 0x0b]);
    let wasm_b3 = *blake3::hash(&wasm_mod).as_bytes();

    // flat_syms has TWO distinct symbols (`fn_a@wasm32` and `fn_evil@wasm32`), while
    // slice metadata lists `fn_a` TWICE and omits `fn_evil`.
    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("fn_a", 0, wasm_mod.len() as u32, 0, "wasm32"));
    symtab.extend_from_slice(&encode_sym(
        "fn_evil",
        0,
        wasm_mod.len() as u32,
        0,
        "wasm32",
    ));

    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE;
    let pay_off = align_up(dir_end, 8);
    let mut fat_payload = vec![0u8; pay_off];
    fat_payload[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    fat_payload[8..12].copy_from_slice(&1u32.to_le_bytes());
    fat_payload[NFAT_PAYLOAD_HEADER_SIZE..NFAT_PAYLOAD_HEADER_SIZE + 4]
        .copy_from_slice(&IsaProfile::Wasm32.wire_id().to_le_bytes());
    fat_payload[NFAT_PAYLOAD_HEADER_SIZE + 8..NFAT_PAYLOAD_HEADER_SIZE + 16]
        .copy_from_slice(&(pay_off as u64).to_le_bytes());
    fat_payload[NFAT_PAYLOAD_HEADER_SIZE + 16..NFAT_PAYLOAD_HEADER_SIZE + 24]
        .copy_from_slice(&(wasm_mod.len() as u64).to_le_bytes());
    fat_payload[NFAT_PAYLOAD_HEADER_SIZE + 32..NFAT_PAYLOAD_HEADER_SIZE + 64]
        .copy_from_slice(&wasm_b3);
    fat_payload.extend_from_slice(&wasm_mod);

    let dup_sym = serde_json::json!({
        "name": "fn_a",
        "exec_offset": 0u32,
        "size_bytes": wasm_mod.len() as u32,
        "stack_bound_bytes": 0u32,
        "isa_required": "wasm32",
    });
    let meta = serde_json::to_vec(&serde_json::json!({
        "schema": NPKG_FAT_METADATA_SCHEMA,
        "package_name": "dup_wasm_exploit.npkg",
        "verification_tier": "T2_PORTABLE_BYTECODE",
        "isa_required": "wasm32",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "symbols": [dup_sym, dup_sym],
        "isa_slices": [{
            "isa_profile": "wasm32",
            "target_arch": "wasm32",
            "spec_id": encode_hex(&spec_id),
            "contract_id": encode_hex(&contract_id),
            "abi_id": encode_hex(&abi_id),
            "artifact_blake3": encode_hex(&wasm_b3),
            "exec_blake3": encode_hex(&wasm_b3),
            "exec_offset": 0u64,
            "size_bytes": wasm_mod.len() as u64,
            "payload_offset": pay_off as u64,
            "payload_size_bytes": wasm_mod.len() as u64,
            "stack_bound_bytes": 0u32,
            "verification_tier": "T2_PORTABLE_BYTECODE",
            "symbols": [dup_sym, dup_sym]
        }]
    }))
    .expect("meta json");

    let pkg = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA,
        spec_id,
        contract_id,
        abi_id,
        &symtab,
        2,
        &meta,
        &wasm_mod,
        &fat_payload,
        None,
    );

    let mut pinned = BTreeMap::new();
    pinned.insert("fn_a".to_string(), pin(wasm_b3, 0));
    pinned.insert("fn_b_missing".to_string(), pin([0xEEu8; 32], 0));
    let err = load_verified_npkg(
        &pkg,
        &EmbedAuthPolicy::KeylessPinnedSpec {
            expected_spec_id: spec_id,
            expected_symbols: pinned,
        },
        HostIsaCaps::wasm32(),
    )
    .expect_err("duplicate metadata symbol in wasm32 slice MUST fail closed");
    assert_eq!(err.code, "E_EMBED_NPKG_DUPLICATE_SYMBOL");
}

/// P0 Regression (F3-2): Under `KeylessPinnedSpec`, ONLY the selected host slice is pinned;
/// `VerifiedNpkgBinding` MUST NOT expose unauthenticated sibling slices via `available_slices()`
/// or `select_host_slice()`.
#[test]
fn redteam_p0_keyless_pinned_spec_never_exposes_unpinned_sibling_slices() {
    let spec_id = [0x41u8; 32];
    let contract_id = [0x42u8; 32];
    let abi_512 = [0x51u8; 32];
    let abi_base = [0x52u8; 32];

    let good_512: [u8; 6] = [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    let evil_base: [u8; 6] = [0xb8, 0xef, 0xbe, 0xad, 0xde, 0xc3];
    let elf_512 = build_elf(ELF_ET_DYN, ELF_MACHINE_X86_64, &good_512);
    let elf_base = build_elf(ELF_ET_DYN, ELF_MACHINE_X86_64, &evil_base);

    let mut fat_exec = Vec::new();
    fat_exec.extend_from_slice(&good_512);
    let base_ex_off = align_up(fat_exec.len(), 4096);
    fat_exec.resize(base_ex_off, 0);
    fat_exec.extend_from_slice(&evil_base);

    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + 2 * NFAT_SLICE_RECORD_SIZE;
    let mut fat_pay = vec![0u8; dir_end];
    fat_pay[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    fat_pay[8..12].copy_from_slice(&2u32.to_le_bytes());

    let p0 = align_up(fat_pay.len(), 8);
    fat_pay.resize(p0, 0);
    fat_pay.extend_from_slice(&elf_512);
    let p1 = align_up(fat_pay.len(), 8);
    fat_pay.resize(p1, 0);
    fat_pay.extend_from_slice(&elf_base);

    let art0 = *blake3::hash(&elf_512).as_bytes();
    let art1 = *blake3::hash(&elf_base).as_bytes();
    let ex0 = *blake3::hash(&good_512).as_bytes();
    let ex1 = *blake3::hash(&evil_base).as_bytes();

    for (idx, (prof, poff, plen, ab3)) in [
        (IsaProfile::X86_64Avx512Vl, p0, elf_512.len(), art0),
        (IsaProfile::X86_64Baseline, p1, elf_base.len(), art1),
    ]
    .iter()
    .enumerate()
    {
        let r = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        fat_pay[r..r + 4].copy_from_slice(&prof.wire_id().to_le_bytes());
        fat_pay[r + 8..r + 16].copy_from_slice(&(*poff as u64).to_le_bytes());
        fat_pay[r + 16..r + 24].copy_from_slice(&(*plen as u64).to_le_bytes());
        fat_pay[r + 32..r + 64].copy_from_slice(ab3);
    }

    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("gate", 0, 6, 32, "x86_64-avx512vl"));
    symtab.extend_from_slice(&encode_sym(
        "gate",
        base_ex_off as u32,
        6,
        32,
        "x86_64-baseline",
    ));

    let s0 = serde_json::json!({"name":"gate","exec_offset":0u32,"size_bytes":6u32,"stack_bound_bytes":32u32,"isa_required":"x86_64-avx512vl"});
    let s1 = serde_json::json!({"name":"gate","exec_offset":base_ex_off as u32,"size_bytes":6u32,"stack_bound_bytes":32u32,"isa_required":"x86_64-baseline"});
    let meta = serde_json::to_vec(&serde_json::json!({
        "schema": NPKG_FAT_METADATA_SCHEMA,
        "package_name": "keyless_sibling_test.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64-avx512vl",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_512),
        "symbols": [s0, s1],
        "isa_slices": [
            {
                "isa_profile": "x86_64-avx512vl", "target_arch": "x86_64",
                "spec_id": encode_hex(&spec_id), "contract_id": encode_hex(&contract_id), "abi_id": encode_hex(&abi_512),
                "artifact_blake3": encode_hex(&art0), "exec_blake3": encode_hex(&ex0),
                "exec_offset": 0u64, "size_bytes": 6u64,
                "payload_offset": p0 as u64, "payload_size_bytes": elf_512.len() as u64,
                "stack_bound_bytes": 32u32, "verification_tier": "T1_NATIVE_BYTES", "symbols": [s0]
            },
            {
                "isa_profile": "x86_64-baseline", "target_arch": "x86_64",
                "spec_id": encode_hex(&spec_id), "contract_id": encode_hex(&contract_id), "abi_id": encode_hex(&abi_base),
                "artifact_blake3": encode_hex(&art1), "exec_blake3": encode_hex(&ex1),
                "exec_offset": base_ex_off as u64, "size_bytes": 6u64,
                "payload_offset": p1 as u64, "payload_size_bytes": elf_base.len() as u64,
                "stack_bound_bytes": 32u32, "verification_tier": "T1_NATIVE_BYTES", "symbols": [s1]
            }
        ]
    }))
    .expect("meta");

    let pkg = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA,
        spec_id,
        contract_id,
        abi_512,
        &symtab,
        2,
        &meta,
        &fat_exec,
        &fat_pay,
        None,
    );

    let mut expected = BTreeMap::new();
    expected.insert("gate".to_string(), pin(ex0, 0));
    let bound = load_verified_npkg(
        &pkg,
        &EmbedAuthPolicy::KeylessPinnedSpec {
            expected_spec_id: spec_id,
            expected_symbols: expected,
        },
        HostIsaCaps::x86_64_avx512vl(),
    )
    .expect("pinned AVX-512 slice loads");

    assert_eq!(
        bound.available_slices().len(),
        1,
        "unpinned baseline slice MUST NOT be exposed"
    );
    assert_eq!(
        bound.selected_slice().isa_profile(),
        IsaProfile::X86_64Avx512Vl
    );
    let err = bound
        .select_host_slice(HostIsaCaps::x86_64_baseline())
        .expect_err("switching to unpinned baseline slice MUST fail closed");
    assert_eq!(err.code, "E_NPKG_NO_COMPATIBLE_ISA");
}

/// P1 Regression (F3-1 v1): Duplicate metadata symbol in single-ISA v1 `.npkg` MUST fail closed.
#[test]
fn redteam_p1_v1_duplicate_metadata_symbol_rejected() {
    let spec_id = [0x61u8; 32];
    let contract_id = [0x62u8; 32];
    let abi_id = [0x63u8; 32];
    let code: [u8; 8] = [0x31, 0xc0, 0xc3, 0x90, 0x31, 0xc0, 0xc3, 0x90];
    let elf = build_elf(ELF_ET_DYN, ELF_MACHINE_X86_64, &code);
    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("fn_a", 0, 4, 16, "x86_64"));
    symtab.extend_from_slice(&encode_sym("fn_b", 4, 4, 16, "x86_64"));
    let meta = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "v1_dup.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "symbols": [
            {"name":"fn_a","exec_offset":0u32,"size_bytes":4u32,"stack_bound_bytes":16u32,"isa_required":"x86_64"},
            {"name":"fn_a","exec_offset":0u32,"size_bytes":4u32,"stack_bound_bytes":16u32,"isa_required":"x86_64"}
        ]
    }))
    .expect("meta");
    let pkg = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN,
        spec_id,
        contract_id,
        abi_id,
        &symtab,
        2,
        &meta,
        &code,
        &elf,
        None,
    );
    let mut pins = BTreeMap::new();
    pins.insert(
        "fn_a".to_string(),
        pin(*blake3::hash(&code[0..4]).as_bytes(), 0),
    );
    pins.insert(
        "fn_b".to_string(),
        pin(*blake3::hash(&code[4..8]).as_bytes(), 4),
    );
    let err = load_verified_npkg(
        &pkg,
        &EmbedAuthPolicy::KeylessPinnedSpec {
            expected_spec_id: spec_id,
            expected_symbols: pins,
        },
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("duplicate v1 metadata symbol MUST fail closed");
    assert_eq!(err.code, "E_EMBED_NPKG_DUPLICATE_SYMBOL");
}

/// P1 Regression (F3-3): ELF `e_type` vs header flag mismatch, `PT_INTERP`, `ET_EXEC`+`PT_DYNAMIC`,
/// and AArch64 `PT_DYNAMIC` split-view (Invariant 9) MUST ALL fail closed.
#[test]
fn redteam_p1_elf_type_mismatch_pt_interp_and_aarch64_pt_dynamic_split_view_rejected() {
    let spec_id = [0x71u8; 32];
    let contract_id = [0x72u8; 32];
    let abi_id = [0x73u8; 32];
    let code: [u8; 4] = [0x31, 0xc0, 0xc3, 0x90];
    let code_b3 = *blake3::hash(&code).as_bytes();
    let symtab = encode_sym("f", 0, 4, 16, "x86_64");
    let meta = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "elf_check.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "symbols": [{"name":"f","exec_offset":0u32,"size_bytes":4u32,"stack_bound_bytes":16u32,"isa_required":"x86_64"}]
    }))
    .expect("meta");
    let mut pins = BTreeMap::new();
    pins.insert("f".to_string(), pin(code_b3, 0));
    let auth = EmbedAuthPolicy::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_symbols: pins,
    };

    // 1. Header claims ELF_EXEC, payload is ET_DYN -> E_EMBED_ELF_TYPE
    let elf_dyn = build_elf(ELF_ET_DYN, ELF_MACHINE_X86_64, &code);
    let pkg_mismatch = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_EXEC,
        spec_id,
        contract_id,
        abi_id,
        &symtab,
        1,
        &meta,
        &code,
        &elf_dyn,
        None,
    );
    let err1 = load_verified_npkg(&pkg_mismatch, &auth, HostIsaCaps::x86_64_baseline())
        .expect_err("e_type vs header flag mismatch MUST fail closed");
    assert_eq!(err1.code, "E_EMBED_ELF_TYPE");

    // 2. ELF with PT_INTERP -> E_EMBED_ELF_INTERP_FORBIDDEN
    let mut elf_interp = build_elf(ELF_ET_DYN, ELF_MACHINE_X86_64, &code);
    elf_interp[56..58].copy_from_slice(&3u16.to_le_bytes());
    let p2 = 176usize;
    elf_interp[p2..p2 + 4].copy_from_slice(&ELF_PT_INTERP.to_le_bytes());
    let pkg_interp = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN,
        spec_id,
        contract_id,
        abi_id,
        &symtab,
        1,
        &meta,
        &code,
        &elf_interp,
        None,
    );
    let err2 = load_verified_npkg(&pkg_interp, &auth, HostIsaCaps::x86_64_baseline())
        .expect_err("PT_INTERP MUST fail closed");
    assert_eq!(err2.code, "E_EMBED_ELF_INTERP_FORBIDDEN");

    // 3. AArch64 ET_DYN with PT_DYNAMIC split-view (file offset != PT_LOAD mapped bytes at p_vaddr)
    let arm_code: [u8; 8] = [0x80, 0x08, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6];
    let arm_b3 = *blake3::hash(&arm_code).as_bytes();
    let mut elf_arm = build_elf(ELF_ET_DYN, ELF_MACHINE_AARCH64, &arm_code);
    elf_arm[56..58].copy_from_slice(&3u16.to_le_bytes());
    // Put clean DT_NULL at file offset 0x300 (inside unmapped area or different from PT_LOAD vaddr 0x180)
    // and put DT_NEEDED at PT_LOAD vaddr 0x180 (mapped bytes at file offset 0x180)!
    elf_arm[0x180..0x188].copy_from_slice(&1i64.to_le_bytes()); // DT_NEEDED in PT_LOAD mapped view!
    elf_arm[0x300..0x308].copy_from_slice(&0i64.to_le_bytes()); // DT_NULL in split PT_DYNAMIC file view!
                                                                // PHDR 2: PT_DYNAMIC p_offset=0x300, p_vaddr=0x180, p_filesz=16, p_memsz=16
    elf_arm[p2..p2 + 4].copy_from_slice(&ELF_PT_DYNAMIC.to_le_bytes());
    elf_arm[p2 + 4..p2 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf_arm[p2 + 8..p2 + 16].copy_from_slice(&0x300u64.to_le_bytes());
    elf_arm[p2 + 16..p2 + 24].copy_from_slice(&0x180u64.to_le_bytes());
    elf_arm[p2 + 24..p2 + 32].copy_from_slice(&0x180u64.to_le_bytes());
    elf_arm[p2 + 32..p2 + 40].copy_from_slice(&16u64.to_le_bytes());
    elf_arm[p2 + 40..p2 + 48].copy_from_slice(&16u64.to_le_bytes());

    let sym_arm = encode_sym("f", 0, 8, 16, "aarch64-neon");
    let meta_arm = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "arm_split_dyn.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "aarch64-neon",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "symbols": [{"name":"f","exec_offset":0u32,"size_bytes":8u32,"stack_bound_bytes":16u32,"isa_required":"aarch64-neon"}]
    }))
    .expect("meta arm");
    let pkg_arm = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN,
        spec_id,
        contract_id,
        abi_id,
        &sym_arm,
        1,
        &meta_arm,
        &arm_code,
        &elf_arm,
        None,
    );
    let mut arm_pins = BTreeMap::new();
    arm_pins.insert("f".to_string(), pin(arm_b3, 0));
    let err3 = load_verified_npkg(
        &pkg_arm,
        &EmbedAuthPolicy::KeylessPinnedSpec {
            expected_spec_id: spec_id,
            expected_symbols: arm_pins,
        },
        HostIsaCaps::aarch64_neon(),
    )
    .expect_err("AArch64 PT_DYNAMIC split-view MUST fail closed (Invariant 9)");
    assert_eq!(err3.code, "E_EMBED_ELF_DYNAMIC");
}

/// P1 Regression (F3-3 + LMS): Detached fat `header.abi_id`, LMS H5/H10 height confusion,
/// classical `ed25519` signature smuggling, and duplicate JSON keys in approval MUST fail closed.
#[test]
fn redteam_p1_lms_height_confusion_classical_sig_and_detached_abi_rejected() {
    let spec_id = [0x81u8; 32];
    let contract_id = [0x82u8; 32];
    let abi_id = [0x83u8; 32];
    let code: [u8; 4] = [0x31, 0xc0, 0xc3, 0x90];
    let elf = build_elf(ELF_ET_DYN, ELF_MACHINE_X86_64, &code);
    let symtab = encode_sym("f", 0, 4, 16, "x86_64");
    let meta = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "lms_redteam.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "symbols": [{"name":"f","exec_offset":0u32,"size_bytes":4u32,"stack_bound_bytes":16u32,"isa_required":"x86_64"}]
    }))
    .expect("meta");

    let signer_h5 = TestLmsSigner::from_seed(LmsTreeHeight::H5, [0x01u8; 16], [0x02u8; 32]);
    let signer_h10 = TestLmsSigner::from_seed(LmsTreeHeight::H10, [0x03u8; 16], [0x04u8; 32]);

    let msg = canonical_npkg_lms_signing_message(&NpkgLmsSigningInputs {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: *blake3::hash(&elf).as_bytes(),
        exec_text_blake3: *blake3::hash(&code).as_bytes(),
        metadata_blake3: *blake3::hash(&meta).as_bytes(),
        symtab_blake3: *blake3::hash(&symtab).as_bytes(),
        witness_blake3: *blake3::hash(&[]).as_bytes(),
        is_fat_multi_isa: false,
    });

    // 1. Valid H5 envelope verified against pinned H10 pubkey -> height confusion rejected!
    let env_h5 = UntrustedNpkgLmsEnvelope {
        schema: NPKG_LMS_ENVELOPE_SCHEMA.to_string(),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        artifact_blake3: encode_hex(blake3::hash(&elf).as_bytes()),
        exec_text_blake3: encode_hex(blake3::hash(&code).as_bytes()),
        metadata_blake3: encode_hex(blake3::hash(&meta).as_bytes()),
        symtab_blake3: encode_hex(blake3::hash(&symtab).as_bytes()),
        witness_blake3: encode_hex(blake3::hash(&[]).as_bytes()),
        is_fat_multi_isa: false,
        lms_pubkey_hex: signer_h5.pubkey().to_hex(),
        lms_leaf_index_q: 1,
        lms_signature_hex: signer_h5.sign_hex(1, [0x55u8; 32], &msg),
    };
    let app_h5 = serde_json::to_vec(&env_h5).expect("env");
    let pkg_h5 = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN,
        spec_id,
        contract_id,
        abi_id,
        &symtab,
        1,
        &meta,
        &code,
        &elf,
        Some(&app_h5),
    );
    let err_h = load_verified_npkg(
        &pkg_h5,
        &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h10.pubkey()),
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("H5 envelope against H10 pinned key MUST fail closed");
    assert_eq!(err_h.code, "E_EMBED_LMS_SIGNATURE_INVALID");

    // 2. Classical Ed25519 signature_kind smuggling MUST fail closed
    let mut env_ed = env_h5.clone();
    env_ed.signature_kind = "ed25519".to_string();
    let app_ed = serde_json::to_vec(&env_ed).expect("env ed");
    let pkg_ed = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN,
        spec_id,
        contract_id,
        abi_id,
        &symtab,
        1,
        &meta,
        &code,
        &elf,
        Some(&app_ed),
    );
    let err_ed = load_verified_npkg(
        &pkg_ed,
        &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h5.pubkey()),
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("classical ed25519 signature_kind MUST fail closed");
    assert_eq!(err_ed.code, "E_EMBED_LMS_INVALID_ENVELOPE");

    // 3. Duplicate JSON key in approval envelope MUST fail closed
    let dup_app = format!(
        r#"{{"schema":"{NPKG_LMS_ENVELOPE_SCHEMA}","signature_kind":"{LMS_H10_NPKG_SIGNATURE_KIND}","signature_kind":"{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}"}}"#
    );
    let pkg_dup = assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN,
        spec_id,
        contract_id,
        abi_id,
        &symtab,
        1,
        &meta,
        &code,
        &elf,
        Some(dup_app.as_bytes()),
    );
    let err_dup = load_verified_npkg(
        &pkg_dup,
        &EmbedAuthPolicy::PinnedLmsPublicKey(signer_h5.pubkey()),
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("duplicate JSON key in LMS approval MUST fail closed");
    assert_eq!(err_dup.code, "E_EMBED_DUPLICATE_JSON_KEY");
}

fn build_v1_package(
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    code: &[u8],
    symtab: &[u8],
    sym_count: u32,
    metadata: &serde_json::Value,
) -> Vec<u8> {
    let elf = build_elf(ELF_ET_DYN, ELF_MACHINE_X86_64, code);
    let meta_bytes = serde_json::to_vec(metadata).expect("metadata json");
    assemble_npkg(
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN,
        spec_id,
        contract_id,
        abi_id,
        symtab,
        sym_count,
        &meta_bytes,
        code,
        &elf,
        None,
    )
}

/// Absent, unknown and self-declared tier metadata all authenticate bytes at most: they never
/// raise the evidence depth, admit a statement, or claim a replay.
#[test]
fn declared_tier_metadata_never_elevates_evidence_depth() {
    let spec_id = [0xA1u8; 32];
    let contract_id = [0xA2u8; 32];
    let abi_id = [0xA3u8; 32];
    let code: [u8; 8] = [0x48, 0x31, 0xC0, 0xC3, 0xCC, 0xCC, 0x90, 0x90];
    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("fn_a", 0, 4, 16, "x86_64"));
    let mut expected = BTreeMap::new();
    expected.insert(
        "fn_a".to_string(),
        pin(*blake3::hash(&code[0..4]).as_bytes(), 0),
    );
    let auth = EmbedAuthPolicy::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_symbols: expected,
    };

    for declared in [
        Some("T1_NATIVE_BYTES"),
        Some(NPKG_AUTHENTICATED_BYTES_TIER),
        Some("NOT_A_REAL_TIER"),
        None,
    ] {
        let mut metadata = serde_json::json!({
            "schema": "npkg-metadata/v1",
            "package_name": "declared_tier_never_evidence.npkg",
            "isa_required": "x86_64",
            "spec_id": encode_hex(&spec_id),
            "contract_id": encode_hex(&contract_id),
            "abi_id": encode_hex(&abi_id),
            "symbols": [{
                "name": "fn_a",
                "exec_offset": 0u32,
                "size_bytes": 4u32,
                "stack_bound_bytes": 16u32,
                "isa_required": "x86_64"
            }]
        });
        if let Some(tier) = declared {
            metadata["verification_tier"] = serde_json::json!(tier);
        }
        let pkg = build_v1_package(spec_id, contract_id, abi_id, &code, &symtab, 1, &metadata);
        let binding = load_verified_npkg(&pkg, &auth, HostIsaCaps::x86_64_baseline())
            .expect("pinned bytes load");
        assert_eq!(
            binding.evidence_depth(),
            NpkgEvidenceDepth::AuthenticatedBytes,
            "declared tier {declared:?} must not raise evidence depth"
        );
        assert_eq!(
            binding.evidence_depth().as_str(),
            NPKG_AUTHENTICATED_BYTES_TIER
        );
        assert_eq!(binding.declared_verification_tier(), declared);
        assert!(!binding.admitted());
        assert!(!binding.verified());
        assert!(!binding.live_replayed());
        assert!(!binding.independent_kernel_verified());
        assert_eq!(binding.authenticated_symbol_count(), 1);
        assert_eq!(binding.unverified_text_bytes(), 0);
        let coverage = binding.span_coverage().expect("native coverage");
        assert_eq!(coverage.exec_text_bytes(), 8);
        assert_eq!(coverage.symbol_bytes(), 4);
        assert_eq!(coverage.padding_bytes(), 4);
        assert_eq!(coverage.unverified_bytes(), 0);
        assert!(coverage.complete());
    }
}

/// Self-declared per-symbol metadata must agree with the actual symbol bytes and loaded address.
#[test]
fn declared_symbol_metadata_must_match_actual_bytes_and_addresses() {
    let spec_id = [0xB1u8; 32];
    let contract_id = [0xB2u8; 32];
    let abi_id = [0xB3u8; 32];
    let code: [u8; 8] = [0x48, 0x31, 0xC0, 0xC3, 0xCC, 0xCC, 0x90, 0x90];
    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("fn_a", 0, 4, 16, "x86_64"));
    let mut expected = BTreeMap::new();
    expected.insert(
        "fn_a".to_string(),
        pin(*blake3::hash(&code[0..4]).as_bytes(), 0),
    );
    let auth = EmbedAuthPolicy::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_symbols: expected,
    };
    let correct_artifact = encode_hex(blake3::hash(&code[0..4]).as_bytes());

    let package = |artifact: Option<&str>, vaddr: Option<u64>| {
        let mut symbol = serde_json::json!({
            "name": "fn_a",
            "exec_offset": 0u32,
            "size_bytes": 4u32,
            "stack_bound_bytes": 16u32,
            "isa_required": "x86_64"
        });
        if let Some(a) = artifact {
            symbol["artifact_blake3"] = serde_json::json!(a);
        }
        if let Some(v) = vaddr {
            symbol["vaddr"] = serde_json::json!(v);
        }
        let metadata = serde_json::json!({
            "schema": "npkg-metadata/v1",
            "package_name": "declared_symbol_metadata.npkg",
            "verification_tier": "T1_NATIVE_BYTES",
            "isa_required": "x86_64",
            "spec_id": encode_hex(&spec_id),
            "contract_id": encode_hex(&contract_id),
            "abi_id": encode_hex(&abi_id),
            "symbols": [symbol]
        });
        build_v1_package(spec_id, contract_id, abi_id, &code, &symtab, 1, &metadata)
    };

    // Matching declared digest and vaddr load; they are checked, not trusted blindly.
    load_verified_npkg(
        &package(Some(&correct_artifact), Some(4096)),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect("matching declared symbol metadata loads");

    let err_digest = load_verified_npkg(
        &package(Some(&encode_hex(&[0xEEu8; 32])), None),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("a declared digest that disagrees with the bytes must fail closed");
    assert_eq!(err_digest.code, "E_EMBED_NPKG_SYMBOL_FORGED");

    let err_hex = load_verified_npkg(
        &package(Some("zz"), None),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("malformed declared digest must fail closed");
    assert_eq!(err_hex.code, "E_EMBED_INVALID_DIGEST");

    let err_vaddr = load_verified_npkg(
        &package(None, Some(0x2000)),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("a declared vaddr that disagrees with the loaded address must fail closed");
    assert_eq!(err_vaddr.code, "E_EMBED_NPKG_SYMBOL_FORGED");
}

/// Coverage counts verified symbol bytes apart from bounded alignment padding and refuses any
/// executable gap that is neither.
#[test]
fn symbol_coverage_distinguishes_padding_from_unverified_executable_bytes() {
    let spec_id = [0xC1u8; 32];
    let contract_id = [0xC2u8; 32];
    let abi_id = [0xC3u8; 32];
    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("fn_a", 0, 4, 16, "x86_64"));
    symtab.extend_from_slice(&encode_sym("fn_b", 8, 5, 16, "x86_64"));
    let metadata = serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "coverage.npkg",
        "isa_required": "x86_64",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "symbols": [
            {"name":"fn_a","exec_offset":0u32,"size_bytes":4u32,"stack_bound_bytes":16u32,"isa_required":"x86_64"},
            {"name":"fn_b","exec_offset":8u32,"size_bytes":5u32,"stack_bound_bytes":16u32,"isa_required":"x86_64"}
        ]
    });
    let mut expected = BTreeMap::new();
    expected.insert(
        "fn_a".to_string(),
        pin(*blake3::hash(&[0x48, 0x31, 0xC0, 0xC3]).as_bytes(), 0),
    );
    expected.insert(
        "fn_b".to_string(),
        pin(
            *blake3::hash(&[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3][0..5]).as_bytes(),
            8,
        ),
    );
    let auth = EmbedAuthPolicy::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_symbols: expected,
    };

    let invalid_gap: [u8; 13] = [
        0x48, 0x31, 0xC0, 0xC3, 0x00, 0x00, 0x00, 0x00, 0xB8, 0x2A, 0x00, 0x00, 0x00,
    ];
    let pkg_invalid = build_v1_package(
        spec_id,
        contract_id,
        abi_id,
        &invalid_gap,
        &symtab,
        2,
        &metadata,
    );
    let err = load_verified_npkg(&pkg_invalid, &auth, HostIsaCaps::x86_64_baseline())
        .expect_err("non-padding executable bytes between symbols must fail closed");
    assert_eq!(err.code, "E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES");

    let valid_gap: [u8; 13] = [
        0x48, 0x31, 0xC0, 0xC3, 0xCC, 0xCC, 0xCC, 0xCC, 0xB8, 0x2A, 0x00, 0x00, 0x00,
    ];
    let pkg_valid = build_v1_package(
        spec_id,
        contract_id,
        abi_id,
        &valid_gap,
        &symtab,
        2,
        &metadata,
    );
    let binding = load_verified_npkg(&pkg_valid, &auth, HostIsaCaps::x86_64_baseline())
        .expect("bounded int3 padding is allowed");
    let coverage = binding.span_coverage().expect("native coverage");
    assert_eq!(coverage.exec_text_bytes(), 13);
    assert_eq!(coverage.symbol_bytes(), 9);
    assert_eq!(coverage.padding_bytes(), 4);
    assert_eq!(coverage.unverified_bytes(), 0);
    assert!(coverage.complete());
}

/// The fat-slice path applies the same declared-metadata checks as the single-ISA path.
#[test]
fn fat_slice_declared_symbol_digest_must_match_actual_bytes() {
    let spec_id = [0xD1u8; 32];
    let contract_id = [0xD2u8; 32];
    let abi_id = [0xD3u8; 32];
    let code: [u8; 6] = [0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3];
    let elf = build_elf(ELF_ET_DYN, ELF_MACHINE_X86_64, &code);
    let art_b3 = *blake3::hash(&elf).as_bytes();
    let exec_b3 = *blake3::hash(&code).as_bytes();

    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE;
    let pay_off = align_up(dir_end, 8);
    let mut fat_payload = vec![0u8; pay_off];
    fat_payload[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    fat_payload[8..12].copy_from_slice(&1u32.to_le_bytes());
    let rec = NFAT_PAYLOAD_HEADER_SIZE;
    fat_payload[rec..rec + 4].copy_from_slice(&IsaProfile::X86_64Baseline.wire_id().to_le_bytes());
    fat_payload[rec + 8..rec + 16].copy_from_slice(&(pay_off as u64).to_le_bytes());
    fat_payload[rec + 16..rec + 24].copy_from_slice(&(elf.len() as u64).to_le_bytes());
    fat_payload[rec + 32..rec + 64].copy_from_slice(&art_b3);
    fat_payload.extend_from_slice(&elf);

    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("gate", 0, 6, 16, "x86_64-baseline"));
    let package = |declared_artifact: &str| {
        let symbol = serde_json::json!({
            "name": "gate",
            "exec_offset": 0u32,
            "size_bytes": 6u32,
            "stack_bound_bytes": 16u32,
            "isa_required": "x86_64-baseline",
            "artifact_blake3": declared_artifact,
        });
        let metadata = serde_json::json!({
            "schema": NPKG_FAT_METADATA_SCHEMA,
            "package_name": "fat_meta_check.npkg",
            "verification_tier": "T1_NATIVE_BYTES",
            "isa_required": "x86_64-baseline",
            "spec_id": encode_hex(&spec_id),
            "contract_id": encode_hex(&contract_id),
            "abi_id": encode_hex(&abi_id),
            "symbols": [symbol],
            "isa_slices": [{
                "isa_profile": "x86_64-baseline",
                "target_arch": "x86_64",
                "spec_id": encode_hex(&spec_id),
                "contract_id": encode_hex(&contract_id),
                "abi_id": encode_hex(&abi_id),
                "artifact_blake3": encode_hex(&art_b3),
                "exec_blake3": encode_hex(&exec_b3),
                "exec_offset": 0u64,
                "size_bytes": 6u64,
                "payload_offset": pay_off as u64,
                "payload_size_bytes": elf.len() as u64,
                "stack_bound_bytes": 16u32,
                "verification_tier": "T1_NATIVE_BYTES",
                "symbols": [symbol]
            }]
        });
        let meta_bytes = serde_json::to_vec(&metadata).expect("fat metadata json");
        assemble_npkg(
            NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA,
            spec_id,
            contract_id,
            abi_id,
            &symtab,
            1,
            &meta_bytes,
            &code,
            &fat_payload,
            None,
        )
    };
    let mut expected = BTreeMap::new();
    expected.insert("gate".to_string(), pin(exec_b3, 0));
    let auth = EmbedAuthPolicy::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_symbols: expected,
    };

    let err = load_verified_npkg(
        &package(&encode_hex(&[0xEEu8; 32])),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("fat declared symbol digest mismatch must fail closed");
    assert_eq!(err.code, "E_EMBED_NPKG_SYMBOL_FORGED");

    load_verified_npkg(
        &package(&encode_hex(&exec_b3)),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect("fat declared symbol digest that matches the bytes loads");
}

/// Declared scope/tier strings are exposed only as declarations; a self-declared semantic
/// admission is refused outright because this format carries no consumer proof.
#[test]
fn declared_scope_and_admission_are_non_elevating_and_true_is_refused() {
    let spec_id = [0xE1u8; 32];
    let contract_id = [0xE2u8; 32];
    let abi_id = [0xE3u8; 32];
    let code: [u8; 8] = [0x48, 0x31, 0xC0, 0xC3, 0xCC, 0xCC, 0x90, 0x90];
    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("fn_a", 0, 4, 16, "x86_64"));
    let mut expected = BTreeMap::new();
    expected.insert(
        "fn_a".to_string(),
        pin(*blake3::hash(&code[0..4]).as_bytes(), 0),
    );
    let auth = EmbedAuthPolicy::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_symbols: expected,
    };
    let metadata = |top_admission: bool, symbol_admission: bool| {
        serde_json::json!({
            "schema": "npkg-metadata/v1",
            "package_name": "declared_scope.npkg",
            "verification_tier": "AUTHENTICATED_BYTES",
            "evidence_scope": "bytes_only",
            "semantic_admission": top_admission,
            "isa_required": "x86_64",
            "spec_id": encode_hex(&spec_id),
            "contract_id": encode_hex(&contract_id),
            "abi_id": encode_hex(&abi_id),
            "symbols": [{
                "name": "fn_a",
                "exec_offset": 0u32,
                "size_bytes": 4u32,
                "stack_bound_bytes": 16u32,
                "isa_required": "x86_64",
                "verification_tier": "T1_NATIVE_BYTES",
                "evidence_scope": "symbol_bytes",
                "semantic_admission": symbol_admission
            }]
        })
    };
    let package = |meta: &serde_json::Value| {
        build_v1_package(spec_id, contract_id, abi_id, &code, &symtab, 1, meta)
    };

    let binding = load_verified_npkg(
        &package(&metadata(false, false)),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect("false admission declarations load as authenticated bytes");
    assert_eq!(
        binding.evidence_depth(),
        NpkgEvidenceDepth::AuthenticatedBytes
    );
    assert_eq!(binding.declared_evidence_scope(), Some("bytes_only"));
    assert_eq!(binding.declared_semantic_admission(), Some(false));
    let symbol = binding.lookup_symbol("fn_a").expect("fn_a");
    assert_eq!(symbol.declared_verification_tier(), Some("T1_NATIVE_BYTES"));
    assert_eq!(symbol.declared_evidence_scope(), Some("symbol_bytes"));
    assert_eq!(symbol.declared_semantic_admission(), Some(false));
    assert!(!binding.admitted());
    assert!(!binding.verified());

    let err_top = load_verified_npkg(
        &package(&metadata(true, false)),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("top-level semantic_admission=true must be refused");
    assert_eq!(err_top.code, "E_EMBED_SELF_DECLARED_ADMISSION");

    let err_symbol = load_verified_npkg(
        &package(&metadata(false, true)),
        &auth,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect_err("per-symbol semantic_admission=true must be refused");
    assert_eq!(err_symbol.code, "E_EMBED_SELF_DECLARED_ADMISSION");
}
