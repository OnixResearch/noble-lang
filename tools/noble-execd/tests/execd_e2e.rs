#![forbid(unsafe_code)]
//! Live end-to-end integration tests, 5+ fail-closed tamper/wrong-key controls,
//! and warm-exec vs stock-ELF latency benchmark for `noble-execd` and `noble-exec`.

use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};

use noble_execd::cache::{FsVerityMode, VerifyMode};
use noble_execd::client;
use noble_execd::daemon::{self, Config};
use noble_execd::error;
use noble_pcc::pqc_lms::{
    encode_hex, shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};
use noble_pcc_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
    EV_CURRENT, PF_R, PF_W, PF_X,
};
use noble_witness_check::{
    canonical_boundary_package_signing_message, BoundaryPackageSigningInputs,
    UntrustedBoundaryPackageLmsEnvelope, BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, FLAG_ELF_DYN,
    FLAG_HAS_APPROVAL, FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC,
    NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION,
};

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

/// 64-byte freestanding position-independent x86_64 Linux executable (`_start`):
/// reads `argc` from `[rsp]`, writes `"NOBLE_OK_ARGC=<digit>\n"` to stdout via `SYS_write`,
/// and exits 0 via `SYS_exit_group(0)`. Zero libc, zero relocations, zero `PT_INTERP`.
const X86_64_EXEC_START_CODE: [u8; 64] = [
    0x4c, 0x8b, 0x04, 0x24, // mov r8, [rsp]
    0x41, 0x80, 0xc0, 0x30, // add r8b, '0'
    0x48, 0xb8, b'_', b'A', b'R', b'G', b'C', b'=', b'0', b'\n', // mov rax, "_ARGC=0\n"
    0x50, // push rax
    0x48, 0xb8, b'N', b'O', b'B', b'L', b'E', b'_', b'O', b'K', // mov rax, "NOBLE_OK"
    0x50, // push rax
    0x44, 0x88, 0x44, 0x24, 0x0e, // mov [rsp + 14], r8b
    0xb8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1 (SYS_write)
    0xbf, 0x01, 0x00, 0x00, 0x00, // mov edi, 1 (stdout)
    0x48, 0x89, 0xe6, // mov rsi, rsp
    0xba, 0x10, 0x00, 0x00, 0x00, // mov edx, 16
    0x0f, 0x05, // syscall
    0xb8, 0xe7, 0x00, 0x00, 0x00, // mov eax, 231 (SYS_exit_group)
    0x31, 0xff, // xor edi, edi
    0x0f, 0x05, // syscall
];

/// 4-byte pure library kernel (`lea eax, [rdi + rsi]; ret`).
const X86_64_LIB_ADD_CODE: [u8; 4] = [0x8d, 0x04, 0x37, 0xc3];

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-execd-e2e-{tag}-{pid}-{seq}"));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }

    fn join(&self, name: &str) -> std::path::PathBuf {
        self.path.join(name)
    }

    fn write(&self, name: &str, bytes: &[u8]) -> std::path::PathBuf {
        let p = self.join(name);
        std::fs::write(&p, bytes).expect("write test fixture");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// Deterministic test-only SP 800-208 `LMS_SHAKE_M32_H5` signer built on public `pqc_lms`.
struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsSigner {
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
            let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let i_u16 = u16::try_from(i).expect("fits");
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                let start = 22 + i * 32;
                kc_buf[start..start + 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let mut leaf_buf = [0u8; 54];
            leaf_buf[0..16].copy_from_slice(&tree_i);
            leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
            leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_buf[22..54].copy_from_slice(&kc);
            nodes[usize::try_from(LMS_MAX_LEAVES + q).expect("fits")] = shake256_32(&leaf_buf);
        }
        for r in (1..usize::try_from(LMS_MAX_LEAVES).expect("fits")).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&u32::try_from(r).expect("fits").to_be_bytes());
            buf[20..22].copy_from_slice(&LMS_D_INTR);
            buf[22..54].copy_from_slice(&nodes[2 * r]);
            buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&buf);
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS pubkey")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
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
            let i_u16 = u16::try_from(i).expect("fits");
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node = usize::try_from(LMS_MAX_LEAVES + q).expect("fits");
        for _ in 0..LMS_TREE_HEIGHT {
            sig.extend_from_slice(&self.nodes[node ^ 1]);
            node >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS sig")
    }
}

/// Build a freestanding, W^X-clean `ET_DYN` ELF64 (zero `PT_INTERP`, zero `DT_NEEDED`,
/// zero relocations, 0 unverified RX bytes) with optional executable `e_entry`.
fn build_clean_et_dyn_elf(sym_name: &str, code_bytes: &[u8], entry_vaddr: u64) -> Vec<u8> {
    let exec_sz = code_bytes.len() as u64;
    let mut img = vec![0u8; 0x3000];

    let dynstr_off = 0x400usize;
    img[dynstr_off] = 0;
    img[dynstr_off + 1..dynstr_off + 1 + sym_name.len()].copy_from_slice(sym_name.as_bytes());
    img[dynstr_off + 1 + sym_name.len()] = 0;
    let strsz = (sym_name.len() + 2) as u64;

    let sym1 = 0x500 + 24;
    img[sym1..sym1 + 4].copy_from_slice(&1u32.to_le_bytes());
    img[sym1 + 4] = 0x12; // STB_GLOBAL | STT_FUNC
    img[sym1 + 6..sym1 + 8].copy_from_slice(&3u16.to_le_bytes());
    img[sym1 + 8..sym1 + 16].copy_from_slice(&0x1000u64.to_le_bytes());
    img[sym1 + 16..sym1 + 24].copy_from_slice(&exec_sz.to_le_bytes());

    let hash_off = 0x600usize;
    img[hash_off..hash_off + 4].copy_from_slice(&1u32.to_le_bytes());
    img[hash_off + 4..hash_off + 8].copy_from_slice(&2u32.to_le_bytes());
    img[hash_off + 8..hash_off + 12].copy_from_slice(&1u32.to_le_bytes());

    let dyn_entries: [(i64, u64); 6] = [
        (4, 0x600),
        (5, 0x400),
        (6, 0x500),
        (10, strsz),
        (11, 24),
        (0, 0),
    ];
    for (i, (tag, val)) in dyn_entries.iter().enumerate() {
        let p = 0x700 + i * 16;
        img[p..p + 8].copy_from_slice(&tag.to_le_bytes());
        img[p + 8..p + 16].copy_from_slice(&val.to_le_bytes());
    }

    img[0x1000..0x1000 + code_bytes.len()].copy_from_slice(code_bytes);

    let phdrs: [(u32, u32, u64, u64, u64, u64); 4] = [
        (1, PF_R, 0, 0, 0x1000, 0x1000),
        (1, PF_R | PF_X, 0x1000, 0x1000, exec_sz, 0x1000),
        (2, PF_R, 0x700, 0x700, 0x100, 8),
        (0x6474_e551, PF_R | PF_W, 0, 0, 0, 16),
    ];

    img[0..4].copy_from_slice(&ELF_MAGIC);
    img[4] = ELFCLASS64;
    img[5] = ELFDATA2LSB;
    img[6] = EV_CURRENT;
    img[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    img[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    img[20..24].copy_from_slice(&u32::from(EV_CURRENT).to_le_bytes());
    img[24..32].copy_from_slice(&entry_vaddr.to_le_bytes());
    img[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
    img[40..48].copy_from_slice(&0x2000u64.to_le_bytes());
    img[52..54].copy_from_slice(&u16::try_from(ELF64_EHDR_SIZE).expect("fits").to_le_bytes());
    img[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    img[56..58].copy_from_slice(&u16::try_from(phdrs.len()).expect("fits").to_le_bytes());
    img[58..60].copy_from_slice(&64u16.to_le_bytes());
    img[60..62].copy_from_slice(&5u16.to_le_bytes());
    img[62..64].copy_from_slice(&4u16.to_le_bytes());

    for (idx, (p_type, p_flags, p_off, p_vaddr, p_sz, p_align)) in phdrs.iter().enumerate() {
        let b = ELF64_EHDR_SIZE + idx * usize::from(ELF64_PHENTSIZE);
        img[b..b + 4].copy_from_slice(&p_type.to_le_bytes());
        img[b + 4..b + 8].copy_from_slice(&p_flags.to_le_bytes());
        img[b + 8..b + 16].copy_from_slice(&p_off.to_le_bytes());
        img[b + 16..b + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        img[b + 24..b + 32].copy_from_slice(&p_vaddr.to_le_bytes());
        img[b + 32..b + 40].copy_from_slice(&p_sz.to_le_bytes());
        img[b + 40..b + 48].copy_from_slice(&p_sz.to_le_bytes());
        img[b + 48..b + 56].copy_from_slice(&p_align.to_le_bytes());
    }

    let shstrtab = b"\0.dynsym\0.dynstr\0.text\0.shstrtab\0";
    img[0x2400..0x2400 + shstrtab.len()].copy_from_slice(shstrtab);
    let shdrs: [(usize, u32, u32, u64, u64, u64, u64, u32, u32, u64, u64); 4] = [
        (1, 1, 11, 2, 0x500, 0x500, 48, 2, 1, 8, 24),
        (2, 9, 3, 2, 0x400, 0x400, strsz, 0, 0, 1, 0),
        (3, 17, 1, 6, 0x1000, 0x1000, exec_sz, 0, 0, 16, 0),
        (4, 23, 3, 0, 0, 0x2400, shstrtab.len() as u64, 0, 0, 1, 0),
    ];
    for (idx, name, ty, flags, addr, off, sz, link, info, align, entsz) in shdrs {
        let p = 0x2000 + idx * 64;
        img[p..p + 4].copy_from_slice(&name.to_le_bytes());
        img[p + 4..p + 8].copy_from_slice(&ty.to_le_bytes());
        img[p + 8..p + 16].copy_from_slice(&flags.to_le_bytes());
        img[p + 16..p + 24].copy_from_slice(&addr.to_le_bytes());
        img[p + 24..p + 32].copy_from_slice(&off.to_le_bytes());
        img[p + 32..p + 40].copy_from_slice(&sz.to_le_bytes());
        img[p + 40..p + 44].copy_from_slice(&link.to_le_bytes());
        img[p + 44..p + 48].copy_from_slice(&info.to_le_bytes());
        img[p + 48..p + 56].copy_from_slice(&align.to_le_bytes());
        img[p + 56..p + 64].copy_from_slice(&entsz.to_le_bytes());
    }
    img
}

struct BuiltNpkg {
    bytes: Vec<u8>,
    elf_bytes: Vec<u8>,
    artifact_blake3: String,
    exec_text_off: u64,
    exec_text_len: u64,
    exec_text_blake3: String,
    header_blake3: String,
    payload_off: usize,
    approval_off: usize,
    approval_len: usize,
}

fn align_up(val: usize, align: usize) -> usize {
    let rem = val % align;
    if rem == 0 { val } else { val + (align - rem) }
}

fn rehash_npkg_header(buf: &mut [u8]) {
    let h = blake3::hash(&buf[0..NPKG_HEADER_HASH_COVERED]);
    buf[480..512].copy_from_slice(h.as_bytes());
}

fn build_signed_npkg(
    signer: &TestLmsSigner,
    leaf_q: u32,
    tag: &str,
    sym_name: &str,
    code_bytes: &[u8],
    entry_vaddr: u64,
) -> BuiltNpkg {
    let elf_bytes = build_clean_et_dyn_elf(sym_name, code_bytes, entry_vaddr);
    let spec_id = *blake3::hash(format!("execd-spec:{tag}").as_bytes()).as_bytes();
    let contract_id = *blake3::hash(format!("execd-contract:{tag}").as_bytes()).as_bytes();
    let abi_id = *blake3::hash(format!("execd-abi:{tag}").as_bytes()).as_bytes();
    let dossier_b3 = *blake3::hash(format!("execd-dossier:{tag}").as_bytes()).as_bytes();
    let so_b3 = *blake3::hash(&elf_bytes).as_bytes();
    let sym_text_b3 = *blake3::hash(code_bytes).as_bytes();
    let impl_cert_b3 = *blake3::hash(format!("execd-cert:{tag}").as_bytes()).as_bytes();
    let merkle_v2_b3 = *blake3::hash(format!("execd-merkle:{tag}").as_bytes()).as_bytes();
    let rcpt_b3 = *blake3::hash(format!("execd-rcpt:{tag}").as_bytes()).as_bytes();
    let claim_id = *blake3::hash(format!("execd-claim:{tag}").as_bytes()).as_bytes();

    let inputs = BoundaryPackageSigningInputs {
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3: dossier_b3,
        so_blake3: so_b3,
        impl_cert_blake3: impl_cert_b3,
        merkle_v2_blake3: merkle_v2_b3,
        static_stack_bound_bytes: 64,
        receipt_blake3: rcpt_b3,
        symbol_text_blake3: sym_text_b3,
        claim_id,
    };
    let signing_msg = canonical_boundary_package_signing_message(&inputs);
    let sig = signer.sign(leaf_q, [0x42u8; 32], &signing_msg);
    let envelope = UntrustedBoundaryPackageLmsEnvelope {
        schema: BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA.to_string(),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        dossier_blake3: encode_hex(&dossier_b3),
        so_blake3: encode_hex(&so_b3),
        impl_cert_blake3: encode_hex(&impl_cert_b3),
        merkle_v2_blake3: encode_hex(&merkle_v2_b3),
        static_stack_bound_bytes: 64,
        receipt_blake3: encode_hex(&rcpt_b3),
        symbol_text_blake3: encode_hex(&sym_text_b3),
        claim_id: encode_hex(&claim_id),
        lms_signature_hex: sig.to_hex(),
    };
    let approval_bytes = serde_json::to_vec(&serde_json::json!({
        "schema": envelope.schema,
        "signature_kind": envelope.signature_kind,
        "spec_id": envelope.spec_id,
        "contract_id": envelope.contract_id,
        "abi_id": envelope.abi_id,
        "dossier_blake3": envelope.dossier_blake3,
        "so_blake3": envelope.so_blake3,
        "impl_cert_blake3": envelope.impl_cert_blake3,
        "merkle_v2_blake3": envelope.merkle_v2_blake3,
        "static_stack_bound_bytes": envelope.static_stack_bound_bytes,
        "receipt_blake3": envelope.receipt_blake3,
        "symbol_text_blake3": envelope.symbol_text_blake3,
        "claim_id": envelope.claim_id,
        "lms_signature_hex": envelope.lms_signature_hex,
    }))
    .expect("serialize approval");

    let mut symtab_bytes = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
    symtab_bytes[..sym_name.len()].copy_from_slice(sym_name.as_bytes());
    symtab_bytes[64..68].copy_from_slice(&0u32.to_le_bytes());
    symtab_bytes[68..72].copy_from_slice(&u32::try_from(code_bytes.len()).expect("fits").to_le_bytes());
    symtab_bytes[72..76].copy_from_slice(&64u32.to_le_bytes());
    let isa = b"x86_64";
    symtab_bytes[80..80 + isa.len()].copy_from_slice(isa);

    let metadata_json = serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": format!("{tag}.npkg"),
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "text_vaddr": 0x1000u64,
        "symbols": [{
            "name": sym_name,
            "vaddr": 0x1000u64,
            "exec_offset": 0u32,
            "size_bytes": code_bytes.len(),
            "stack_bound_bytes": 64u32,
            "isa_required": "x86_64",
        }],
    });
    let metadata_bytes = serde_json::to_vec(&metadata_json).expect("serialize metadata");

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len();
    out.extend_from_slice(&symtab_bytes);

    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(&metadata_bytes);

    let page_sz = usize::try_from(NPKG_PAGE_SIZE).expect("page size");
    let exec_text_off = align_up(out.len(), page_sz);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(code_bytes);

    let payload_off = align_up(out.len(), page_sz);
    out.resize(payload_off, 0);
    out.extend_from_slice(&elf_bytes);

    let approval_off = align_up(out.len(), 8);
    out.resize(approval_off, 0);
    out.extend_from_slice(&approval_bytes);

    let flags = FLAG_HAS_EXEC_TEXT | FLAG_HAS_APPROVAL | FLAG_ELF_DYN;
    let symtab_b3 = *blake3::hash(&symtab_bytes).as_bytes();
    let metadata_b3 = *blake3::hash(&metadata_bytes).as_bytes();
    let witness_b3 = *blake3::hash(b"").as_bytes();
    let approval_b3 = *blake3::hash(&approval_bytes).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC);
    out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&so_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&1u32.to_le_bytes());
    out[156..160].copy_from_slice(&u32::try_from(NPKG_SYMTAB_ENTRY_SIZE).expect("u32").to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(elf_bytes.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());
    // witness_off=0, witness_len=0
    out[224..232].copy_from_slice(&(approval_off as u64).to_le_bytes());
    out[232..240].copy_from_slice(&(approval_bytes.len() as u64).to_le_bytes());
    let total_len_u64 = out.len() as u64;
    out[240..248].copy_from_slice(&total_len_u64.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&metadata_b3);
    out[320..352].copy_from_slice(&so_b3);
    out[352..384].copy_from_slice(&sym_text_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&approval_b3);
    rehash_npkg_header(&mut out);

    let header_blake3 = encode_hex(&out[480..512]);
    BuiltNpkg {
        bytes: out,
        elf_bytes,
        artifact_blake3: encode_hex(&so_b3),
        exec_text_off: exec_text_off as u64,
        exec_text_len: code_bytes.len() as u64,
        exec_text_blake3: encode_hex(&sym_text_b3),
        header_blake3,
        payload_off,
        approval_off,
        approval_len: approval_bytes.len(),
    }
}

fn spawn_test_daemon(
    dir: &TempDir,
    pubkey: LmsPublicKey,
    verify_mode: VerifyMode,
) -> (daemon::Handle, std::path::PathBuf, std::path::PathBuf) {
    let sock = dir.join("execd.sock");
    let cache = dir.join("cache");
    let handle = daemon::spawn(Config {
        socket_path: sock.clone(),
        cache_dir: cache.clone(),
        pubkey,
        live_replay: None,
        fsverity_mode: FsVerityMode::Auto,
        fsverity_bin: None,
        cache_verify_mode: verify_mode,
        socket_mode: 0o600,
        allowed_npkg_roots: Vec::new(),
        max_in_flight_bytes: daemon::DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES,
    })
    .expect("spawn test noble-execd");
    (handle, sock, cache)
}

fn count_cached_elfs(cache_dir: &std::path::Path) -> usize {
    std::fs::read_dir(cache_dir)
        .expect("read cache dir")
        .filter_map(Result::ok)
        .filter(|e| e.path().extension().and_then(|s| s.to_str()) == Some("elf"))
        .count()
}

fn median_us(samples: &mut [u128]) -> f64 {
    samples.sort_unstable();
    let mid = samples.len() / 2;
    if samples.len() % 2 == 1 {
        (samples[mid] as f64) / 1000.0
    } else {
        ((samples[mid - 1] + samples[mid]) as f64) / 2000.0
    }
}

#[test]
fn e2e_cold_and_warm_exec_plus_argv_forwarding_and_cache_stats() {
    let dir = TempDir::new("cold-warm-exec");
    let signer = TestLmsSigner::from_seed([0x11u8; 16], *blake3::hash(b"execd-key-1").as_bytes());
    let (_daemon, sock, cache_dir) =
        spawn_test_daemon(&dir, signer.public_key(), VerifyMode::Rehash);

    let health = client::request_health(&sock).expect("health RPC");
    assert_eq!(health.status, "ok");
    assert!(!health.is_require_replayed);

    let built = build_signed_npkg(&signer, 0, "hello-exec", "_start", &X86_64_EXEC_START_CODE, 0x1000);
    let npkg_path = dir.write("hello.npkg", &built.bytes);

    // 1. Cold execution via noble-exec --socket
    let cold_out = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .arg("--socket")
        .arg(&sock)
        .arg(&npkg_path)
        .output()
        .expect("spawn noble-exec cold");
    assert!(
        cold_out.status.success(),
        "cold noble-exec failed: stdout=`{}` stderr=`{}`",
        String::from_utf8_lossy(&cold_out.stdout),
        String::from_utf8_lossy(&cold_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&cold_out.stdout), "NOBLE_OK_ARGC=1\n");

    let cached_elf = cache_dir.join(format!("{}.elf", built.artifact_blake3));
    assert!(cached_elf.exists(), "cached ELF must exist at {}", cached_elf.display());
    let meta = std::fs::symlink_metadata(&cached_elf).expect("stat cached ELF");
    assert_eq!(meta.mode() & 0o777, 0o500, "cached ELF must be 0o500 read-only exec");
    assert_eq!(
        blake3::hash(&std::fs::read(&cached_elf).expect("read cached elf")).to_hex().as_str(),
        built.artifact_blake3
    );

    let st1 = client::request_cache_status(&sock).expect("cache status after cold");
    assert_eq!(st1.verifications_total, 1);
    assert_eq!(st1.cache_misses, 1);
    assert_eq!(st1.cache_hits, 0);
    assert_eq!(st1.exec_admissions_total, 1);
    assert_eq!(st1.cached_entries, 1);

    // 2. Warm execution via NOBLE_EXECD_SOCKET env var + 2 forwarded user arguments
    let warm_out = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .env(noble_execd::SOCKET_ENV_VAR, &sock)
        .arg(&npkg_path)
        .arg("arg-one")
        .arg("arg-two")
        .output()
        .expect("spawn noble-exec warm");
    assert!(
        warm_out.status.success(),
        "warm noble-exec failed: stderr=`{}`",
        String::from_utf8_lossy(&warm_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&warm_out.stdout),
        "NOBLE_OK_ARGC=3\n",
        "noble-exec must forward argv[1..] to cached ELF"
    );

    let st2 = client::request_cache_status(&sock).expect("cache status after warm");
    assert_eq!(st2.verifications_total, 1, "warm hit MUST do 0 extra verifications");
    assert_eq!(st2.cache_misses, 1);
    assert_eq!(st2.cache_hits, 1);
    assert_eq!(st2.exec_admissions_total, 2);

    // 3. Second warm execution -> cache_hits == 2, verifications_total still 1
    let warm_out2 = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .arg("--socket")
        .arg(&sock)
        .arg(&npkg_path)
        .arg("only-one")
        .output()
        .expect("spawn noble-exec warm 2");
    assert!(warm_out2.status.success());
    assert_eq!(String::from_utf8_lossy(&warm_out2.stdout), "NOBLE_OK_ARGC=2\n");
    let st3 = client::request_cache_status(&sock).expect("cache status after warm 2");
    assert_eq!(st3.verifications_total, 1);
    assert_eq!(st3.cache_hits, 2);
}

#[test]
fn e2e_library_admit_rpc_and_non_exec_library_rejected_for_exec() {
    let dir = TempDir::new("library-admit");
    let signer = TestLmsSigner::from_seed([0x22u8; 16], *blake3::hash(b"execd-key-lib").as_bytes());
    let (_daemon, sock, _cache_dir) =
        spawn_test_daemon(&dir, signer.public_key(), VerifyMode::Rehash);

    let lib_built = build_signed_npkg(&signer, 1, "lib-add", "noble_test_add", &X86_64_LIB_ADD_CODE, 0);
    let lib_path = dir.write("libnoble_test.npkg", &lib_built.bytes);

    let admitted = client::request_library_admit(&sock, &lib_path).expect("LibraryAdmit must succeed");
    assert!(admitted.is_authenticated);
    assert!(admitted.is_execution_authorized);
    assert!(!admitted.is_live_replayed);
    assert!(!admitted.is_independent_kernel_verified);
    assert!(!admitted.is_cache_hit);
    assert_eq!(admitted.exec_text_off, lib_built.exec_text_off);
    assert_eq!(admitted.exec_text_len, lib_built.exec_text_len);
    assert_eq!(admitted.exec_text_blake3, lib_built.exec_text_blake3);
    assert_eq!(admitted.header_blake3, lib_built.header_blake3);
    assert_eq!(admitted.artifact_blake3, lib_built.artifact_blake3);
    assert_eq!(admitted.executable_entry_vaddr, None);
    assert!(std::path::Path::new(&admitted.payload_cache_path).exists());

    let parsed_symtab: serde_json::Value =
        serde_json::from_str(&admitted.symtab_json).expect("symtab_json must be valid JSON");
    assert_eq!(parsed_symtab.as_array().expect("array").len(), 1);
    assert_eq!(parsed_symtab[0]["name"], "noble_test_add");
    assert_eq!(parsed_symtab[0]["offset"], 0);
    assert_eq!(parsed_symtab[0]["size"], 4);
    assert_eq!(parsed_symtab[0]["vaddr"], 0x1000);

    // Warm LibraryAdmit returns cache_hit=true with 0 extra verifications
    let admitted_warm = client::request_library_admit(&sock, &lib_path).expect("warm LibraryAdmit");
    assert!(admitted_warm.is_cache_hit);
    let st = client::request_cache_status(&sock).expect("status");
    assert_eq!(st.verifications_total, 1);
    assert_eq!(st.cache_hits, 1);
    assert_eq!(st.library_admissions_total, 2);

    // ExecAdmit on a non-executable library (e_entry == 0) MUST fail closed!
    let exec_err = client::request_exec_admit(&sock, &lib_path)
        .expect_err("ExecAdmit must reject e_entry==0 library .npkg");
    assert_eq!(exec_err.code(), error::E_NOT_EXECUTABLE);
}

#[test]
fn e2e_five_fail_closed_tamper_and_wrong_pubkey_controls() {
    let dir = TempDir::new("five-neg-controls");
    let pinned_signer = TestLmsSigner::from_seed([0x33u8; 16], *blake3::hash(b"pinned-root").as_bytes());
    let wrong_signer = TestLmsSigner::from_seed([0x44u8; 16], *blake3::hash(b"rogue-root").as_bytes());
    let (_daemon, sock, cache_dir) =
        spawn_test_daemon(&dir, pinned_signer.public_key(), VerifyMode::Rehash);

    let good = build_signed_npkg(&pinned_signer, 2, "tamper-base", "_start", &X86_64_EXEC_START_CODE, 0x1000);

    // Control 1: 1-bit header tamper
    let mut hdr_tamper = good.bytes.clone();
    hdr_tamper[12] ^= 0x01;
    let p_hdr = dir.write("tamper_header.npkg", &hdr_tamper);

    // Control 2: 1-bit exec_text tamper
    let mut text_tamper = good.bytes.clone();
    text_tamper[usize::try_from(good.exec_text_off).expect("fits")] ^= 0x01;
    let p_text = dir.write("tamper_exec_text.npkg", &text_tamper);

    // Control 3: 1-bit payload tamper
    let mut payload_tamper = good.bytes.clone();
    payload_tamper[good.payload_off + 0x1000] ^= 0x01;
    let p_payload = dir.write("tamper_payload.npkg", &payload_tamper);

    // Control 4: 1-bit approval LMS signature tamper (with recomputed approval_blake3 & header_blake3
    // so container hashes pass and SP 800-208 LMS verification itself catches the 1-bit flip!)
    let mut approval_tamper = good.bytes.clone();
    let app_slice = &mut approval_tamper[good.approval_off..good.approval_off + good.approval_len];
    let app_str = std::str::from_utf8(app_slice).expect("utf8 approval").to_string();
    let sig_pos = app_str.find("\"lms_signature_hex\":\"").expect("sig field") + "\"lms_signature_hex\":\"".len();
    let orig_ch = app_slice[sig_pos];
    app_slice[sig_pos] = if orig_ch == b'0' { b'1' } else { b'0' };
    let new_app_b3 = *blake3::hash(app_slice).as_bytes();
    approval_tamper[416..448].copy_from_slice(&new_app_b3);
    rehash_npkg_header(&mut approval_tamper);
    let p_approval = dir.write("tamper_approval_lms.npkg", &approval_tamper);

    // Control 5: Validly signed .npkg under a WRONG (unpinned) SP 800-208 LMS root pubkey
    let rogue = build_signed_npkg(&wrong_signer, 0, "rogue-pkg", "_start", &X86_64_EXEC_START_CODE, 0x1000);
    let p_wrong_key = dir.write("wrong_pubkey.npkg", &rogue.bytes);

    let cases: [(&str, &std::path::Path, &str); 5] = [
        ("1-bit header tamper", &p_hdr, "E_NPKG_"),
        ("1-bit exec_text tamper", &p_text, "E_NPKG_SECTION_HASH_MISMATCH"),
        ("1-bit payload tamper", &p_payload, "E_NPKG_SECTION_HASH_MISMATCH"),
        ("1-bit approval LMS tamper", &p_approval, "E_LMS_"),
        ("wrong pinned LMS pubkey", &p_wrong_key, "E_LMS_"),
    ];

    for (label, path, expected_prefix) in cases {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
            .arg("--socket")
            .arg(&sock)
            .arg(path)
            .output()
            .expect("spawn noble-exec negative control");
        assert!(
            !out.status.success(),
            "{label} MUST be rejected by noble-exec"
        );
        assert_eq!(out.status.code(), Some(126), "{label} expected exit 126");
        assert!(out.stdout.is_empty(), "{label} MUST execute ZERO child code");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(expected_prefix),
            "{label}: expected error prefix `{expected_prefix}`, got stderr `{stderr}`"
        );
    }

    assert_eq!(
        count_cached_elfs(&cache_dir),
        0,
        "ALL 5 fail-closed attacks MUST leave ZERO cached ELF files"
    );

    let st = client::request_cache_status(&sock).expect("status");
    assert_eq!(st.denials_total, 5);
    assert_eq!(st.exec_admissions_total, 0);
}

#[test]
fn e2e_extra_hardening_symlink_unavailable_cache_no_clobber_and_disk_tamper_bust() {
    let dir = TempDir::new("extra-hardening");
    let signer = TestLmsSigner::from_seed([0x55u8; 16], *blake3::hash(b"hardening-key").as_bytes());
    let (_daemon, sock, cache_dir) =
        spawn_test_daemon(&dir, signer.public_key(), VerifyMode::Rehash);

    let built = build_signed_npkg(&signer, 3, "harden", "_start", &X86_64_EXEC_START_CODE, 0x1000);
    let real_path = dir.write("real.npkg", &built.bytes);

    // 1. Symlink rejection (O_NOFOLLOW)
    let link_path = dir.join("link.npkg");
    std::os::unix::fs::symlink(&real_path, &link_path).expect("create symlink");
    let sym_err = client::request_exec_admit(&sock, &link_path).expect_err("symlink must fail");
    assert_eq!(sym_err.code(), error::E_SYMLINK_REJECTED);

    // 2. Daemon unreachable -> E_EXECD_UNAVAILABLE, exit 126, zero execution
    let missing_sock = dir.join("missing.sock");
    let unavail = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .arg("--socket")
        .arg(&missing_sock)
        .arg(&real_path)
        .output()
        .expect("spawn noble-exec unreachable");
    assert_eq!(unavail.status.code(), Some(126));
    assert!(unavail.stdout.is_empty());
    assert!(String::from_utf8_lossy(&unavail.stderr).contains(error::E_UNAVAILABLE));

    // 3. Pre-existing mismatched cache file MUST NOT be overwritten
    let target_cache = cache_dir.join(format!("{}.elf", built.artifact_blake3));
    let poisoned = b"POISONED_ELF_CONTENT";
    std::fs::write(&target_cache, poisoned).expect("plant poisoned cache file");
    std::fs::set_permissions(&target_cache, std::fs::Permissions::from_mode(0o500)).expect("chmod");
    let clobber_err = client::request_exec_admit(&sock, &real_path)
        .expect_err("mismatched existing cache file must fail closed");
    assert_eq!(clobber_err.code(), error::E_CACHE_DIGEST_MISMATCH);
    assert_eq!(
        std::fs::read(&target_cache).expect("read poisoned"),
        poisoned,
        "mismatched cache file MUST NOT be overwritten"
    );

    // Clean poisoned file, admit cleanly, then tamper 1 bit on disk -> must bust cache and fail!
    std::fs::set_permissions(&target_cache, std::fs::Permissions::from_mode(0o600)).expect("chmod");
    std::fs::remove_file(&target_cache).expect("remove poisoned");

    let ok_admit = client::request_exec_admit(&sock, &real_path).expect("clean admit");
    assert!(!ok_admit.is_cache_hit);
    let mut disk_tampered = built.bytes.clone();
    disk_tampered[built.payload_off + 0x1004] ^= 0x80;
    std::fs::write(&real_path, &disk_tampered).expect("overwrite npkg with 1-bit tamper");
    let post_tamper_err = client::request_exec_admit(&sock, &real_path)
        .expect_err("on-disk 1-bit tamper after warm cache MUST fail closed");
    assert_eq!(post_tamper_err.code(), "E_NPKG_SECTION_HASH_MISMATCH");
}

#[test]
fn e2e_warm_exec_latency_benchmark_vs_stock_elf() {
    const WARMUP: usize = 10;
    const ITERS: usize = 250;

    let dir = TempDir::new("latency-bench");
    let signer = TestLmsSigner::from_seed([0x77u8; 16], *blake3::hash(b"bench-key").as_bytes());
    let (_daemon, sock, _cache_dir) =
        spawn_test_daemon(&dir, signer.public_key(), VerifyMode::TrustImmutable);

    let built = build_signed_npkg(&signer, 4, "bench-exec", "_start", &X86_64_EXEC_START_CODE, 0x1000);
    let npkg_path = dir.write("bench.npkg", &built.bytes);
    let stock_elf = dir.write("stock.elf", &built.elf_bytes);
    std::fs::set_permissions(&stock_elf, std::fs::Permissions::from_mode(0o500)).expect("chmod stock");

    // Prime cache + warmups
    for _ in 0..WARMUP {
        let o1 = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
            .arg("--socket")
            .arg(&sock)
            .arg(&npkg_path)
            .output()
            .expect("warmup noble-exec");
        assert!(o1.status.success());
        let o2 = std::process::Command::new(&stock_elf)
            .output()
            .expect("warmup stock elf");
        assert!(o2.status.success());
    }

    let mut stock_ns = Vec::with_capacity(ITERS);
    let mut warm_ns = Vec::with_capacity(ITERS);
    let mut rpc_ns = Vec::with_capacity(ITERS);

    // Interleaved measurement to eliminate thermal/scheduler drift
    for _ in 0..ITERS {
        let t0 = std::time::Instant::now();
        let out_stock = std::process::Command::new(&stock_elf)
            .output()
            .expect("stock elf exec");
        let dt_stock = t0.elapsed().as_nanos();
        assert!(out_stock.status.success());
        assert_eq!(out_stock.stdout.as_slice(), b"NOBLE_OK_ARGC=1\n");
        stock_ns.push(dt_stock);

        let t1 = std::time::Instant::now();
        let out_warm = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
            .arg("--socket")
            .arg(&sock)
            .arg(&npkg_path)
            .output()
            .expect("warm noble-exec");
        let dt_warm = t1.elapsed().as_nanos();
        assert!(out_warm.status.success());
        assert_eq!(out_warm.stdout.as_slice(), b"NOBLE_OK_ARGC=1\n");
        warm_ns.push(dt_warm);

        let t2 = std::time::Instant::now();
        let adm = client::request_exec_admit(&sock, &npkg_path).expect("warm rpc");
        let dt_rpc = t2.elapsed().as_nanos();
        assert!(adm.is_cache_hit);
        rpc_ns.push(dt_rpc);
    }

    let stock_med_us = median_us(&mut stock_ns);
    let warm_med_us = median_us(&mut warm_ns);
    let rpc_med_us = median_us(&mut rpc_ns);
    let ratio = warm_med_us / stock_med_us;
    let delta_us = warm_med_us - stock_med_us;

    let st = client::request_cache_status(&sock).expect("bench status");
    assert_eq!(st.verifications_total, 1, "all warm iterations MUST do 0 extra verifications");
    assert_eq!(st.cache_hits, (WARMUP + 2 * ITERS - 1) as u64);

    println!(
        "[NOBLE-EXECD BENCH] iters={ITERS} stock_elf_median_us={stock_med_us:.1} \
         warm_noble_exec_median_us={warm_med_us:.1} warm_rpc_median_us={rpc_med_us:.1} \
         delta_us={delta_us:.1} ratio={ratio:.2}x verifications_total={} cache_hits={}",
        st.verifications_total, st.cache_hits
    );
}

#[test]
fn e2e_fsverity_required_fails_closed_when_unavailable() {
    let dir = TempDir::new("fsverity-required");
    let signer = TestLmsSigner::from_seed([0x88u8; 16], *blake3::hash(b"fsverity-key").as_bytes());
    let sock = dir.join("execd.sock");
    let cache = dir.join("cache");
    let _daemon = daemon::spawn(Config {
        socket_path: sock.clone(),
        cache_dir: cache.clone(),
        pubkey: signer.public_key(),
        live_replay: None,
        fsverity_mode: FsVerityMode::Required,
        fsverity_bin: Some(dir.join("nonexistent-fsverity-bin")),
        cache_verify_mode: VerifyMode::Rehash,
        socket_mode: 0o600,
        allowed_npkg_roots: Vec::new(),
        max_in_flight_bytes: daemon::DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES,
    })
    .expect("spawn daemon");

    let built = build_signed_npkg(&signer, 5, "fsv-req", "_start", &X86_64_EXEC_START_CODE, 0x1000);
    let npkg_path = dir.write("fsv.npkg", &built.bytes);
    let err = client::request_exec_admit(&sock, &npkg_path)
        .expect_err("FsVerityMode::Required must fail closed when fsverity is unavailable");
    assert_eq!(err.code(), error::E_FSVERITY_REQUIRED);
    assert_eq!(count_cached_elfs(&cache), 0, "unsealed temp file must be cleaned up");
}

#[test]
fn tcb_hygiene_zero_unsafe_and_zero_allow_attributes() {
    fn visit(dir: &std::path::Path, count: &mut usize) {
        for entry in std::fs::read_dir(dir).expect("read src dir") {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                visit(&path, count);
            } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
                *count += 1;
                let text = std::fs::read_to_string(&path).expect("read rs");
                assert!(
                    text.starts_with("#![forbid(unsafe_code)]"),
                    "{} missing #![forbid(unsafe_code)]",
                    path.display()
                );
                for (idx, line) in text.lines().enumerate() {
                    assert!(
                        !line.trim_start().starts_with("#[allow("),
                        "forbidden #[allow(...)] at {}:{}",
                        path.display(),
                        idx + 1
                    );
                }
            }
        }
    }
    let src_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut visited = 0usize;
    visit(&src_dir, &mut visited);
    assert!(visited >= 8, "expected >= 8 Rust source files in src/, found {visited}");
}

fn spawn_rogue_mock_daemon(
    sock_path: std::path::PathBuf,
    returned_payload_path: String,
    returned_artifact_blake3: String,
) -> std::thread::JoinHandle<()> {
    let listener =
        std::os::unix::net::UnixListener::bind(&sock_path).expect("bind rogue mock socket");
    std::fs::set_permissions(&sock_path, std::fs::Permissions::from_mode(0o600))
        .expect("chmod rogue mock socket");
    std::thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let _req = noble_execd::protocol::read_frame::<_, noble_execd::protocol::Request>(
                &mut stream,
                noble_execd::protocol::MAX_REQUEST_FRAME_BYTES,
            );
            let resp = noble_execd::protocol::Response::Admitted(
                noble_execd::protocol::AdmitWirePayload {
                    schema: noble_execd::DAEMON_SCHEMA.to_string(),
                    is_authenticated: true,
                    is_execution_authorized: true,
                    is_live_replayed: false,
                    is_independent_kernel_verified: false,
                    is_cache_hit: false,
                    is_fsverity_enabled: false,
                    npkg_blake3: "0".repeat(64),
                    header_blake3: "0".repeat(64),
                    spec_id: "0".repeat(64),
                    contract_id: "0".repeat(64),
                    abi_id: "0".repeat(64),
                    artifact_blake3: returned_artifact_blake3,
                    exec_text_off: 4096,
                    exec_text_len: 64,
                    exec_text_blake3: "0".repeat(64),
                    payload_cache_path: returned_payload_path,
                    executable_entry_vaddr: Some(0x1000),
                    symtab_json: "[]".to_string(),
                    symbols: Vec::new(),
                },
            );
            let _ = noble_execd::protocol::write_frame(
                &mut stream,
                &resp,
                noble_execd::protocol::MAX_RESPONSE_FRAME_BYTES,
            );
        }
    })
}

#[test]
fn e2e_noble_exec_rejects_untrusted_sockets_and_rogue_exec_paths() {
    let dir = TempDir::new("exec-socket-and-path-hardening");
    let dummy_npkg = dir.write("dummy.npkg", b"dummy");

    // 1. Relative --socket and NOBLE_EXECD_SOCKET paths MUST fail closed
    let rel_cli = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .arg("--socket")
        .arg("relative/execd.sock")
        .arg(&dummy_npkg)
        .output()
        .expect("spawn noble-exec relative --socket");
    assert_eq!(rel_cli.status.code(), Some(126));
    assert!(String::from_utf8_lossy(&rel_cli.stderr).contains(error::E_USAGE));

    let rel_env = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .env(noble_execd::SOCKET_ENV_VAR, "./execd.sock")
        .arg(&dummy_npkg)
        .output()
        .expect("spawn noble-exec relative env socket");
    assert_eq!(rel_env.status.code(), Some(126));
    assert!(String::from_utf8_lossy(&rel_env.stderr).contains(error::E_USAGE));

    // 2. World-writable socket (0o666) MUST be rejected before connect
    let ww_sock = dir.join("world_writable.sock");
    let _ww_listener = std::os::unix::net::UnixListener::bind(&ww_sock).expect("bind ww sock");
    std::fs::set_permissions(&ww_sock, std::fs::Permissions::from_mode(0o666))
        .expect("chmod 0o666");
    let ww_out = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .arg("--socket")
        .arg(&ww_sock)
        .arg(&dummy_npkg)
        .output()
        .expect("spawn noble-exec world-writable socket");
    assert_eq!(ww_out.status.code(), Some(126));
    assert!(String::from_utf8_lossy(&ww_out.stderr).contains(error::E_CACHE_PERMS));

    // 3. Rogue daemon returning `/bin/sh` (or its canonical real path outside trusted cache root) MUST be rejected!
    let real_sh = std::fs::canonicalize("/bin/sh").expect("canonicalize /bin/sh");
    let rogue_sock1 = dir.join("rogue_binsh.sock");
    let fake_hash = "a".repeat(64);
    let t1 = spawn_rogue_mock_daemon(
        rogue_sock1.clone(),
        real_sh.display().to_string(),
        fake_hash.clone(),
    );
    let binsh_out = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .arg("--socket")
        .arg(&rogue_sock1)
        .arg(&dummy_npkg)
        .arg("-c")
        .arg("echo PWNED")
        .output()
        .expect("spawn noble-exec rogue /bin/sh");
    let _ = t1.join();
    assert_eq!(binsh_out.status.code(), Some(126));
    assert!(binsh_out.stdout.is_empty(), "MUST NOT execute /bin/sh");
    let binsh_stderr = String::from_utf8_lossy(&binsh_out.stderr);
    assert!(
        binsh_stderr.contains(error::E_PATH_NOT_ALLOWED),
        "expected E_EXECD_PATH_NOT_ALLOWED for `{}` outside cache, got: {binsh_stderr}",
        real_sh.display()
    );

    // 4. Rogue daemon returning a symlink inside cache pointing to `/bin/sh` MUST be rejected!
    let rogue_cache = dir.join("cache");
    std::fs::create_dir_all(&rogue_cache).expect("create rogue cache");
    let symlink_elf = rogue_cache.join(format!("{fake_hash}.elf"));
    std::os::unix::fs::symlink("/bin/sh", &symlink_elf).expect("symlink to /bin/sh");
    let rogue_sock2 = dir.join("rogue_symlink.sock");
    let t2 = spawn_rogue_mock_daemon(
        rogue_sock2.clone(),
        symlink_elf.display().to_string(),
        fake_hash.clone(),
    );
    let sym_out = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .arg("--socket")
        .arg(&rogue_sock2)
        .arg(&dummy_npkg)
        .output()
        .expect("spawn noble-exec rogue symlink");
    let _ = t2.join();
    assert_eq!(sym_out.status.code(), Some(126));
    assert!(sym_out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&sym_out.stderr).contains(error::E_SYMLINK_REJECTED));
    std::fs::remove_file(&symlink_elf).expect("cleanup symlink");

    // 5. Rogue daemon returning a file inside cache whose digest mismatches artifact_blake3 MUST fail!
    let mismatch_elf = rogue_cache.join(format!("{fake_hash}.elf"));
    std::fs::write(&mismatch_elf, b"NOT_MATCHING_HASH").expect("write mismatch elf");
    std::fs::set_permissions(&mismatch_elf, std::fs::Permissions::from_mode(0o500))
        .expect("chmod 0o500");
    let rogue_sock3 = dir.join("rogue_digest.sock");
    let t3 = spawn_rogue_mock_daemon(
        rogue_sock3.clone(),
        mismatch_elf.display().to_string(),
        fake_hash,
    );
    let dig_out = std::process::Command::new(env!("CARGO_BIN_EXE_noble-exec"))
        .arg("--socket")
        .arg(&rogue_sock3)
        .arg(&dummy_npkg)
        .output()
        .expect("spawn noble-exec rogue digest mismatch");
    let _ = t3.join();
    assert_eq!(dig_out.status.code(), Some(126));
    assert!(dig_out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&dig_out.stderr).contains(error::E_CACHE_DIGEST_MISMATCH));
}

#[test]
fn e2e_daemon_rejects_relative_traversal_outside_root_and_over_budget_npkg() {
    let dir = TempDir::new("daemon-path-and-budget");
    let allowed_dir = dir.join("allowed");
    let outside_dir = dir.join("outside");
    std::fs::create_dir_all(&allowed_dir).expect("create allowed");
    std::fs::create_dir_all(&outside_dir).expect("create outside");

    let signer = TestLmsSigner::from_seed([0x99u8; 16], *blake3::hash(b"root-key").as_bytes());
    let built = build_signed_npkg(&signer, 6, "rooted", "_start", &X86_64_EXEC_START_CODE, 0x1000);
    let inside_npkg = allowed_dir.join("ok.npkg");
    let outside_npkg = outside_dir.join("outside.npkg");
    std::fs::write(&inside_npkg, &built.bytes).expect("write inside");
    std::fs::write(&outside_npkg, &built.bytes).expect("write outside");

    let sock = dir.join("execd.sock");
    let cache = dir.join("cache");
    let _daemon = daemon::spawn(Config {
        socket_path: sock.clone(),
        cache_dir: cache.clone(),
        pubkey: signer.public_key(),
        live_replay: None,
        fsverity_mode: FsVerityMode::Off,
        fsverity_bin: None,
        cache_verify_mode: VerifyMode::Rehash,
        socket_mode: 0o600,
        allowed_npkg_roots: vec![allowed_dir.clone()],
        max_in_flight_bytes: daemon::DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES,
    })
    .expect("spawn rooted daemon");

    // Relative path rejected
    let rel_err = client::request_exec_admit(&sock, std::path::Path::new("relative/ok.npkg"))
        .expect_err("relative npkg_path MUST fail closed");
    assert_eq!(rel_err.code(), error::E_USAGE);

    // Traversal `..` path rejected even if it resolves inside allowed root
    let trav = allowed_dir.join("..").join("allowed").join("ok.npkg");
    let trav_err = client::request_exec_admit(&sock, &trav)
        .expect_err(".. traversal npkg_path MUST fail closed");
    assert_eq!(trav_err.code(), error::E_USAGE);

    // Path outside configured allowed_npkg_roots rejected
    let out_err = client::request_exec_admit(&sock, &outside_npkg)
        .expect_err("outside-root npkg_path MUST fail closed");
    assert_eq!(out_err.code(), error::E_PATH_NOT_ALLOWED);

    // Path inside configured allowed_npkg_roots succeeds
    let ok = client::request_exec_admit(&sock, &inside_npkg)
        .expect("inside-root npkg_path MUST succeed");
    assert!(ok.is_authenticated);

    // Tiny max_in_flight_bytes cap rejects package exceeding budget
    let sock2 = dir.join("execd_budget.sock");
    let cache2 = dir.join("cache_budget");
    let _daemon_budget = daemon::spawn(Config {
        socket_path: sock2.clone(),
        cache_dir: cache2,
        pubkey: signer.public_key(),
        live_replay: None,
        fsverity_mode: FsVerityMode::Off,
        fsverity_bin: None,
        cache_verify_mode: VerifyMode::Rehash,
        socket_mode: 0o600,
        allowed_npkg_roots: Vec::new(),
        max_in_flight_bytes: 128,
    })
    .expect("spawn tiny-budget daemon");
    let budget_err = client::request_exec_admit(&sock2, &inside_npkg)
        .expect_err("npkg exceeding max_in_flight_bytes MUST fail closed");
    assert_eq!(budget_err.code(), error::E_CONCURRENCY_LIMIT);
}

#[test]
fn e2e_daemon_v3_admit_replays_nld1_and_rejects_compromised_key_dev_key_and_legacy() {
    use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT};
    use noble_verify_core::npkg_v3_core::{
        verify_npkg_v3_structural_bytes,
        NpkgV3Auth,
        NpkgV3AdmissionPolicy,
        ReleaseKeyCustodyProfile,
        E_NPKG_LEGACY_UNREPLAYED_RETIRED,
        E_NPKG_V3_BINDING_REQUIRED,
        E_NPKG_V3_CODE_BINDING_MISMATCH,
        E_NPKG_V3_REPLAY_FAILED,
        E_NPKG_V3_UNBOUND_STATEMENT,
        E_RELEASE_DEV_KEY_FORBIDDEN,
    };
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
    use noble_verify_core::{
        KernelCheckLimits, LmsPublicKey as CoreLmsPk, LmsSignature as CoreLmsSig,
        NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode,
    };

    // Real Lean 4.35 theorem about the symbol's exact bytes (noble-code-bind-fixture).
    let fixture = CodeBindFixture::get();
    let checkpoint = &fixture.checkpoint;
    let honest = x86_nop_padded(16);
    let valid_nld1 = fixture.proof_for(&honest).nld1.clone();
    let (expected_stmts, bindings) = fixture
        .x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), "execd_v3_sym")]);

    // 16B verified symbol body + 16B x86_64 NOP (0x90) padding (zero unverified gap bytes).
    let mut exec_text = [0x90u8; 32];
    exec_text[..16].copy_from_slice(&honest);
    let syms = [NpkgV3BuildSymbol {
        name: "execd_v3_sym",
        exec_offset: 0,
        size_bytes: 16,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: [0x11; 32],
        target_root: X86_ROOT,
        nld1_bytes: &valid_nld1,
    }];
    let prod_signer = TestLmsSigner::from_seed([0x77; 16], [0x88; 32]);
    let prod_pk = CoreLmsPk::from_bytes(&prod_signer.public_key().to_bytes()).expect("prod pk");
    let signed = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [0x11; 32],
        contract_id: [0x22; 32],
        abi_id: [0x33; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &exec_text,
        payload_bytes: &exec_text,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("signed");
    let msg = verify_npkg_v3_structural_bytes(&signed)
        .unwrap()
        .canonical_lms_signing_message_v3();
    let sig = CoreLmsSig::from_bytes(&prod_signer.sign(0, [0x11; 32], &msg).to_bytes())
        .expect("core sig");

    // Daemon admission takes `NpkgV3AdmissionPolicy`: omitting the statements or the code
    // bindings does not compile. Maps that miss the symbol fail closed at replay.
    let no_stmts: std::collections::BTreeMap<
        (String, String),
        noble_verify_core::option_b_dag::OptionBNoStdExprAst,
    > = std::collections::BTreeMap::new();
    let unbound_err = noble_execd::admit::verify_npkg_v3_bytes_for_daemon(
        &signed,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: &sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        &NpkgV3AdmissionPolicy {
            base_checkpoint: checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &no_stmts,
            symbol_bindings: &bindings,
            limits: KernelCheckLimits::default_nostd(),
        },
    )
    .expect_err("unbound v3 replay MUST NOT be admitted by daemon");
    assert_eq!(unbound_err.code(), E_NPKG_V3_UNBOUND_STATEMENT);

    // Statement-only (no binding for the symbol) MUST fail closed too: the theorem need not
    // mention the symbol's bytes (audit C1).
    let no_bindings: std::collections::BTreeMap<(String, String), noble_verify_core::DeltaCodeBinding> =
        std::collections::BTreeMap::new();
    let statement_only_err = noble_execd::admit::verify_npkg_v3_bytes_for_daemon(
        &signed,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: &sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        &NpkgV3AdmissionPolicy {
            base_checkpoint: checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &expected_stmts,
            symbol_bindings: &no_bindings,
            limits: KernelCheckLimits::default_nostd(),
        },
    )
    .expect_err("statement-only v3 replay MUST NOT be admitted by daemon");
    assert_eq!(statement_only_err.code(), E_NPKG_V3_BINDING_REQUIRED);

    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &expected_stmts,
        symbol_bindings: &bindings,
        limits: KernelCheckLimits::default_nostd(),
    };
    let (admitted, _) = noble_execd::admit::verify_npkg_v3_bytes_for_daemon(
        &signed,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: &sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        &policy,
    )
    .expect("valid code-bound v3 daemon admission");
    assert!(admitted.is_live_replayed());
    // Single-kernel in-process NoStdLeanKernel replay is NOT triple-kernel verified (P1-4).
    assert!(!admitted.is_independent_kernel_verified());
    assert_eq!(admitted.symbols().len(), 1);

    // Unverified executable gap bytes (`0xc3` outside symbol span) MUST fail closed!
    let dirty_exec_text = [0xc3u8; 32];
    let dirty_err = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [0x11; 32],
        contract_id: [0x22; 32],
        abi_id: [0x33; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &dirty_exec_text,
        payload_bytes: &dirty_exec_text,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect_err("unverified 0xc3 gap bytes must fail closed");
    assert_eq!(dirty_err.code, "E_NPKG_V3_PROOF_TAMPERED");

    // Compromised-key forgery must fail replay even with valid production LMS signature.
    let bad_syms = [NpkgV3BuildSymbol {
        target_root: "ExecdV3ForgedMissingThm",
        ..syms[0]
    }];
    let bad_signed = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [0x11; 32],
        contract_id: [0x22; 32],
        abi_id: [0x33; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &exec_text,
        payload_bytes: &exec_text,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &bad_syms,
    })
    .expect("bad signed");
    let bad_msg = verify_npkg_v3_structural_bytes(&bad_signed)
        .unwrap()
        .canonical_lms_signing_message_v3();
    let bad_sig = CoreLmsSig::from_bytes(&prod_signer.sign(1, [0x22; 32], &bad_msg).to_bytes())
        .expect("core forged sig");
    let forged_err = noble_execd::admit::verify_npkg_v3_bytes_for_daemon(
        &bad_signed,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: &bad_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        &policy,
    )
    .expect_err("compromised-key forgery must fail");
    assert_eq!(forged_err.code(), E_NPKG_V3_REPLAY_FAILED);

    // Compromised key signing different bytes under an honest proof MUST fail the code binding.
    let mut swapped_text = exec_text;
    swapped_text[0] = 0xcc;
    let swapped_signed = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [0x11; 32],
        contract_id: [0x22; 32],
        abi_id: [0x33; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &swapped_text,
        payload_bytes: &swapped_text,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("swapped signed");
    let swapped_msg = verify_npkg_v3_structural_bytes(&swapped_signed)
        .unwrap()
        .canonical_lms_signing_message_v3();
    let swapped_sig =
        CoreLmsSig::from_bytes(&prod_signer.sign(2, [0x44; 32], &swapped_msg).to_bytes())
            .expect("core swapped sig");
    let swapped_err = noble_execd::admit::verify_npkg_v3_bytes_for_daemon(
        &swapped_signed,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: &swapped_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        &policy,
    )
    .expect_err("signed bytes that differ from the proved bytes must fail");
    assert_eq!(swapped_err.code(), E_NPKG_V3_CODE_BINDING_MISMATCH);

    // Dev CI key must be rejected in BOTH v3 admission AND live daemon State::new (`E_RELEASE_DEV_KEY_FORBIDDEN`).
    let dev_tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
    let dev_seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
    let dev_signer = TestLmsSigner::from_seed(dev_tree_i, dev_seed);
    let dev_pk = CoreLmsPk::from_bytes(&dev_signer.public_key().to_bytes()).expect("dev pk");
    let dev_sig = CoreLmsSig::from_bytes(&dev_signer.sign(0, [0x33; 32], &msg).to_bytes())
        .expect("core dev sig");
    let dev_err = noble_execd::admit::verify_npkg_v3_bytes_for_daemon(
        &signed,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &dev_pk,
            signature: &dev_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        &policy,
    )
    .expect_err("dev key must fail");
    assert_eq!(dev_err.code(), E_RELEASE_DEV_KEY_FORBIDDEN);

    let dev_dir = std::env::temp_dir().join(format!("execd-dev-key-reject-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dev_dir);
    std::fs::create_dir_all(&dev_dir).expect("mkdir dev_dir");
    let dev_state_err = daemon::State::new(&daemon::Config {
        socket_path: dev_dir.join("execd.sock"),
        cache_dir: dev_dir.join("cache"),
        pubkey: dev_signer.public_key(),
        live_replay: None,
        fsverity_mode: FsVerityMode::Off,
        fsverity_bin: None,
        cache_verify_mode: VerifyMode::Rehash,
        socket_mode: 0o600,
        allowed_npkg_roots: Vec::new(),
        max_in_flight_bytes: daemon::DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES,
    })
    .err()
    .expect("daemon State::new MUST reject DEV_CI_LMS_PUBKEY_BLAKE3");
    assert_eq!(dev_state_err.code(), E_RELEASE_DEV_KEY_FORBIDDEN);
    let _ = std::fs::remove_dir_all(&dev_dir);

    // Live daemon `State::admit_v3_bytes` admits statement-bound v3 & caches payload.
    let v3_dir = std::env::temp_dir().join(format!("execd-daemon-v3-admit-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&v3_dir);
    std::fs::create_dir_all(&v3_dir).expect("mkdir v3_dir");
    let state = daemon::State::new(&daemon::Config {
        socket_path: v3_dir.join("execd.sock"),
        cache_dir: v3_dir.join("cache"),
        pubkey: prod_signer.public_key(),
        live_replay: None,
        fsverity_mode: FsVerityMode::Off,
        fsverity_bin: None,
        cache_verify_mode: VerifyMode::Rehash,
        socket_mode: 0o600,
        allowed_npkg_roots: Vec::new(),
        max_in_flight_bytes: daemon::DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES,
    })
    .expect("prod daemon state");
    let wire = state
        .admit_v3_bytes(&signed, noble_execd::admit::AdmissionKind::Library, &sig, &policy)
        .expect("State::admit_v3_bytes must admit code-bound v3");
    assert!(wire.is_live_replayed);
    assert!(!wire.is_independent_kernel_verified);
    let _ = std::fs::remove_dir_all(&v3_dir);

    // Legacy v1/v2 containers must be rejected (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`).
    let mut fake_v1 = [0u8; 64];
    fake_v1[0..8].copy_from_slice(b"NPKG\x01\x00\x00\x00");
    fake_v1[8..12].copy_from_slice(&1u32.to_le_bytes());
    let leg_err = noble_execd::admit::verify_npkg_v3_bytes_for_daemon(
        &fake_v1,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &prod_pk,
            signature: &sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        &policy,
    )
    .expect_err("legacy v1 must fail");
    assert_eq!(leg_err.code(), E_NPKG_LEGACY_UNREPLAYED_RETIRED);
}
