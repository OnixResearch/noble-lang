#![forbid(unsafe_code)]
//! Noble v1.2.0 Track 6: Hardened `noble-exec --json` Execution Receipts + Fail-Closed
//! Unadmitted & Dev-Key Rejection E2E Tests.

use std::os::unix::fs::PermissionsExt as _;
use std::process::Command;

use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_execd::agent_eval::{
    AgentEvalRuntime, EvalAdmissionPolicy, EvalCapGrant, E_EVAL_DEV_KEY_FORBIDDEN,
};
use noble_execd::cache::{FsVerityMode, VerifyMode};
use noble_execd::daemon::{self, Config};
use noble_execd::error::{E_PROTOCOL, E_SPEC_UNVERIFIED, E_UNADMITTED_REJECTED};
use noble_execd::rpc::protocol::{
    AdmitWirePayload, ExecJsonReceipt, VerifiedExecSession, EXEC_JSON_RECEIPT_SCHEMA,
};
use noble_pcc::pqc_lms::{
    encode_hex, shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};
use noble_pcc_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
    EV_CURRENT, PF_R, PF_W, PF_X,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    is_dev_ci_lms_pubkey, verify_npkg_v3_structural_bytes, NpkgV3Auth, ReleaseKeyCustodyProfile,
    E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_core::pqc_lms::{LmsPublicKey as CoreLmsPk, LmsSignature as CoreLmsSig};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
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

/// Minimal freestanding x86-64 Linux ELF `_start` that exits cleanly with code 0.
const X86_64_EXIT0_CODE: [u8; 10] = [
    0xb8, 0xe7, 0x00, 0x00, 0x00, // mov eax, 231 (SYS_exit_group)
    0x31, 0xff, // xor edi, edi
    0x0f, 0x05, // syscall
    0x90, // nop
];

/// Minimal freestanding x86-64 Linux ELF `_start` that terminates via SIGILL (4) via `ud2`.
const X86_64_SIGILL_CODE: [u8; 4] = [0x0f, 0x0b, 0x90, 0x90];

/// Minimal freestanding x86-64 Linux ELF `_start` that writes 16 bytes to stdout (fd 1) then exits 0.
const X86_64_NOISY_STDOUT_EXIT0_CODE: [u8; 34] = [
    0xb8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1 (SYS_write)
    0xbf, 0x01, 0x00, 0x00, 0x00, // mov edi, 1 (stdout)
    0x48, 0x8d, 0x35, 0x00, 0x00, 0x00, 0x00, // lea rsi, [rip + 0]
    0xba, 0x10, 0x00, 0x00, 0x00, // mov edx, 16
    0x0f, 0x05, // syscall
    0xb8, 0xe7, 0x00, 0x00, 0x00, // mov eax, 231 (SYS_exit_group)
    0x31, 0xff, // xor edi, edi
    0x0f, 0x05, // syscall
    0x90, // nop
];

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "noble-exec-json-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp dir");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o700))
            .expect("chmod 0700");
        Self { path }
    }

    fn join(&self, name: &str) -> std::path::PathBuf {
        self.path.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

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
    img[sym1 + 4] = 0x12;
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

fn align_up(val: usize, align: usize) -> usize {
    let rem = val % align;
    if rem == 0 {
        val
    } else {
        val + (align - rem)
    }
}

fn build_signed_exec_npkg_with_code(
    signer: &TestLmsSigner,
    leaf_q: u32,
    tag: &str,
    code_bytes: &[u8],
) -> (Vec<u8>, String) {
    let sym_name = "_start";
    let elf_bytes = build_clean_et_dyn_elf(sym_name, code_bytes, 0x1000);
    let spec_id = *blake3::hash(format!("json-spec:{tag}").as_bytes()).as_bytes();
    let contract_id = *blake3::hash(format!("json-contract:{tag}").as_bytes()).as_bytes();
    let abi_id = *blake3::hash(format!("json-abi:{tag}").as_bytes()).as_bytes();
    let dossier_b3 = *blake3::hash(format!("json-dossier:{tag}").as_bytes()).as_bytes();
    let so_b3 = *blake3::hash(&elf_bytes).as_bytes();
    let sym_text_b3 = *blake3::hash(code_bytes).as_bytes();
    let impl_cert_b3 = *blake3::hash(format!("json-cert:{tag}").as_bytes()).as_bytes();
    let merkle_v2_b3 = *blake3::hash(format!("json-merkle:{tag}").as_bytes()).as_bytes();
    let rcpt_b3 = *blake3::hash(format!("json-rcpt:{tag}").as_bytes()).as_bytes();
    let claim_id = *blake3::hash(format!("json-claim:{tag}").as_bytes()).as_bytes();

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
    let sig = signer.sign(leaf_q, [0x77u8; 32], &signing_msg);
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
    symtab_bytes[68..72]
        .copy_from_slice(&u32::try_from(code_bytes.len()).expect("fits").to_le_bytes());
    symtab_bytes[72..76].copy_from_slice(&64u32.to_le_bytes());
    symtab_bytes[80..86].copy_from_slice(b"x86_64");

    let metadata_bytes = serde_json::to_vec(&serde_json::json!({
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
    }))
    .expect("serialize metadata");

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len();
    out.extend_from_slice(&symtab_bytes);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(&metadata_bytes);
    let page_sz = usize::try_from(NPKG_PAGE_SIZE).expect("page");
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
    out[0..8].copy_from_slice(&NPKG_MAGIC);
    out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&so_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&1u32.to_le_bytes());
    out[156..160].copy_from_slice(
        &u32::try_from(NPKG_SYMTAB_ENTRY_SIZE)
            .expect("u32")
            .to_le_bytes(),
    );
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(elf_bytes.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());
    out[224..232].copy_from_slice(&(approval_off as u64).to_le_bytes());
    out[232..240].copy_from_slice(&(approval_bytes.len() as u64).to_le_bytes());
    let total_len = out.len() as u64;
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(blake3::hash(&symtab_bytes).as_bytes());
    out[288..320].copy_from_slice(blake3::hash(&metadata_bytes).as_bytes());
    out[320..352].copy_from_slice(&so_b3);
    out[352..384].copy_from_slice(&sym_text_b3);
    out[384..416].copy_from_slice(blake3::hash(b"").as_bytes());
    out[416..448].copy_from_slice(blake3::hash(&approval_bytes).as_bytes());
    let hdr_h = blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]);
    out[480..512].copy_from_slice(hdr_h.as_bytes());

    (out, encode_hex(&sym_text_b3))
}

fn build_signed_exec_npkg(signer: &TestLmsSigner, leaf_q: u32, tag: &str) -> (Vec<u8>, String) {
    build_signed_exec_npkg_with_code(signer, leaf_q, tag, &X86_64_EXIT0_CODE)
}

#[test]
fn exec_json_receipt_sealed_constructor_rejects_unadmitted_and_unverified() {
    let hex64 = "aa".repeat(32);
    let make_valid_payload = || AdmitWirePayload {
        schema: "noble-execd-rpc/v2".to_string(),
        is_authenticated: true,
        is_execution_authorized: true,
        is_live_replayed: false,
        is_independent_kernel_verified: false,
        is_cache_hit: false,
        is_fsverity_enabled: false,
        npkg_blake3: hex64.clone(),
        header_blake3: hex64.clone(),
        spec_id: hex64.clone(),
        contract_id: hex64.clone(),
        abi_id: hex64.clone(),
        artifact_blake3: hex64.clone(),
        exec_text_off: 4096,
        exec_text_len: 10,
        exec_text_blake3: hex64.clone(),
        payload_cache_path: "/tmp/cache/aa.elf".to_string(),
        executable_entry_vaddr: Some(0x1000),
        symtab_json: "[]".to_string(),
        symbols: Vec::new(),
    };

    // 1. StaticUnreplayed (is_live_replayed == false) mints VerifiedExecSession,
    //    and ExecJsonReceipt honestly reports admitted == false alongside execution_authorized == true!
    let static_payload = make_valid_payload();
    let static_session: VerifiedExecSession = static_payload
        .ensure_admitted()
        .expect("authenticated+authorized payload mints sealed VerifiedExecSession");
    assert!(static_session.is_authenticated());
    assert!(static_session.is_execution_authorized());
    assert!(!static_session.is_live_replayed());

    let rcpt = ExecJsonReceipt::from_verified_session(&static_session, false, 0, 123)
        .expect("verified session mints sealed ExecJsonReceipt");
    assert!(
        !rcpt.admitted(),
        "StaticUnreplayed MUST report admitted: false (INV-15)"
    );
    assert!(rcpt.execution_authorized());
    assert!(!rcpt.spec_verified());
    assert_eq!(rcpt.return_value(), 0);
    assert_eq!(rcpt.elapsed_us(), 123);
    assert!(rcpt.verify_digest());

    // 2. require_spec_verified=true fails closed when !is_live_replayed
    let spec_err = ExecJsonReceipt::from_verified_session(&static_session, true, 0, 123)
        .expect_err("require_spec_verified MUST reject non-replayed session");
    assert_eq!(spec_err.code(), E_SPEC_UNVERIFIED);

    // 3. Live-replayed session honestly reports admitted == true AND spec_verified == true
    let mut replayed_payload = make_valid_payload();
    replayed_payload.is_live_replayed = true;
    replayed_payload.is_independent_kernel_verified = true;
    let replayed_session = replayed_payload
        .ensure_admitted()
        .expect("live-replayed payload mints VerifiedExecSession");
    let replayed_rcpt = ExecJsonReceipt::from_verified_session(&replayed_session, true, 0, 456)
        .expect("live-replayed session satisfies require_spec_verified");
    assert!(replayed_rcpt.admitted());
    assert!(replayed_rcpt.execution_authorized());
    assert!(replayed_rcpt.spec_verified());
    assert!(replayed_rcpt.verify_digest());

    // 4. Reject inconsistent independent_kernel_verified=true without live_replayed
    let mut inconsistent = make_valid_payload();
    inconsistent.is_independent_kernel_verified = true;
    let inc_err = inconsistent
        .ensure_admitted()
        .expect_err("independent_kernel_verified without live_replayed MUST fail closed");
    assert_eq!(inc_err.code(), E_PROTOCOL);

    // 5. Reject non-hex, uppercase hex, or wrong-length digests across ALL 4 canonical digests
    let bad_hex_cases = [
        "zz".repeat(32),
        "AA".repeat(32),
        "a".repeat(63),
        String::new(),
    ];
    for bad in &bad_hex_cases {
        for field_idx in 0..4 {
            let mut p = make_valid_payload();
            match field_idx {
                0 => p.npkg_blake3 = bad.clone(),
                1 => p.artifact_blake3 = bad.clone(),
                2 => p.exec_text_blake3 = bad.clone(),
                3 => p.spec_id = bad.clone(),
                _ => unreachable!(),
            }
            let err = p
                .ensure_admitted()
                .expect_err("malformed digest MUST be rejected fail-closed");
            assert_eq!(
                err.code(),
                E_PROTOCOL,
                "field_idx={field_idx} bad=`{bad}` must return E_PROTOCOL"
            );
        }
    }

    // 6. Unauthenticated payload fails closed with E_EXECD_UNADMITTED_REJECTED
    let mut payload = make_valid_payload();
    payload.is_authenticated = false;
    let auth_err = payload
        .ensure_admitted()
        .expect_err("unauthenticated payload MUST fail closed");
    assert_eq!(auth_err.code(), E_UNADMITTED_REJECTED);

    // 7. Unauthorized payload fails closed with E_EXECD_UNADMITTED_REJECTED
    payload.is_authenticated = true;
    payload.is_execution_authorized = false;
    let unauth_err = payload
        .ensure_admitted()
        .expect_err("unauthorized payload MUST fail closed");
    assert_eq!(unauth_err.code(), E_UNADMITTED_REJECTED);
}

#[test]
fn live_noble_exec_json_receipt_and_fail_closed_tamper_and_dev_key() {
    let dir = TempDir::new("live");
    let signer = TestLmsSigner::from_seed([0x21u8; 16], [0x37u8; 32]);
    let pubkey = signer.public_key();

    // 1. Reject CI dev LMS key fail-closed on daemon admission
    let dev_signer = TestLmsSigner::dev_ci_default();
    let dev_pk = dev_signer.public_key();
    let dev_err = noble_execd::admit::reject_dev_ci_pubkey(&dev_pk)
        .expect_err("dev CI LMS pubkey MUST be rejected fail-closed");
    assert_eq!(dev_err.code(), E_RELEASE_DEV_KEY_FORBIDDEN);

    // 2. Spawn live noble-execd with non-dev LMS key and run `noble-exec --json`
    let sock_path = dir.join("execd.sock");
    let cache_dir = dir.join("cache");
    std::fs::create_dir_all(&cache_dir).expect("mkdir cache");
    std::fs::set_permissions(&cache_dir, std::fs::Permissions::from_mode(0o700))
        .expect("chmod cache");

    let mut handle = daemon::spawn(Config {
        socket_path: sock_path.clone(),
        cache_dir: cache_dir.clone(),
        pubkey,
        live_replay: None,
        fsverity_mode: FsVerityMode::Off,
        fsverity_bin: None,
        cache_verify_mode: VerifyMode::Rehash,
        socket_mode: 0o600,
        allowed_npkg_roots: vec![dir.path.clone()],
        max_in_flight_bytes: daemon::DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES,
    })
    .expect("spawn noble-execd");

    let (npkg_bytes, expected_code_b3) = build_signed_exec_npkg(&signer, 0, "exit0");
    let npkg_path = dir.join("exit0.npkg");
    std::fs::write(&npkg_path, &npkg_bytes).expect("write exit0.npkg");

    let exec_bin = env!("CARGO_BIN_EXE_noble-exec");
    let ok_out = Command::new(exec_bin)
        .args([
            "--json",
            "--socket",
            sock_path.to_str().expect("sock utf8"),
            "--cache-dir",
            cache_dir.to_str().expect("cache utf8"),
            npkg_path.to_str().expect("npkg utf8"),
        ])
        .output()
        .expect("run noble-exec --json");
    assert!(
        ok_out.status.success(),
        "noble-exec --json failed: stderr={}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let receipt: serde_json::Value =
        serde_json::from_slice(&ok_out.stdout).expect("parse noble-exec --json stdout");
    assert_eq!(receipt["schema"], EXEC_JSON_RECEIPT_SCHEMA);
    // Daemon runs StaticUnreplayed (live_replay: None) -> MUST honestly report admitted: false
    // alongside execution_authorized: true (INV-15).
    assert_eq!(receipt["admitted"], false);
    assert_eq!(receipt["execution_authorized"], true);
    assert_eq!(receipt["spec_verified"], false);
    assert_eq!(receipt["code_blake3"], expected_code_b3);
    assert_eq!(receipt["return_value"], 0);
    assert!(receipt["elapsed_us"].is_u64());
    assert_eq!(receipt["receipt_blake3"].as_str().map(str::len), Some(64));

    // 2b. Noisy child writing to stdout under --json has stdout redirected to /dev/null
    //     (O(1) memory, never corrupts JSON receipt stdout).
    let (noisy_npkg, noisy_code_b3) =
        build_signed_exec_npkg_with_code(&signer, 1, "noisy", &X86_64_NOISY_STDOUT_EXIT0_CODE);
    let noisy_path = dir.join("noisy.npkg");
    std::fs::write(&noisy_path, &noisy_npkg).expect("write noisy.npkg");
    let noisy_out = Command::new(exec_bin)
        .args([
            "--json",
            "--socket",
            sock_path.to_str().expect("sock utf8"),
            "--cache-dir",
            cache_dir.to_str().expect("cache utf8"),
            noisy_path.to_str().expect("noisy utf8"),
        ])
        .output()
        .expect("run noble-exec --json on noisy child");
    assert!(
        noisy_out.status.success(),
        "noisy child failed: stderr={}",
        String::from_utf8_lossy(&noisy_out.stderr)
    );
    let noisy_rcpt: serde_json::Value =
        serde_json::from_slice(&noisy_out.stdout).expect("clean JSON receipt despite noisy child");
    assert_eq!(noisy_rcpt["code_blake3"], noisy_code_b3);
    assert_eq!(noisy_rcpt["admitted"], false);
    assert_eq!(noisy_rcpt["execution_authorized"], true);
    assert_eq!(noisy_rcpt["return_value"], 0);

    // 2c. Signal-killed child (ud2 -> SIGILL = 4) exits with 128 + 4 = 132 (NOT -1/255)
    let (sig_npkg, sig_code_b3) =
        build_signed_exec_npkg_with_code(&signer, 2, "sigill", &X86_64_SIGILL_CODE);
    let sig_path = dir.join("sigill.npkg");
    std::fs::write(&sig_path, &sig_npkg).expect("write sigill.npkg");
    let sig_out = Command::new(exec_bin)
        .args([
            "--json",
            "--socket",
            sock_path.to_str().expect("sock utf8"),
            "--cache-dir",
            cache_dir.to_str().expect("cache utf8"),
            sig_path.to_str().expect("sigill utf8"),
        ])
        .output()
        .expect("run noble-exec --json on SIGILL child");
    assert_eq!(
        sig_out.status.code(),
        Some(132),
        "SIGILL child must exit with 128 + 4 = 132, stderr={}",
        String::from_utf8_lossy(&sig_out.stderr)
    );
    let sig_rcpt: serde_json::Value =
        serde_json::from_slice(&sig_out.stdout).expect("parse SIGILL JSON receipt");
    assert_eq!(sig_rcpt["code_blake3"], sig_code_b3);
    assert_eq!(sig_rcpt["return_value"], 132);
    assert_eq!(sig_rcpt["admitted"], false);
    assert_eq!(sig_rcpt["execution_authorized"], true);

    // 3. --require-spec-verified fails closed against non-replayed daemon
    let unverified_out = Command::new(exec_bin)
        .args([
            "--json",
            "--require-spec-verified",
            "--socket",
            sock_path.to_str().expect("sock utf8"),
            "--cache-dir",
            cache_dir.to_str().expect("cache utf8"),
            npkg_path.to_str().expect("npkg utf8"),
        ])
        .output()
        .expect("run noble-exec --require-spec-verified");
    assert_eq!(unverified_out.status.code(), Some(126));
    assert!(
        String::from_utf8_lossy(&unverified_out.stderr).contains(E_SPEC_UNVERIFIED),
        "expected {E_SPEC_UNVERIFIED}, got: {}",
        String::from_utf8_lossy(&unverified_out.stderr)
    );

    // 4. 1-bit tampered / unadmitted .npkg fails closed (exit 126)
    let mut tampered = npkg_bytes;
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    let tampered_path = dir.join("tampered.npkg");
    std::fs::write(&tampered_path, &tampered).expect("write tampered.npkg");
    let tampered_out = Command::new(exec_bin)
        .args([
            "--json",
            "--socket",
            sock_path.to_str().expect("sock utf8"),
            "--cache-dir",
            cache_dir.to_str().expect("cache utf8"),
            tampered_path.to_str().expect("tampered utf8"),
        ])
        .output()
        .expect("run noble-exec on tampered .npkg");
    assert_eq!(tampered_out.status.code(), Some(126));
    assert!(tampered_out.stdout.is_empty());

    handle.shutdown();

    // 5. AgentEvalRuntime::eval receipt reports admitted, spec_verified, code_blake3, return_value, elapsed_us
    //    AND rejects dev-key LMS auth fail-closed!
    let fx = CodeBindFixture::get();
    let code = X86_ZERO_RET_FORMS[0];
    let elf = build_clean_et_dyn_elf("v12_eval_sym", code, 0x1000);
    let spec_id = [0x91u8; 32];
    let npkg_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id: [0x92u8; 32],
        abi_id: [0x93u8; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: "v12_eval_sym",
            exec_offset: 0,
            size_bytes: code.len() as u32,
            stack_bound_bytes: 64,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id,
            target_root: X86_ROOT,
            nld1_bytes: &fx.proof_for(code).nld1,
        }],
    })
    .expect("build npkg v3");
    let view = verify_npkg_v3_structural_bytes(&npkg_v3).expect("structural v3");
    let (stmts, bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), "v12_eval_sym")]);
    let policy = EvalAdmissionPolicy {
        expected_statements: &stmts,
        symbol_bindings: &bindings,
    };
    let grant = EvalCapGrant::strict(4096, 4096, 2_000_000, vec![NpkgCoreIsaProfile::X86_64Avx2]);
    let mut rt = AgentEvalRuntime::new();
    let eval_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*view.spec_id()),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let eval_rcpt = rt
        .eval(
            &npkg_v3,
            &fx.checkpoint,
            policy,
            &eval_auth,
            "v12_eval_sym",
            b"ping",
            &grant,
        )
        .expect("AgentEvalRuntime::eval must succeed");
    assert!(eval_rcpt.admitted);
    assert!(eval_rcpt.spec_verified);
    assert_eq!(
        eval_rcpt.code_blake3,
        noble_verify_core::encode_hex(view.exec_text_blake3())
    );
    assert_eq!(eval_rcpt.return_value, 0);
    assert_eq!(eval_rcpt.elapsed_us, eval_rcpt.total_us);

    // Dev-key LMS auth in AgentEvalRuntime::eval MUST be rejected fail-closed!
    let core_dev_pk = CoreLmsPk::from_bytes(&dev_pk.to_bytes()).expect("core dev pk");
    assert!(is_dev_ci_lms_pubkey(&core_dev_pk));
    let dummy_sig = CoreLmsSig::from_bytes(&dev_signer.sign(0, [0x11u8; 32], b"dev").to_bytes())
        .expect("dev sig bytes");
    let dev_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &core_dev_pk,
        signature: &dummy_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let dev_eval_err = rt
        .eval(
            &npkg_v3,
            &fx.checkpoint,
            policy,
            &dev_auth,
            "v12_eval_sym",
            b"ping",
            &grant,
        )
        .expect_err("dev-key LMS auth MUST fail closed in AgentEvalRuntime::eval");
    assert_eq!(dev_eval_err.code(), E_EVAL_DEV_KEY_FORBIDDEN);
}
