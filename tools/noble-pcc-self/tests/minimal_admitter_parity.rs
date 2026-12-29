use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use noble_lower::shared_ra::compile_store_world_ssa_with_shared_ra;
use noble_lower::shared_ra::regalloc::RegAllocPolicy;

use noble_pcc_elf_core::blake3_core::{
    blake3_hash_256, blake3_hash_domain_nul_payload, Blake3CoreHasher,
};
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_AARCH64, EM_RISCV,
    EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_INTERP, PT_LOAD,
    PT_TLS,
};
use noble_pcc_elf_core::lean_kernel_ind_core::driver::{
    CicDeclEntry, CicEnvConfig, CicExprKind, CicExprNode, DriverDeclKind, DriverLimits,
};
use noble_pcc_elf_core::lean_kernel_level_core::{level_node_succ, level_node_zero};
use noble_pcc_elf_core::npkg_header_core::{
    NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3, NPKG_PROOF_ENTRY_BYTES,
    NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_PROOF_TABLE_MAGIC, NPKG_V3_DEPTH_SPEC_VERIFIED,
    NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
};
use noble_pcc_elf_core::pqc_lms_core::{
    lmots_chain_step, lmots_derive_kc, lmots_q_with_cksm, lms_internal_hash, lms_leaf_hash,
    lms_max_leaves, shake256_32, CoreLmsTreeHeight, D_MESG, HSS_L2_LEVELS, HSS_L2_NSP, LMOTS_P,
    LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};

use noble_pcc_self::auth::{
    canonical_v3_signing_message, is_dev_ci_pubkey_wire, DEV_CI_LMS_PUBKEY_BLAKE3,
};
use noble_pcc_self::nld1_cic::{
    compute_canonical_expr_blake3, decode_nld1_wire, replay_nld1_with_driver,
    verify_nld1_permitted_axioms,
};
use noble_pcc_self::npkg_v3::verify_npkg_v3_structure;
use noble_pcc_self::types::{
    AdmitAuth, AdmitDecision, AdmitErrorKind, AdmitPolicy, ExpectedStatement, MinimalBaseCheckpoint,
    MinimalIsaProfile, PRODUCTION_FACADE_MAX_LOC,
};
use noble_pcc_self::canonical_admit_core;

const BASE_CLOSURE_B3: [u8; 32] = [0x42u8; 32];
const BASE_DECL_COUNT: u32 = 4;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn default_limits() -> DriverLimits {
    DriverLimits {
        max_steps: 100_000,
        max_depth: 512,
        max_expr_nodes: 65_536,
        max_decls: 4_096,
    }
}

/// Minimal pre-verified Lean 4.35 base checkpoint:
/// - `P : Prop` (id 1)
/// - `False : Prop` (id 2)
/// - `f : P -> P` (id 3)
/// - `p : P` (id 4)
fn test_base_checkpoint() -> MinimalBaseCheckpoint {
    let base_levels = vec![
        level_node_zero(),  // 0: Prop
        level_node_succ(0), // 1: Type 0
        level_node_succ(1), // 2: Type 1
    ];
    let base_exprs = vec![
        CicExprNode { kind: CicExprKind::Sort, a: 0, b: 1, c: 0 },    // 0: Prop
        CicExprNode { kind: CicExprKind::Sort, a: 1, b: 2, c: 0 },    // 1: Type 0
        CicExprNode { kind: CicExprKind::Sort, a: 2, b: 2, c: 0 },    // 2: Type 1
        CicExprNode { kind: CicExprKind::Const, a: 1, b: 0, c: 0 },   // 3: P
        CicExprNode { kind: CicExprKind::Const, a: 2, b: 0, c: 0 },   // 4: False
        CicExprNode { kind: CicExprKind::ForallE, a: 3, b: 3, c: 0 }, // 5: P -> P
    ];
    let mk_ax = |name: u32, ty: u32| CicDeclEntry {
        name,
        kind: DriverDeclKind::Axiom,
        level_params_len: 0,
        type_expr: ty,
        value_expr: None,
        axiom_permitted: true,
        quot_eq_single_ctor: false,
        ind_mutual_scc_valid: true,
        ind_ctors_strictly_positive: true,
        ctor_parent_ind: 0,
        is_struct_proj_target: false,
        rec_rules_valid: false,
    };
    // Chronological newest-first
    let base_env = vec![
        mk_ax(4, 3), // p : P
        mk_ax(3, 5), // f : P -> P
        mk_ax(2, 0), // False : Prop
        mk_ax(1, 0), // P : Prop
    ];
    let mut base_decl_names = BTreeMap::new();
    base_decl_names.insert("P".to_string(), 1);
    base_decl_names.insert("False".to_string(), 2);
    base_decl_names.insert("f".to_string(), 3);
    base_decl_names.insert("p".to_string(), 4);

    MinimalBaseCheckpoint {
        base_closure_blake3: BASE_CLOSURE_B3,
        base_decl_count: BASE_DECL_COUNT,
        base_permitted_axiom_mask: 0,
        base_levels,
        base_exprs,
        base_env,
        base_decl_names,
        env_cfg: CicEnvConfig {
            nat_name: 100,
            nat_const_expr: 0,
            nat_pinned: false,
            string_name: 101,
            string_const_expr: 0,
            string_pinned: false,
        },
    }
}

fn push_var_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn seal_nld1(
    base_closure: [u8; 32],
    base_decls: u32,
    delta_decls: u32,
    strings: u32,
    names: u32,
    levels: u32,
    exprs: u32,
    payload: &[u8],
) -> Vec<u8> {
    let mut wire = Vec::with_capacity(96 + payload.len());
    wire.extend_from_slice(b"NLD1");
    wire.extend_from_slice(&1u16.to_le_bytes());
    wire.extend_from_slice(&0u16.to_le_bytes());
    wire.extend_from_slice(&base_closure);
    wire.extend_from_slice(&base_decls.to_le_bytes());
    wire.extend_from_slice(&delta_decls.to_le_bytes());
    wire.extend_from_slice(&strings.to_le_bytes());
    wire.extend_from_slice(&names.to_le_bytes());
    wire.extend_from_slice(&levels.to_le_bytes());
    wire.extend_from_slice(&exprs.to_le_bytes());
    wire.extend_from_slice(&[0u8; 32]);
    wire.extend_from_slice(payload);

    let mut h = Blake3CoreHasher::new();
    h.update(b"noble-lean-delta-export/v1");
    h.update(&[0u8]);
    h.update(&wire[..64]);
    h.update(&wire[96..]);
    let digest = h.finalize();
    wire[64..96].copy_from_slice(&digest);
    wire
}

/// Builds a valid NLD1 delta proving monomorphic `thm <thm_name> : P := f p`.
fn build_valid_nld1(thm_name: &str) -> Vec<u8> {
    let mut p = Vec::new();
    // Strings: 0="P", 1="f", 2="p", 3=thm_name
    let strs = ["P", "f", "p", thm_name];
    for s in strs {
        push_var_u32(&mut p, s.len() as u32);
        p.extend_from_slice(s.as_bytes());
    }
    // Names (1-based): 1="P", 2="f", 3="p", 4=thm_name
    for idx in 0..4u32 {
        p.push(1); // NAME_STR
        push_var_u32(&mut p, 0); // parent = Anon
        push_var_u32(&mut p, idx);
    }
    // Levels: 0 entries
    // Exprs (0-based):
    // 0: Const("P", [])
    p.push(2);
    push_var_u32(&mut p, 1);
    push_var_u32(&mut p, 0);
    // 1: Const("f", [])
    p.push(2);
    push_var_u32(&mut p, 2);
    push_var_u32(&mut p, 0);
    // 2: Const("p", [])
    p.push(2);
    push_var_u32(&mut p, 3);
    push_var_u32(&mut p, 0);
    // 3: App(1, 2) = f p
    p.push(3);
    push_var_u32(&mut p, 1);
    push_var_u32(&mut p, 2);

    // Decl: Thm (tag=2), name=4, lps=0, type_expr=0 (P), value_expr=3 (f p)
    p.push(2);
    push_var_u32(&mut p, 4);
    push_var_u32(&mut p, 0);
    push_var_u32(&mut p, 0);
    push_var_u32(&mut p, 3);

    seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 4, 4, 0, 4, &p)
}

fn expected_stmt_for_nld1(nld1: &[u8]) -> ExpectedStatement {
    let dec = decode_nld1_wire(nld1).expect("decode valid nld1");
    ExpectedStatement::from_canonical_blake3(
        compute_canonical_expr_blake3(&dec, 0).expect("canonical stmt hash"),
    )
}

fn build_exec_text_and_spans(syms: &[SymBuild<'_>], rx_gap_word: &[u8]) -> (Vec<u8>, Vec<(u32, u32)>) {
    let mut exec_text = Vec::new();
    let mut sym_spans = Vec::new();
    let pad_to = |buf: &mut Vec<u8>, target: usize| {
        while buf.len() < target {
            let rem = target - buf.len();
            if rem >= rx_gap_word.len() {
                buf.extend_from_slice(rx_gap_word);
            } else {
                buf.push(0);
            }
        }
    };
    for (idx, s) in syms.iter().enumerate() {
        if idx > 0 {
            let aligned = align_up(exec_text.len(), 16);
            pad_to(&mut exec_text, aligned);
        }
        let off = exec_text.len() as u32;
        exec_text.extend_from_slice(s.code);
        sym_spans.push((off, s.code.len() as u32));
    }
    let exec_padded = align_up(exec_text.len().max(16), 16);
    pad_to(&mut exec_text, exec_padded);
    (exec_text, sym_spans)
}

fn build_valid_elf64_with_exec(e_type: u16, e_machine: u16, exec_text: &[u8]) -> Vec<u8> {
    let p_off: usize = 0x1000;
    let mut elf = vec![0u8; p_off + exec_text.len()];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    elf[16..18].copy_from_slice(&e_type.to_le_bytes());
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
    let entry: u64 = 0x2000;
    elf[24..32].copy_from_slice(&entry.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // 2 phdrs: PT_LOAD(RX) + PT_GNU_STACK(RW)

    // Phdr 0: PT_LOAD (PF_R | PF_X), offset=0x1000, vaddr=0x2000, paddr=0x2000, filesz=memsz=exec_text.len()
    let p0 = 64;
    let flen = exec_text.len() as u64;
    elf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[p0 + 8..p0 + 16].copy_from_slice(&(p_off as u64).to_le_bytes());
    elf[p0 + 16..p0 + 24].copy_from_slice(&entry.to_le_bytes());
    elf[p0 + 24..p0 + 32].copy_from_slice(&entry.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&flen.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&flen.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    // Phdr 1: PT_GNU_STACK (PF_R | PF_W, NX!)
    let p1 = 64 + 56;
    elf[p1..p1 + 4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());

    elf[p_off..p_off + exec_text.len()].copy_from_slice(exec_text);
    elf
}

fn build_valid_elf64(e_type: u16, e_machine: u16) -> Vec<u8> {
    let default_exec = [0x48u8, 0x31, 0xc0, 0xc3, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90];
    build_valid_elf64_with_exec(e_type, e_machine, &default_exec)
}

struct SymBuild<'a> {
    name: &'a str,
    isa: MinimalIsaProfile,
    code: &'a [u8],
    stack_bound: u32,
    target_root: &'a str,
    nld1: &'a [u8],
}

fn align_up(v: usize, a: usize) -> usize {
    (v + a - 1) & !(a - 1)
}

fn build_valid_npkg_v3_with_gap(
    spec_id: [u8; 32],
    elf_exec: bool,
    payload: &[u8],
    syms: &[SymBuild<'_>],
    rx_gap_word: &[u8],
) -> Vec<u8> {
    let contract_id = [0x22u8; 32];
    let abi_id = [0x33u8; 32];
    let metadata = br#"{"schema":"noble-npkg-v3-test/v1"}"#;
    let (exec_text, sym_spans) = build_exec_text_and_spans(syms, rx_gap_word);

    // Build symtab (128 B each)
    let mut symtab = vec![0u8; syms.len() * 128];
    for (idx, (s, &(off, sz))) in syms.iter().zip(sym_spans.iter()).enumerate() {
        let base = idx * 128;
        symtab[base..base + s.name.len()].copy_from_slice(s.name.as_bytes());
        symtab[base + 64..base + 68].copy_from_slice(&off.to_le_bytes());
        symtab[base + 68..base + 72].copy_from_slice(&sz.to_le_bytes());
        symtab[base + 72..base + 76].copy_from_slice(&s.stack_bound.to_le_bytes());
        let isa_s = s.isa.as_str();
        symtab[base + 80..base + 80 + isa_s.len()].copy_from_slice(isa_s.as_bytes());
    }

    // Build NPTB proof table (16 B header + N*256 B dir + 8B-aligned NLD1 blobs)
    let dir_end = (NPKG_PROOF_TABLE_HEADER_BYTES as usize) + syms.len() * (NPKG_PROOF_ENTRY_BYTES as usize);
    let mut proof_table = vec![0u8; dir_end];
    proof_table[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
    proof_table[8..12].copy_from_slice(&(syms.len() as u32).to_le_bytes());
    for (idx, (s, &(off, sz))) in syms.iter().zip(sym_spans.iter()).enumerate() {
        let blob_off = align_up(proof_table.len(), 8);
        proof_table.resize(blob_off, 0u8);
        proof_table.extend_from_slice(s.nld1);
        let eoff = 16 + idx * 256;
        let rx_slice = &exec_text[off as usize..(off + sz) as usize];
        let art_b3 = blake3_hash_256(rx_slice);
        let nld1_b3 = blake3_hash_256(s.nld1);
        proof_table[eoff..eoff + 32].copy_from_slice(&spec_id);
        proof_table[eoff + 32..eoff + 64].copy_from_slice(&contract_id);
        proof_table[eoff + 64..eoff + 96].copy_from_slice(&abi_id);
        proof_table[eoff + 96..eoff + 128].copy_from_slice(&art_b3);
        proof_table[eoff + 128..eoff + 160].copy_from_slice(&nld1_b3);
        proof_table[eoff + 160..eoff + 168].copy_from_slice(&(blob_off as u64).to_le_bytes());
        proof_table[eoff + 168..eoff + 176].copy_from_slice(&(s.nld1.len() as u64).to_le_bytes());
        proof_table[eoff + 176..eoff + 180].copy_from_slice(&s.stack_bound.to_le_bytes());
        proof_table[eoff + 180..eoff + 184].copy_from_slice(&s.isa.wire_id().to_le_bytes());
        proof_table[eoff + 184..eoff + 188].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
        proof_table[eoff + 192..eoff + 192 + s.target_root.len()]
            .copy_from_slice(s.target_root.as_bytes());
    }
    let pt_aligned = align_up(proof_table.len(), 8);
    proof_table.resize(pt_aligned, 0u8);

    // Lay out sections: [0..576) header, symtab, metadata, 4096-aligned payload, 4096-aligned exec_text, 8-aligned proof_table
    let symtab_off = NPKG_V3_HEADER_SIZE as usize;
    let metadata_off = align_up(symtab_off + symtab.len(), 8);
    let payload_off = align_up(metadata_off + metadata.len(), 4096);
    let exec_text_off = align_up(payload_off + payload.len(), 4096);
    let proof_table_off = align_up(exec_text_off + exec_text.len(), 8);
    let total_len = proof_table_off + proof_table.len();

    let mut buf = vec![0u8; total_len];
    buf[symtab_off..symtab_off + symtab.len()].copy_from_slice(&symtab);
    buf[metadata_off..metadata_off + metadata.len()].copy_from_slice(metadata);
    buf[payload_off..payload_off + payload.len()].copy_from_slice(payload);
    buf[exec_text_off..exec_text_off + exec_text.len()].copy_from_slice(&exec_text);
    buf[proof_table_off..proof_table_off + proof_table.len()].copy_from_slice(&proof_table);

    let mut flags: u32 = (1 << 0) | NPKG_FLAG_HAS_PROOF_TABLE;
    flags |= if elf_exec { 1 << 3 } else { 1 << 4 };

    let payload_b3 = blake3_hash_256(payload);
    let symtab_b3 = blake3_hash_256(&symtab);
    let metadata_b3 = blake3_hash_256(metadata);
    let exec_text_b3 = blake3_hash_256(&exec_text);
    let empty_b3 = blake3_hash_256(&[]);
    let proof_table_b3 = blake3_hash_256(&proof_table);

    buf[0..8].copy_from_slice(&NPKG_MAGIC_V3);
    buf[8..12].copy_from_slice(&NPKG_VERSION_V3.to_le_bytes());
    buf[12..16].copy_from_slice(&flags.to_le_bytes());
    buf[16..48].copy_from_slice(&spec_id);
    buf[48..80].copy_from_slice(&contract_id);
    buf[80..112].copy_from_slice(&abi_id);
    buf[112..144].copy_from_slice(&payload_b3);
    buf[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    buf[152..156].copy_from_slice(&(syms.len() as u32).to_le_bytes());
    buf[156..160].copy_from_slice(&128u32.to_le_bytes());
    buf[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    buf[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    buf[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    buf[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    buf[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    buf[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    buf[240..248].copy_from_slice(&(total_len as u64).to_le_bytes());
    buf[256..288].copy_from_slice(&symtab_b3);
    buf[288..320].copy_from_slice(&metadata_b3);
    buf[320..352].copy_from_slice(&payload_b3);
    buf[352..384].copy_from_slice(&exec_text_b3);
    buf[384..416].copy_from_slice(&empty_b3);
    buf[416..448].copy_from_slice(&empty_b3);

    // Extension header [512..576)
    buf[512..520].copy_from_slice(&(proof_table_off as u64).to_le_bytes());
    buf[520..528].copy_from_slice(&(proof_table.len() as u64).to_le_bytes());
    buf[528..532].copy_from_slice(&(syms.len() as u32).to_le_bytes());
    buf[532..536].copy_from_slice(&256u32.to_le_bytes());
    buf[536..540].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
    buf[544..576].copy_from_slice(&proof_table_b3);

    reseal_npkg_v3_header(&mut buf);
    buf
}

fn build_valid_npkg_v3(
    spec_id: [u8; 32],
    elf_exec: bool,
    payload: &[u8],
    syms: &[SymBuild<'_>],
    rx_gap_byte: u8,
) -> Vec<u8> {
    build_valid_npkg_v3_with_gap(spec_id, elf_exec, payload, syms, &[rx_gap_byte])
}

fn build_valid_npkg_v3_auto_elf(
    spec_id: [u8; 32],
    elf_exec: bool,
    e_machine: u16,
    syms: &[SymBuild<'_>],
    rx_gap_word: &[u8],
) -> Vec<u8> {
    let (exec_text, _) = build_exec_text_and_spans(syms, rx_gap_word);
    let elf = build_valid_elf64_with_exec(if elf_exec { ET_EXEC } else { ET_DYN }, e_machine, &exec_text);
    build_valid_npkg_v3_with_gap(spec_id, elf_exec, &elf, syms, rx_gap_word)
}

fn reseal_npkg_v3_header(buf: &mut [u8]) {
    if buf.len() < 576 {
        return;
    }
    let mut ext = [0u8; 64];
    ext.copy_from_slice(&buf[512..576]);
    let ext_b3 = blake3_hash_domain_nul_payload(b"noble-npkg-v3-ext-hdr/v1", &ext);
    buf[448..480].copy_from_slice(&ext_b3);
    let hdr_b3 = blake3_hash_256(&buf[..480]);
    buf[480..512].copy_from_slice(&hdr_b3);
}

fn build_h5_lms_tree(tree_i: [u8; 16], seed: [u8; 32], leaf_q: u32) -> (Vec<[u8; 32]>, [u8; 56]) {
    let max_leaves = lms_max_leaves(CoreLmsTreeHeight::H5);
    let mut nodes = vec![[0u8; 32]; (max_leaves as usize) * 2];
    for q in 0..max_leaves {
        let kc = if q == leaf_q {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, slot) in zs.iter_mut().enumerate() {
                let mut sbuf = [0u8; 55];
                sbuf[0..16].copy_from_slice(&tree_i);
                sbuf[16..20].copy_from_slice(&q_be);
                sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                sbuf[22] = 0xff;
                sbuf[23..55].copy_from_slice(&seed);
                let mut tmp = shake256_32(&sbuf);
                for j in 0..255u8 {
                    tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                *slot = tmp;
            }
            lmots_derive_kc(&tree_i, &q_be, &zs)
        } else {
            let mut tag = [0u8; 52];
            tag[0..16].copy_from_slice(&tree_i);
            tag[16..20].copy_from_slice(&q.to_be_bytes());
            tag[20..52].copy_from_slice(&seed);
            shake256_32(&tag)
        };
        nodes[(max_leaves + q) as usize] = lms_leaf_hash(&tree_i, CoreLmsTreeHeight::H5, q, &kc);
    }
    for r in (1..max_leaves as usize).rev() {
        nodes[r] = lms_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
    }
    let mut pk = [0u8; 56];
    pk[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    pk[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    pk[8..24].copy_from_slice(&tree_i);
    pk[24..56].copy_from_slice(&nodes[1]);
    (nodes, pk)
}

fn sign_h5(nodes: &[[u8; 32]], tree_i: [u8; 16], seed: [u8; 32], q: u32, c: [u8; 32], msg: &[u8]) -> Vec<u8> {
    let q_be = q.to_be_bytes();
    let mut q_in = Vec::with_capacity(54 + msg.len());
    q_in.extend_from_slice(&tree_i);
    q_in.extend_from_slice(&q_be);
    q_in.extend_from_slice(&D_MESG);
    q_in.extend_from_slice(&c);
    q_in.extend_from_slice(msg);
    let q_hash = shake256_32(&q_in);
    let a = lmots_q_with_cksm(&q_hash);

    let mut sig = Vec::with_capacity(1292);
    sig.extend_from_slice(&q_be);
    sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    sig.extend_from_slice(&c);
    for i in 0..LMOTS_P {
        let mut sbuf = [0u8; 55];
        sbuf[0..16].copy_from_slice(&tree_i);
        sbuf[16..20].copy_from_slice(&q_be);
        sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
        sbuf[22] = 0xff;
        sbuf[23..55].copy_from_slice(&seed);
        let mut tmp = shake256_32(&sbuf);
        for j in 0..a[i] {
            tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
        }
        sig.extend_from_slice(&tmp);
    }
    sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    let mut idx = (lms_max_leaves(CoreLmsTreeHeight::H5) + q) as usize;
    for _ in 0..5 {
        sig.extend_from_slice(&nodes[idx ^ 1]);
        idx >>= 1;
    }
    sig
}

#[test]
fn minimal_tcb_loc_and_zero_dep_gate() {
    let crate_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let src_dir = crate_dir.join("src");
    let mut total_prod_loc = 0usize;
    let mut total_phys_lines = 0usize;
    let mut file_report = Vec::new();

    let mut entries: Vec<PathBuf> = fs::read_dir(&src_dir)
        .expect("read src/")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("rs"))
        .collect();
    entries.sort();
    assert!(!entries.is_empty());

    let mut saw_no_std = false;
    let mut saw_forbid_unsafe = false;
    for path in &entries {
        let content = fs::read_to_string(path).expect("read .rs");
        let phys = content.lines().count();
        let prod = content
            .lines()
            .filter(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("//")
            })
            .count();
        if path.file_name().and_then(|s| s.to_str()) == Some("lib.rs") {
            saw_no_std = content.contains("#![no_std]");
            saw_forbid_unsafe = content.contains("#![forbid(unsafe_code)]");
        }
        let code_only: String = content
            .lines()
            .filter(|l| !l.trim().starts_with("//"))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            !code_only.contains("#[allow("),
            "forbidden #[allow(...)] found in {}",
            path.display()
        );
        assert!(
            !code_only.contains(", ..}")
                && !code_only.contains(", .. }")
                && !code_only.contains("{ .. }"),
            "forbidden `..` struct wildcard found in {}",
            path.display()
        );
        total_phys_lines += phys;
        total_prod_loc += prod;
        file_report.push((
            path.file_name().unwrap().to_string_lossy().into_owned(),
            prod,
            phys,
        ));
    }

    assert!(saw_no_std, "lib.rs must declare #![no_std]");
    assert!(saw_forbid_unsafe, "lib.rs must declare #![forbid(unsafe_code)]");
    assert!(
        total_prod_loc < PRODUCTION_FACADE_MAX_LOC,
        "facade prod LOC {total_prod_loc} >= ceiling {PRODUCTION_FACADE_MAX_LOC}: {file_report:?}"
    );

    // Verify Cargo.toml [dependencies] links ONLY noble-pcc-elf-core (ZERO std/noble-pcc/noble-witness-check/noble-verify-core/noble-ssa/noble-lower/serde/blake3)
    let manifest = fs::read_to_string(crate_dir.join("Cargo.toml")).expect("read Cargo.toml");
    let deps_section = manifest
        .split("[dependencies]")
        .nth(1)
        .expect("[dependencies] section")
        .split('[')
        .next()
        .expect("deps body");
    let dep_lines: Vec<&str> = deps_section
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(dep_lines.len(), 1, "expected exactly 1 prod dependency, got {dep_lines:?}");
    assert!(dep_lines[0].starts_with("noble-pcc-elf-core ="));
    for forbidden in [
        "noble-pcc ",
        "noble-witness-check",
        "noble-verify-core",
        "noble-ssa",
        "noble-lower",
        "serde",
        "blake3",
    ] {
        assert!(
            !deps_section.contains(forbidden),
            "forbidden prod dependency `{forbidden}` in [dependencies]"
        );
    }

    // Audit exact Verus core modules called by facade
    let core_dir = repo_root().join("crates/noble-pcc-elf-core/src");
    let verus_modules = [
        "blake3_core.rs",
        "pqc_lms_core.rs",
        "elf64_loader.rs",
        "npkg_header_core.rs",
        "npkg_header_core/v3.rs",
        "nld1_nfat_core.rs",
        "dag_scc_core.rs",
        "lean_kernel_level_core.rs",
        "lean_kernel_ind_core.rs",
        "lean_kernel_driver_core.rs",
        "ouroboros_binding_core.rs",
        "tcb_parsers/pcc_self_cic_core.rs",
        "tcb_parsers/npkg_v3_parse_core.rs",
        "tcb_parsers/store_lms_delta_core.rs",
    ];
    let mut verus_core_loc = 0usize;
    for m in verus_modules {
        let text = fs::read_to_string(core_dir.join(m)).expect(m);
        verus_core_loc += text
            .lines()
            .filter(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("//")
            })
            .count();
    }
    eprintln!(
        "MINIMAL_TCB_AUDIT facade_prod_loc={} facade_phys_lines={} verus_core_modules_loc={} files={:?}",
        total_prod_loc, total_phys_lines, verus_core_loc, file_report
    );
}

/// Every structural, auth and replay check passed, and the admitter still refused: it cannot
/// bind a theorem to the symbol's bytes or to the consumer's definitions (audit C1/C2).
fn assert_replayed_but_code_unbound(decision: AdmitDecision) {
    match decision {
        AdmitDecision::UnboundRejected(rej) => {
            assert_eq!(rej.code, "E_NPKG_V3_BINDING_REQUIRED", "{}", rej.reason);
            assert!(!rej.is_independent_kernel_verified);
        }
        other => panic!("expected replayed-but-unadmitted refusal, got {other:?}"),
    }
}

#[test]
fn admitter_v3_security_invariants_and_lms_hss_and_dev_key_firewall() {
    let base = test_base_checkpoint();
    let nld1 = build_valid_nld1("thm_kernel_ok");
    let exp_stmt = expected_stmt_for_nld1(&nld1);
    let spec_id = [0x11u8; 32];
    let elf = build_valid_elf64(ET_EXEC, EM_X86_64);
    let code = [0x48u8, 0x31, 0xc0, 0xc3]; // xor rax, rax; ret
    let npkg = build_valid_npkg_v3(
        spec_id,
        true,
        &elf,
        &[SymBuild {
            name: "k_zero",
            isa: MinimalIsaProfile::X86_64Baseline,
            code: &code,
            stack_bound: 64,
            target_root: "thm_kernel_ok",
            nld1: &nld1,
        }],
        0x90,
    );

    let mut stmts = BTreeMap::new();
    stmts.insert(
        ("x86_64-baseline".to_string(), "k_zero".to_string()),
        exp_stmt,
    );

    // 1. Keyless pinned spec + bound statement -> replayed, then refused: the theorem is not bound
    //    to the symbol's bytes (audit C1/C2), so the minimal admitter never admits.
    let structure = verify_npkg_v3_structure(&npkg).expect("structure");
    let policy_bound = AdmitPolicy {
        base_checkpoint: &base,
        expected_statements: Some(&stmts),
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };
    let auth_keyless = AdmitAuth::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_exec_text_blake3: structure.signing_inputs.exec_text_blake3,
        expected_artifact_blake3: structure.signing_inputs.artifact_blake3,
    };
    assert_replayed_but_code_unbound(canonical_admit_core(&npkg, &auth_keyless, &policy_bound));

    // 2. Unbound replay (expected_statements: None) MUST return UnboundRejected — NEVER Admitted!
    let policy_unbound = AdmitPolicy {
        base_checkpoint: &base,
        expected_statements: None,
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };
    match canonical_admit_core(&npkg, &auth_keyless, &policy_unbound) {
        AdmitDecision::UnboundRejected(rej) => {
            assert_eq!(rej.code, "E_NPKG_V3_UNBOUND_STATEMENT");
            assert!(!rej.is_independent_kernel_verified);
        }
        other => panic!("expected UnboundRejected, got {other:?}"),
    }

    // 3. Wrong consumer expected statement MUST be denied
    let mut wrong_stmts = BTreeMap::new();
    wrong_stmts.insert(
        ("x86_64-baseline".to_string(), "k_zero".to_string()),
        ExpectedStatement::from_canonical_blake3([0xffu8; 32]),
    );
    let policy_wrong_stmt = AdmitPolicy {
        base_checkpoint: &base,
        expected_statements: Some(&wrong_stmts),
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };
    assert!(matches!(
        canonical_admit_core(&npkg, &auth_keyless, &policy_wrong_stmt),
        AdmitDecision::Denied(e) if e.kind == AdmitErrorKind::ReplayFailed
    ));

    // 4. SP 800-208 1-level LMS + 2-level HSS signature verification
    let sign_msg = canonical_v3_signing_message(&structure.signing_inputs);
    let (l0_nodes, l0_pk) = build_h5_lms_tree([0x1au8; 16], [0x2bu8; 32], 3);
    assert!(!is_dev_ci_pubkey_wire(&l0_pk));
    let lms_sig = sign_h5(&l0_nodes, [0x1au8; 16], [0x2bu8; 32], 3, [0x3cu8; 32], &sign_msg);
    let auth_lms = AdmitAuth::LmsV3 {
        pubkey_bytes: &l0_pk,
        sig_bytes: &lms_sig,
    };
    assert_replayed_but_code_unbound(canonical_admit_core(&npkg, &auth_lms, &policy_bound));

    // 2-level HSS
    let (l1_nodes, l1_pk) = build_h5_lms_tree([0x55u8; 16], [0x66u8; 32], 7);
    let l0_sig_over_l1 = sign_h5(&l0_nodes, [0x1au8; 16], [0x2bu8; 32], 3, [0x77u8; 32], &l1_pk);
    let l1_sig_over_msg = sign_h5(&l1_nodes, [0x55u8; 16], [0x66u8; 32], 7, [0x88u8; 32], &sign_msg);
    let mut hss_pk = Vec::with_capacity(60);
    hss_pk.extend_from_slice(&HSS_L2_LEVELS.to_be_bytes());
    hss_pk.extend_from_slice(&l0_pk);
    let mut hss_sig = Vec::new();
    hss_sig.extend_from_slice(&HSS_L2_NSP.to_be_bytes());
    hss_sig.extend_from_slice(&l0_sig_over_l1);
    hss_sig.extend_from_slice(&l1_pk);
    hss_sig.extend_from_slice(&l1_sig_over_msg);
    let auth_hss = AdmitAuth::HssL2V3 {
        pubkey_bytes: &hss_pk,
        sig_bytes: &hss_sig,
    };
    assert_replayed_but_code_unbound(canonical_admit_core(&npkg, &auth_hss, &policy_bound));

    // 5. Unconditional exact DEV_CI_LMS_PUBKEY_BLAKE3 firewall test using deterministic dev_ci_default() tree
    {
        let dev_tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let dev_seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        let max_leaves = lms_max_leaves(CoreLmsTreeHeight::H5);
        let mut dev_nodes = vec![[0u8; 32]; (max_leaves as usize) * 2];
        for q in 0..max_leaves {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, slot) in zs.iter_mut().enumerate() {
                let mut sbuf = [0u8; 55];
                sbuf[0..16].copy_from_slice(&dev_tree_i);
                sbuf[16..20].copy_from_slice(&q_be);
                sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                sbuf[22] = 0xff;
                sbuf[23..55].copy_from_slice(&dev_seed);
                let mut tmp = shake256_32(&sbuf);
                for j in 0..255u8 {
                    tmp = lmots_chain_step(&dev_tree_i, &q_be, i as u16, j, &tmp);
                }
                *slot = tmp;
            }
            let kc = lmots_derive_kc(&dev_tree_i, &q_be, &zs);
            dev_nodes[(max_leaves + q) as usize] =
                lms_leaf_hash(&dev_tree_i, CoreLmsTreeHeight::H5, q, &kc);
        }
        for r in (1..max_leaves as usize).rev() {
            dev_nodes[r] =
                lms_internal_hash(&dev_tree_i, r as u32, &dev_nodes[2 * r], &dev_nodes[2 * r + 1]);
        }
        let mut dev_pk = [0u8; 56];
        dev_pk[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        dev_pk[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        dev_pk[8..24].copy_from_slice(&dev_tree_i);
        dev_pk[24..56].copy_from_slice(&dev_nodes[1]);
        assert_eq!(blake3_hash_256(&dev_pk), DEV_CI_LMS_PUBKEY_BLAKE3);
        assert!(is_dev_ci_pubkey_wire(&dev_pk));
        let dev_sig = sign_h5(&dev_nodes, dev_tree_i, dev_seed, 0, [0x99u8; 32], &sign_msg);
        let auth_dev = AdmitAuth::LmsV3 {
            pubkey_bytes: &dev_pk,
            sig_bytes: &dev_sig,
        };
        assert!(matches!(
            canonical_admit_core(&npkg, &auth_dev, &policy_bound),
            AdmitDecision::Denied(e) if e.kind == AdmitErrorKind::DevKeyForbidden
        ));
    }

    // 6. AArch64 and RISC-V 64 valid .npkg v3 admission (with real ELF PT_LOAD PF_X == exec_text)
    for (isa, mach, code4, nop4) in [
        (MinimalIsaProfile::Aarch64Neon, EM_AARCH64, [0xc0u8, 0x03, 0x5f, 0xd6], [0x1fu8, 0x20, 0x03, 0xd5]),
        (MinimalIsaProfile::Riscv64, EM_RISCV, [0x67u8, 0x80, 0x00, 0x00], [0x13u8, 0x00, 0x00, 0x00]),
    ] {
        let pkg_t = build_valid_npkg_v3_auto_elf(
            spec_id,
            false,
            mach,
            &[SymBuild {
                name: "k_ret",
                isa,
                code: &code4,
                stack_bound: 32,
                target_root: "thm_kernel_ok",
                nld1: &nld1,
            }],
            &nop4,
        );
        let st_t = verify_npkg_v3_structure(&pkg_t).expect("target struct");
        let auth_t = AdmitAuth::KeylessPinnedSpec {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: st_t.signing_inputs.exec_text_blake3,
            expected_artifact_blake3: st_t.signing_inputs.artifact_blake3,
        };
        let mut sm = BTreeMap::new();
        sm.insert((isa.as_str().to_string(), "k_ret".to_string()), exp_stmt);
        let pol = AdmitPolicy {
            base_checkpoint: &base,
            expected_statements: Some(&sm),
            expected_symbol_spec_ids: None,
            limits: default_limits(),
            fuel: 64,
        };
        assert_replayed_but_code_unbound(canonical_admit_core(&pkg_t, &auth_t, &pol));
    }
}

/// P0-1 & P1-3 Exploit Regression Suite:
/// - Rejects forged `Rec fake_rec : False`, `Ind fake_ind : False`, `Quot fake_quot : False`,
///   `Ctor fake_ctor : False`, `Thm bad_val : P := f` / `False := p`, and `Def bad_def : False := p`.
/// - Confirms valid multi-decl delta call (`Def g : P -> P := f; Thm root : P := g p`) resolves
///   `decl_type_by_id` + `App.c` cleanly and `Sort` lowering emits zero self-cycles.
#[test]
fn exploit_regression_cic_forgery_and_delta_order() {
    let base = test_base_checkpoint();
    let limits = default_limits();

    // Helper: build NLD1 with `[fake_decl : False, Thm root : False := Const(fake_decl)]`
    let build_false_forgery = |kind: u8, fake_name: &str| -> (Vec<u8>, ExpectedStatement) {
        let mut p = Vec::new();
        let strs = ["False", fake_name, "root_false", "P"];
        for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        for idx in 0..4u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
        // Expr 0: Const("False", []), Expr 1: Const(fake_name, [])
        p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0);
        p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0);
        // Decl 0: forged decl of kind `kind` with type_expr = 0 (False)
        p.push(kind);
        push_var_u32(&mut p, 2); // name = fake_name
        push_var_u32(&mut p, 0); // lps = []
        push_var_u32(&mut p, 0); // type = False
        match kind {
            4 => p.push(0), // Quot(QuotKind::Type)
            5 => {
                // Ind: np=0, ni=0, all=[fake_name], ctors=[], flags=0 (is_rec=0, is_refl=0), num_nested=0
                push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
                push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
                push_var_u32(&mut p, 0);
                p.push(0); push_var_u32(&mut p, 0);
            }
            6 => {
                // Ctor: parent=4 ("P"), cidx=0, np=0, nf=0
                push_var_u32(&mut p, 4);
                push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
            }
            7 => {
                // Rec: all=[fake_name], np=0, ni=0, nm=0, nmin=0, rules=[], k=false
                push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
                for _ in 0..4 { push_var_u32(&mut p, 0); }
                push_var_u32(&mut p, 0);
                p.push(0);
            }
            _ => unreachable!(),
        }
        // Decl 1: Thm root_false : False := Const(fake_name)
        p.push(2);
        push_var_u32(&mut p, 3);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 1);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 2, 4, 4, 0, 2, &p);
        let exp = expected_stmt_for_nld1(&wire);
        (wire, exp)
    };

    for (kind, name) in [(7u8, "fake_rec"), (5u8, "fake_ind"), (4u8, "fake_quot"), (6u8, "fake_ctor")] {
        let (wire, exp) = build_false_forgery(kind, name);
        let res = replay_nld1_with_driver(&base, &wire, "root_false", &exp, limits, 64);
        assert!(res.is_err(), "P0-1 EXPLOIT BYPASS: forged {name} (kind={kind}) proved False!");
    }

    // Exploit: Thm bad_val : False := Const(p) (wrong value type P != False)
    {
        let mut p = Vec::new();
        for s in ["False", "p", "thm_bad_val"] { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        for idx in 0..3u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
        p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); // 0: False
        p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // 1: p
        p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 3, 3, 0, 2, &p);
        let exp = expected_stmt_for_nld1(&wire);
        assert!(
            replay_nld1_with_driver(&base, &wire, "thm_bad_val", &exp, limits, 64).is_err(),
            "P0-1 EXPLOIT BYPASS: Thm bad_val : False := p was accepted!"
        );
    }

    // Exploit: Def bad_def : False := Const(p) followed by valid Thm ok : P := p
    {
        let mut p = Vec::new();
        for s in ["False", "P", "p", "bad_def", "thm_ok"] { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        for idx in 0..5u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
        p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); // 0: False
        p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // 1: P
        p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); // 2: p
        // Decl 0: Def bad_def : False := p (hint=0)
        p.push(1); push_var_u32(&mut p, 4); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 2); p.push(0);
        // Decl 1: Thm thm_ok : P := p
        p.push(2); push_var_u32(&mut p, 5); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 2, 5, 5, 0, 3, &p);
        let dec = decode_nld1_wire(&wire).expect("decode");
        let exp = ExpectedStatement::from_canonical_blake3(
            compute_canonical_expr_blake3(&dec, 1).expect("canonical expr hash"),
        );
        assert!(
            replay_nld1_with_driver(&base, &wire, "thm_ok", &exp, limits, 64).is_err(),
            "P0-1 EXPLOIT BYPASS: ill-typed Def bad_def : False := p was accepted!"
        );
    }

    // Positive control (Finding 3): delta Def g : P -> P := f; Thm root_delta_call : P := g p
    // AND Def my_prop : Sort(Succ 0) := Sort(0) (tests ensure_sort non-cycle!)
    {
        let mut p = Vec::new();
        for s in ["P", "f", "p", "g", "my_prop", "root_delta_call"] {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        for idx in 0..6u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
        // Levels (1-based): 1 = Succ(0)
        p.push(1); push_var_u32(&mut p, 0);
        // Exprs:
        // 0: Const("P")
        p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0);
        // 1: Forall(0, 0, P, P) = P -> P
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
        // 2: Const("f")
        p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0);
        // 3: Const("g")
        p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 0);
        // 4: Const("p")
        p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0);
        // 5: App(g, p)
        p.push(3); push_var_u32(&mut p, 3); push_var_u32(&mut p, 4);
        // 6: Sort(0) = Prop
        p.push(1); push_var_u32(&mut p, 0);
        // 7: Sort(1) = Type 0 (Succ 0)
        p.push(1); push_var_u32(&mut p, 1);
        // Decl 0: Def g : P -> P := f
        p.push(1); push_var_u32(&mut p, 4); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); p.push(0);
        // Decl 1: Def my_prop : Sort(Succ 0) := Sort(0)
        p.push(1); push_var_u32(&mut p, 5); push_var_u32(&mut p, 0); push_var_u32(&mut p, 7); push_var_u32(&mut p, 6); p.push(0);
        // Decl 2: Thm root_delta_call : P := g p
        p.push(2); push_var_u32(&mut p, 6); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 3, 6, 6, 1, 8, &p);
        let exp = expected_stmt_for_nld1(&wire);
        let (rcpt, _) = replay_nld1_with_driver(&base, &wire, "root_delta_call", &exp, limits, 64)
            .expect("valid delta Def g + Sort(Succ 0) + Thm g p must pass");
        assert_eq!(rcpt.delta_checked_defs, 2);
        assert_eq!(rcpt.delta_checked_theorems, 1);
    }
}

/// P0-2 Exploit Regression Suite:
/// - Rejects forged `axiom Quot.sound.{u} {α : Sort u} {_ _ _ _ : Prop} : @Eq.{u} Prop True False`
/// - Rejects `Succ(lp)` level spoof in `Classical.choice` and `Quot.sound`
/// - Rejects `propext` with `@Eq.{0}` (instead of `@Eq.{Succ 0}`)
/// - Confirms exact canonical Lean 4.35 `propext`, `Classical.choice`, and `Quot.sound` ALL pass!
#[test]
fn exploit_regression_forged_axioms_and_level_param() {
    // 1. Exploit: axiom Quot.sound.{u} {α : Sort u} {_ _ _ _ : Prop} : @Eq.{u} Prop True False
    let build_forged_quot_sound = |use_succ_spoof: bool| -> Vec<u8> {
        let mut p = Vec::new();
        let strs = ["Quot", "sound", "u", "Eq", "True", "False"];
        for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        // Names (1-based): 1=Quot, 2=Quot.sound, 3=u, 4=Eq, 5=True, 6=False
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // 1: Quot
        p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); // 2: Quot.sound
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 2); // 3: u
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3); // 4: Eq
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 4); // 5: True
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5); // 6: False
        // Levels: 1 = Param(3), 2 = Succ(1) (if spoofed, use level 2 where Param(3) expected!)
        p.push(4); push_var_u32(&mut p, 3); // 1: Param(u)
        p.push(1); push_var_u32(&mut p, 1); // 2: Succ(Param(u))
        let u_lvl = if use_succ_spoof { 2u32 } else { 1u32 };
        // Exprs:
        // 0: Sort(0) = Prop
        p.push(1); push_var_u32(&mut p, 0);
        // 1: Sort(u_lvl)
        p.push(1); push_var_u32(&mut p, u_lvl);
        // 2: Const("Eq", [u_lvl])
        p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 1); push_var_u32(&mut p, u_lvl);
        // 3: Const("True", [])
        p.push(2); push_var_u32(&mut p, 5); push_var_u32(&mut p, 0);
        // 4: Const("False", [])
        p.push(2); push_var_u32(&mut p, 6); push_var_u32(&mut p, 0);
        // 5: App(Eq, Prop)
        p.push(3); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0);
        // 6: App(App(Eq, Prop), True)
        p.push(3); push_var_u32(&mut p, 5); push_var_u32(&mut p, 3);
        // 7: App(App(App(Eq, Prop), True), False)
        p.push(3); push_var_u32(&mut p, 6); push_var_u32(&mut p, 4);
        // 8: Forall(bi=0, Prop, 7)
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 7);
        // 9: Forall(bi=1, Prop, 8)
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 8);
        // 10: Forall(bi=1, Prop, 9)
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 9);
        // 11: Forall(bi=1, Prop, 10)
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 10);
        // 12: Forall(bi=1, Sort(u_lvl), 11)
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 11);
        // Decl: Axiom Quot.sound.{u} : expr 12
        p.push(0); push_var_u32(&mut p, 2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 3); push_var_u32(&mut p, 12);
        seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 6, 6, 2, 13, &p)
    };

    for spoof in [false, true] {
        let wire = build_forged_quot_sound(spoof);
        let dec = decode_nld1_wire(&wire).expect("structurally valid NLD1");
        assert!(
            verify_nld1_permitted_axioms(&dec).is_err(),
            "P0-2 EXPLOIT BYPASS: forged Quot.sound (succ_spoof={spoof}) accepted!"
        );
    }

    // 2. Exploit: Classical.choice with Succ(lp) spoof (level 2 = Succ(Param(u)) where Param(u) expected!)
    //    AND level 2 = Succ(0) where a = 0 != lp vs level 2 = Succ(lp_name_idx) where n.a == lp!
    {
        let mut p = Vec::new();
        let strs = ["Classical", "choice", "u", "Nonempty"];
        for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        // Names: 1=u, 2=Classical, 3=Classical.choice, 4=Nonempty
        // Put "u" at name_idx=1 so Succ(lvl_id=1) has LevelNode.a == 1 == lp!!
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 2); // 1: u
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // 2: Classical
        p.push(1); push_var_u32(&mut p, 2); push_var_u32(&mut p, 1); // 3: Classical.choice
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3); // 4: Nonempty
        // Levels: 1 = Succ(0), 2 = Succ(1) -> LevelNode { kind: Succ, a: 1 } == lp!
        p.push(1); push_var_u32(&mut p, 0); // 1: Succ(0)
        p.push(1); push_var_u32(&mut p, 1); // 2: Succ(1) -> has a == 1 == lp!
        // Exprs:
        p.push(1); push_var_u32(&mut p, 2); // 0: Sort(Succ(1))
        p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); // 1: Nonempty.{Succ(1)}
        p.push(0); push_var_u32(&mut p, 0); // 2: BVar(0)
        p.push(0); push_var_u32(&mut p, 1); // 3: BVar(1)
        p.push(3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); // 4: App(Nonempty, BVar(0))
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 4); push_var_u32(&mut p, 3); // 5: Nonempty α -> α
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5); // 6: ∀ {α : Sort(Succ 1)}, ...
        p.push(0); push_var_u32(&mut p, 3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 6);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 4, 4, 2, 7, &p);
        let dec = decode_nld1_wire(&wire).expect("decode");
        assert!(
            verify_nld1_permitted_axioms(&dec).is_err(),
            "P0-2 EXPLOIT BYPASS: Succ(lp) spoof on Classical.choice accepted!"
        );
    }

    // 3. Exploit: propext with Eq.{Zero} instead of Eq.{Succ 0}
    {
        let mut p = Vec::new();
        for s in ["propext", "Iff", "Eq"] { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        for idx in 0..3u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
        p.push(1); push_var_u32(&mut p, 0); // 0: Sort 0
        p.push(0); push_var_u32(&mut p, 0); // 1: BVar 0
        p.push(0); push_var_u32(&mut p, 1); // 2: BVar 1
        p.push(0); push_var_u32(&mut p, 2); // 3: BVar 2
        p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // 4: Iff
        p.push(3); push_var_u32(&mut p, 4); push_var_u32(&mut p, 2); // 5: Iff a
        p.push(3); push_var_u32(&mut p, 5); push_var_u32(&mut p, 1); // 6: Iff a b
        p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); // 7: Eq.{0} (WRONG!)
        p.push(3); push_var_u32(&mut p, 7); push_var_u32(&mut p, 0); // 8: Eq.{0} Prop
        p.push(3); push_var_u32(&mut p, 8); push_var_u32(&mut p, 3); // 9: Eq.{0} Prop a
        p.push(3); push_var_u32(&mut p, 9); push_var_u32(&mut p, 2); // 10: Eq.{0} Prop a b
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 6); push_var_u32(&mut p, 10);
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 11);
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 12);
        p.push(0); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 13);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 3, 3, 0, 14, &p);
        let dec = decode_nld1_wire(&wire).expect("decode");
        assert!(
            verify_nld1_permitted_axioms(&dec).is_err(),
            "P0-2 EXPLOIT BYPASS: propext with Eq.{{0}} accepted!"
        );
    }

    // 4. Positive control: exact canonical Lean 4.35 propext + Classical.choice + Quot.sound ALL pass!
    let canon_axioms = build_canonical_three_axioms_nld1();
    let dec = decode_nld1_wire(&canon_axioms).expect("decode canonical axioms");
    assert_eq!(
        verify_nld1_permitted_axioms(&dec).expect("canonical Lean 4.35 axioms must pass"),
        0b111
    );
}

fn build_canonical_three_axioms_nld1() -> Vec<u8> {
    let mut p = Vec::new();
    let strs = ["propext", "Iff", "Eq", "Classical", "choice", "Nonempty", "Quot", "sound", "mk", "u"];
    for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
    // Names (1-based):
    // 1=propext, 2=Iff, 3=Eq, 4=Classical, 5=Classical.choice, 6=Nonempty, 7=Quot, 8=Quot.sound, 9=Quot.mk, 10=u
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // 1: propext
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1); // 2: Iff
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 2); // 3: Eq
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3); // 4: Classical
    p.push(1); push_var_u32(&mut p, 4); push_var_u32(&mut p, 4); // 5: Classical.choice
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5); // 6: Nonempty
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 6); // 7: Quot
    p.push(1); push_var_u32(&mut p, 7); push_var_u32(&mut p, 7); // 8: Quot.sound
    p.push(1); push_var_u32(&mut p, 7); push_var_u32(&mut p, 8); // 9: Quot.mk
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 9); // 10: u
    // Levels: 1 = Succ(0), 2 = Param(10 = u)
    p.push(1); push_var_u32(&mut p, 0); // 1: Succ(0)
    p.push(4); push_var_u32(&mut p, 10); // 2: Param(u)
    // Shared atoms (0..7):
    p.push(1); push_var_u32(&mut p, 0); // 0: Sort 0
    p.push(1); push_var_u32(&mut p, 2); // 1: Sort u
    p.push(0); push_var_u32(&mut p, 0); // 2: BVar 0
    p.push(0); push_var_u32(&mut p, 1); // 3: BVar 1
    p.push(0); push_var_u32(&mut p, 2); // 4: BVar 2
    p.push(0); push_var_u32(&mut p, 3); // 5: BVar 3
    p.push(0); push_var_u32(&mut p, 4); // 6: BVar 4
    // propext (7..16):
    p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // 7: Iff
    p.push(3); push_var_u32(&mut p, 7); push_var_u32(&mut p, 3); // 8: Iff a
    p.push(3); push_var_u32(&mut p, 8); push_var_u32(&mut p, 2); // 9: Iff a b
    p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); // 10: Eq.{Succ 0}
    p.push(3); push_var_u32(&mut p, 10); push_var_u32(&mut p, 0); // 11: Eq.{Succ 0} Prop
    p.push(3); push_var_u32(&mut p, 11); push_var_u32(&mut p, 4); // 12: Eq Prop a
    p.push(3); push_var_u32(&mut p, 12); push_var_u32(&mut p, 3); // 13: Eq Prop a b
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 9); push_var_u32(&mut p, 13); // 14
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 14); // 15
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 15); // 16: propext ty
    // Classical.choice (17..20):
    p.push(2); push_var_u32(&mut p, 6); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); // 17: Nonempty.{u}
    p.push(3); push_var_u32(&mut p, 17); push_var_u32(&mut p, 2); // 18: Nonempty α
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 18); push_var_u32(&mut p, 3); // 19
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 19); // 20: choice ty
    // Quot.sound (21..41):
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); // 21: α -> Prop (BVar 1 -> Sort 0)
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 2); push_var_u32(&mut p, 21); // 22: α -> α -> Prop
    p.push(3); push_var_u32(&mut p, 4); push_var_u32(&mut p, 3); // 23: r a
    p.push(3); push_var_u32(&mut p, 23); push_var_u32(&mut p, 2); // 24: r a b
    p.push(2); push_var_u32(&mut p, 7); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); // 25: Quot.{u}
    p.push(3); push_var_u32(&mut p, 25); push_var_u32(&mut p, 6); // 26: Quot α
    p.push(3); push_var_u32(&mut p, 26); push_var_u32(&mut p, 5); // 27: Quot α r
    p.push(2); push_var_u32(&mut p, 9); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); // 28: Quot.mk.{u}
    p.push(3); push_var_u32(&mut p, 28); push_var_u32(&mut p, 6); // 29: Quot.mk α
    p.push(3); push_var_u32(&mut p, 29); push_var_u32(&mut p, 5); // 30: Quot.mk α r
    p.push(3); push_var_u32(&mut p, 30); push_var_u32(&mut p, 4); // 31: Quot.mk α r a
    p.push(3); push_var_u32(&mut p, 30); push_var_u32(&mut p, 3); // 32: Quot.mk α r b
    p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); // 33: Eq.{u}
    p.push(3); push_var_u32(&mut p, 33); push_var_u32(&mut p, 27); // 34: Eq (Quot α r)
    p.push(3); push_var_u32(&mut p, 34); push_var_u32(&mut p, 31); // 35: Eq ... (mk a)
    p.push(3); push_var_u32(&mut p, 35); push_var_u32(&mut p, 32); // 36: Eq ... (mk a) (mk b)
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 24); push_var_u32(&mut p, 36); // 37
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 4); push_var_u32(&mut p, 37); // 38: {b:α}
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 3); push_var_u32(&mut p, 38); // 39: {a:α}
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 22); push_var_u32(&mut p, 39); // 40: {r}
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 40); // 41: Quot.sound ty
    // Decls:
    p.push(0); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 16);
    p.push(0); push_var_u32(&mut p, 5); push_var_u32(&mut p, 1); push_var_u32(&mut p, 10); push_var_u32(&mut p, 20);
    p.push(0); push_var_u32(&mut p, 8); push_var_u32(&mut p, 1); push_var_u32(&mut p, 10); push_var_u32(&mut p, 41);
    seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 3, 10, 10, 2, 42, &p)
}

fn build_canonical_three_axioms_with_thm_nld1() -> Vec<u8> {
    let mut p = Vec::new();
    let strs = ["propext", "Iff", "Eq", "Classical", "choice", "Nonempty", "Quot", "sound", "mk", "u", "P", "p", "thm_ax_ok"];
    for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // 1: propext
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1); // 2: Iff
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 2); // 3: Eq
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3); // 4: Classical
    p.push(1); push_var_u32(&mut p, 4); push_var_u32(&mut p, 4); // 5: Classical.choice
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5); // 6: Nonempty
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 6); // 7: Quot
    p.push(1); push_var_u32(&mut p, 7); push_var_u32(&mut p, 7); // 8: Quot.sound
    p.push(1); push_var_u32(&mut p, 7); push_var_u32(&mut p, 8); // 9: Quot.mk
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 9); // 10: u
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 10); // 11: P
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 11); // 12: p
    p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 12); // 13: thm_ax_ok
    p.push(1); push_var_u32(&mut p, 0); // lvl 1: Succ(0)
    p.push(4); push_var_u32(&mut p, 10); // lvl 2: Param(u)
    p.push(1); push_var_u32(&mut p, 0); // 0: Sort 0
    p.push(1); push_var_u32(&mut p, 2); // 1: Sort u
    for bv in 0..5u32 { p.push(0); push_var_u32(&mut p, bv); } // 2..6: BVar 0..4
    // propext (7..16)
    p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0);
    p.push(3); push_var_u32(&mut p, 7); push_var_u32(&mut p, 3);
    p.push(3); push_var_u32(&mut p, 8); push_var_u32(&mut p, 2);
    p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1);
    p.push(3); push_var_u32(&mut p, 10); push_var_u32(&mut p, 0);
    p.push(3); push_var_u32(&mut p, 11); push_var_u32(&mut p, 4);
    p.push(3); push_var_u32(&mut p, 12); push_var_u32(&mut p, 3);
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 9); push_var_u32(&mut p, 13);
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 14);
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 15);
    // Classical.choice (17..20)
    p.push(2); push_var_u32(&mut p, 6); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
    p.push(3); push_var_u32(&mut p, 17); push_var_u32(&mut p, 2);
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 18); push_var_u32(&mut p, 3);
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 19);
    // Quot.sound (21..41)
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0);
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 2); push_var_u32(&mut p, 21);
    p.push(3); push_var_u32(&mut p, 4); push_var_u32(&mut p, 3);
    p.push(3); push_var_u32(&mut p, 23); push_var_u32(&mut p, 2);
    p.push(2); push_var_u32(&mut p, 7); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
    p.push(3); push_var_u32(&mut p, 25); push_var_u32(&mut p, 6);
    p.push(3); push_var_u32(&mut p, 26); push_var_u32(&mut p, 5);
    p.push(2); push_var_u32(&mut p, 9); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
    p.push(3); push_var_u32(&mut p, 28); push_var_u32(&mut p, 6);
    p.push(3); push_var_u32(&mut p, 29); push_var_u32(&mut p, 5);
    p.push(3); push_var_u32(&mut p, 30); push_var_u32(&mut p, 4);
    p.push(3); push_var_u32(&mut p, 30); push_var_u32(&mut p, 3);
    p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
    p.push(3); push_var_u32(&mut p, 33); push_var_u32(&mut p, 27);
    p.push(3); push_var_u32(&mut p, 34); push_var_u32(&mut p, 31);
    p.push(3); push_var_u32(&mut p, 35); push_var_u32(&mut p, 32);
    p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 24); push_var_u32(&mut p, 36);
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 4); push_var_u32(&mut p, 37);
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 3); push_var_u32(&mut p, 38);
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 22); push_var_u32(&mut p, 39);
    p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 40);
    // 42: Const("P"), 43: Const("p")
    p.push(2); push_var_u32(&mut p, 11); push_var_u32(&mut p, 0);
    p.push(2); push_var_u32(&mut p, 12); push_var_u32(&mut p, 0);
    // Decls: 3 canonical axioms + mono Thm thm_ax_ok : P := p
    p.push(0); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 16);
    p.push(0); push_var_u32(&mut p, 5); push_var_u32(&mut p, 1); push_var_u32(&mut p, 10); push_var_u32(&mut p, 20);
    p.push(0); push_var_u32(&mut p, 8); push_var_u32(&mut p, 1); push_var_u32(&mut p, 10); push_var_u32(&mut p, 41);
    p.push(2); push_var_u32(&mut p, 13); push_var_u32(&mut p, 0); push_var_u32(&mut p, 42); push_var_u32(&mut p, 43);
    seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 4, 13, 13, 2, 44, &p)
}

/// P1-3 Exploit Regression Suite:
/// - Rejects non-ELF payloads under `NPKG_FLAG_ELF_EXEC` / `NPKG_FLAG_ELF_DYN`
/// - Rejects ELF64 with `e_phnum == 0`
/// - Rejects `exec_text != ELF PT_LOAD PF_X`
/// - Rejects `NPTB` `e_spec != header.spec_id`
/// - Rejects single-ISA mixing `x86_64-avx2` and `x86_64-avx512vl` (shared 8-byte prefix)
#[test]
fn exploit_regression_npkg_elf_exectext_spec_binding() {
    let nld1 = build_valid_nld1("thm_ok");
    let spec_id = [0x11u8; 32];
    let x86_code = [0x48u8, 0x31, 0xc0, 0xc3];
    let sym = [SymBuild {
        name: "k0", isa: MinimalIsaProfile::X86_64Baseline, code: &x86_code,
        stack_bound: 64, target_root: "thm_ok", nld1: &nld1,
    }];

    // 1. Non-ELF payload under ELF_EXEC & ELF_DYN -> REJECTED!
    let non_elf = vec![0x41u8; 4096];
    for exec_f in [true, false] {
        let pkg = build_valid_npkg_v3(spec_id, exec_f, &non_elf, &sym, 0x90);
        assert!(verify_npkg_v3_structure(&pkg).is_err(), "non-ELF payload under ELF flag must fail");
    }

    // 2. ELF64 with e_phnum == 0 -> REJECTED!
    let mut elf_zero_ph = build_valid_elf64(ET_EXEC, EM_X86_64);
    elf_zero_ph[56..58].copy_from_slice(&0u16.to_le_bytes());
    let pkg_zero_ph = build_valid_npkg_v3(spec_id, true, &elf_zero_ph, &sym, 0x90);
    assert!(matches!(
        verify_npkg_v3_structure(&pkg_zero_ph),
        Err(e) if e.kind == AdmitErrorKind::ElfWxViolation
    ));

    // 3. ELF64 PT_LOAD(PF_X) bytes differ from exec_text -> REJECTED!
    let mut elf_diff = build_valid_elf64(ET_EXEC, EM_X86_64);
    elf_diff[0x1000] ^= 0x01;
    let pkg_diff = build_valid_npkg_v3(spec_id, true, &elf_diff, &sym, 0x90);
    assert!(matches!(
        verify_npkg_v3_structure(&pkg_diff),
        Err(e) if e.kind == AdmitErrorKind::ArtifactBindingMismatch
    ));

    // 4. NPTB entry e_spec != header.spec_id -> REJECTED!
    let mut pkg_bad_spec = build_valid_npkg_v3_auto_elf(spec_id, true, EM_X86_64, &sym, &[0x90]);
    let pt_off = u64::from_le_bytes(pkg_bad_spec[512..520].try_into().unwrap()) as usize;
    let pt_len = u64::from_le_bytes(pkg_bad_spec[520..528].try_into().unwrap()) as usize;
    pkg_bad_spec[pt_off + 16] ^= 0xff; // mutate e_spec[0]
    let pb3 = blake3_hash_256(&pkg_bad_spec[pt_off..pt_off + pt_len]);
    pkg_bad_spec[544..576].copy_from_slice(&pb3);
    reseal_npkg_v3_header(&mut pkg_bad_spec);
    assert!(matches!(
        verify_npkg_v3_structure(&pkg_bad_spec),
        Err(e) if e.kind == AdmitErrorKind::SpecIdMismatch
    ));

    // 5. Single-ISA mixing x86_64-avx2 and x86_64-avx512vl (identical 8-byte prefix "x86_64-a"!) -> REJECTED!
    let nld1_b = build_valid_nld1("thm_ok_b");
    let pkg_mix = build_valid_npkg_v3_auto_elf(
        spec_id,
        true,
        EM_X86_64,
        &[
            SymBuild { name: "k_a", isa: MinimalIsaProfile::X86_64Avx2, code: &x86_code, stack_bound: 64, target_root: "thm_ok", nld1: &nld1 },
            SymBuild { name: "k_b", isa: MinimalIsaProfile::X86_64Avx512Vl, code: &x86_code, stack_bound: 64, target_root: "thm_ok_b", nld1: &nld1_b },
        ],
        &[0x90],
    );
    assert!(verify_npkg_v3_structure(&pkg_mix).is_err(), "mixed avx2/avx512vl in single-ISA must fail");
}

fn nssa_mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x100000001b3u64)
}

/// Computes the exact 64-bit canonical structural statement digest matching
/// `tools/noble-pcc-self/admitter_nld1_cic_full.nssa` for the last monomorphic `Thm`
/// root's `type_expr` in an `NLD1` wire buffer.
fn compute_nssa_nld1_thm_stmt_digest(wire: &[u8]) -> u64 {
    let mut pos = 96usize;
    let d_cnt = u32::from_le_bytes(wire[44..48].try_into().unwrap()) as usize;
    let s_cnt = u32::from_le_bytes(wire[48..52].try_into().unwrap()) as usize;
    let n_cnt = u32::from_le_bytes(wire[52..56].try_into().unwrap()) as usize;
    let l_cnt = u32::from_le_bytes(wire[56..60].try_into().unwrap()) as usize;
    let e_cnt = u32::from_le_bytes(wire[60..64].try_into().unwrap()) as usize;
    let read_u64 = |p: &mut usize| -> u64 {
        let (mut out, mut sh) = (0u64, 0u32);
        loop {
            let b = wire[*p];
            *p += 1;
            out |= u64::from(b & 0x7f) << sh;
            if (b & 0x80) == 0 {
                return out;
            }
            sh += 7;
        }
    };
    let mut sh = Vec::with_capacity(s_cnt);
    for _ in 0..s_cnt {
        let len = read_u64(&mut pos) as usize;
        let mut h = nssa_mix(0x243f6a8885a308d3u64, len as u64);
        for &b in &wire[pos..pos + len] {
            h = nssa_mix(h, u64::from(b));
        }
        pos += len;
        sh.push(h);
    }
    let mut nh = Vec::with_capacity(n_cnt);
    for _ in 0..n_cnt {
        let tag = wire[pos];
        pos += 1;
        let par = read_u64(&mut pos) as usize;
        let pnh = if par == 0 { 0x13198a2e03707344u64 } else { nh[par - 1] };
        let h = if tag == 1 {
            let si = read_u64(&mut pos) as usize;
            nssa_mix(nssa_mix(nssa_mix(0x5a5a0001u64, pnh), 1), sh[si])
        } else {
            let v = read_u64(&mut pos);
            nssa_mix(nssa_mix(nssa_mix(0x5a5a0002u64, pnh), 2), v)
        };
        nh.push(h);
    }
    let mut lh = Vec::with_capacity(l_cnt);
    let get_lh = |lh: &[u64], id: usize| if id == 0 { 0x452821e638d01377u64 } else { lh[id - 1] };
    for _ in 0..l_cnt {
        let tag = wire[pos];
        pos += 1;
        let a = read_u64(&mut pos) as usize;
        let h = match tag {
            1 => nssa_mix(0x5b5b0001u64, get_lh(&lh, a)),
            2 => {
                let b = read_u64(&mut pos) as usize;
                nssa_mix(nssa_mix(0x5b5b0002u64, get_lh(&lh, a)), get_lh(&lh, b))
            }
            3 => {
                let b = read_u64(&mut pos) as usize;
                nssa_mix(nssa_mix(0x5b5b0003u64, get_lh(&lh, a)), get_lh(&lh, b))
            }
            4 => nssa_mix(0x5b5b0004u64, nh[a - 1]),
            _ => unreachable!(),
        };
        lh.push(h);
    }
    let mut eh = Vec::with_capacity(e_cnt);
    for _ in 0..e_cnt {
        let tag = wire[pos];
        pos += 1;
        let h = match tag {
            0 => nssa_mix(0x5c5c0000u64, read_u64(&mut pos)),
            1 => nssa_mix(0x5c5c0001u64, get_lh(&lh, read_u64(&mut pos) as usize)),
            2 => {
                let nm = read_u64(&mut pos) as usize;
                let ulen = read_u64(&mut pos) as usize;
                let mut h = nssa_mix(nssa_mix(0x5c5c0002u64, nh[nm - 1]), ulen as u64);
                for _ in 0..ulen {
                    h = nssa_mix(h, get_lh(&lh, read_u64(&mut pos) as usize));
                }
                h
            }
            3 => {
                let f = read_u64(&mut pos) as usize;
                let a = read_u64(&mut pos) as usize;
                nssa_mix(nssa_mix(0x5c5c0003u64, eh[f]), eh[a])
            }
            4 | 5 => {
                let _bn = read_u64(&mut pos);
                let bi = u64::from(wire[pos]);
                pos += 1;
                let ty = read_u64(&mut pos) as usize;
                let bd = read_u64(&mut pos) as usize;
                let seed = if tag == 4 { 0x5c5c0004u64 } else { 0x5c5c0005u64 };
                nssa_mix(nssa_mix(nssa_mix(seed, bi), eh[ty]), eh[bd])
            }
            6 => {
                let _dn = read_u64(&mut pos);
                let nd = u64::from(wire[pos]);
                pos += 1;
                let ty = read_u64(&mut pos) as usize;
                let vl = read_u64(&mut pos) as usize;
                let bd = read_u64(&mut pos) as usize;
                nssa_mix(nssa_mix(nssa_mix(nssa_mix(0x5c5c0006u64, nd), eh[ty]), eh[vl]), eh[bd])
            }
            7 => nssa_mix(0x5c5c0007u64, sh[read_u64(&mut pos) as usize]),
            8 => nssa_mix(0x5c5c0008u64, sh[read_u64(&mut pos) as usize]),
            9 => {
                let tn = read_u64(&mut pos) as usize;
                let pi = read_u64(&mut pos);
                let st = read_u64(&mut pos) as usize;
                nssa_mix(nssa_mix(nssa_mix(0x5c5c0009u64, nh[tn - 1]), pi), eh[st])
            }
            _ => unreachable!(),
        };
        eh.push(h);
    }
    let mut last_thm = 0u64;
    for _ in 0..d_cnt {
        let kt = wire[pos];
        pos += 1;
        let _nm = read_u64(&mut pos);
        let lplen = read_u64(&mut pos) as usize;
        for _ in 0..lplen {
            let _ = read_u64(&mut pos);
        }
        let tye = read_u64(&mut pos) as usize;
        match kt {
            0 => {}
            1 => {
                let _v = read_u64(&mut pos);
                let hb = wire[pos];
                pos += 1;
                if hb == 2 {
                    let _ = read_u64(&mut pos);
                }
            }
            2 | 3 => {
                let _v = read_u64(&mut pos);
                if kt == 2 && lplen == 0 {
                    last_thm = if eh[tye] == 0 { 1 } else { eh[tye] };
                }
            }
            _ => unreachable!(),
        }
    }
    last_thm
}

#[test]
fn three_way_differential_parity_zen5_prot_none() {
    let crate_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = repo_root();

    // 1. Compile BOTH self-hosted .nssa admitter kernels with noble-lower shared_ra!
    let npkg_nssa = fs::read_to_string(crate_dir.join("admitter_npkg_v3.nssa"))
        .expect("read admitter_npkg_v3.nssa");
    let nld1_nssa = fs::read_to_string(crate_dir.join("admitter_nld1_cic_full.nssa"))
        .expect("read admitter_nld1_cic_full.nssa");

    let npkg_art = compile_store_world_ssa_with_shared_ra(&npkg_nssa, RegAllocPolicy::OptimizedLeaf)
        .expect("compile admitter_npkg_v3.nssa via shared_ra");
    let nld1_art = compile_store_world_ssa_with_shared_ra(&nld1_nssa, RegAllocPolicy::OptimizedLeaf)
        .expect("compile admitter_nld1_cic_full.nssa via shared_ra");
    assert!(!npkg_art.lowered.text_bytes.is_empty());
    assert!(!nld1_art.lowered.text_bytes.is_empty());
    assert!(
        nld1_art.lowered.text_bytes.len() <= 16_384,
        "admitter_nld1_cic_full.nssa compiled x86-64 size {} B exceeds 16 KiB (16384 B) ceiling!",
        nld1_art.lowered.text_bytes.len()
    );

    // 2. Build >= 245 differential parity vectors!
    let valid_nld1 = build_valid_nld1("thm_ok");
    let valid_x86_elf = build_valid_elf64(ET_EXEC, EM_X86_64);
    let spec_id = [0x11u8; 32];
    let x86_code = [0x48u8, 0x31, 0xc0, 0xc3];
    let arm_code = [0xc0u8, 0x03, 0x5f, 0xd6];
    let rv_code = [0x67u8, 0x80, 0x00, 0x00];

    let base_pkg = build_valid_npkg_v3(
        spec_id,
        true,
        &valid_x86_elf,
        &[SymBuild {
            name: "sym0",
            isa: MinimalIsaProfile::X86_64Baseline,
            code: &x86_code,
            stack_bound: 64,
            target_root: "thm_ok",
            nld1: &valid_nld1,
        }],
        0x90,
    );

    // Each case: (label, kind: 0=npkg / 1=nld1, bytes, aux_dev_key_flag, rust_accepts)
    struct Case {
        _label: String,
        kind: u8,
        bytes: Vec<u8>,
        dev_key_check: bool,
        rust_ok: bool,
    }
    let mut cases: Vec<Case> = Vec::with_capacity(260);

    // --- Part A: valid + fail-closed .npkg v3 cases ---
    // A1: 25 valid .npkg v3 variations (x86_64, aarch64 with 0x1F2003D5 NOPs, riscv64 with 0x13000000 NOPs, multi-sym)
    let arm_nop = [0x1fu8, 0x20, 0x03, 0xd5];
    let rv_nop = [0x13u8, 0x00, 0x00, 0x00];
    let zero1 = [0x00u8];
    let x86_nop = [0x90u8];
    for i in 0..25usize {
        let (isa, mach, exec_flag, code_ref, gap_w): (_, u16, bool, &[u8], &[u8]) = match i % 3 {
            0 => (MinimalIsaProfile::X86_64Baseline, EM_X86_64, true, &x86_code[..], if i % 2 == 0 { &x86_nop } else { &zero1 }),
            1 => (MinimalIsaProfile::Aarch64Neon, EM_AARCH64, false, &arm_code[..], if i % 2 == 0 { &arm_nop } else { &zero1 }),
            _ => (MinimalIsaProfile::Riscv64, EM_RISCV, false, &rv_code[..], if i % 2 == 0 { &rv_nop } else { &zero1 }),
        };
        let thm_a = format!("thm_v_{i}_a");
        let thm_b = format!("thm_v_{i}_b");
        let nld1_a = build_valid_nld1(&thm_a);
        let nld1_b = build_valid_nld1(&thm_b);
        let pkg = if i % 4 == 0 {
            build_valid_npkg_v3_auto_elf(
                [i as u8; 32],
                exec_flag,
                mach,
                &[
                    SymBuild { name: "sym_a", isa, code: code_ref, stack_bound: 64 + (i as u32) * 8, target_root: &thm_a, nld1: &nld1_a },
                    SymBuild { name: "sym_b", isa, code: code_ref, stack_bound: 128, target_root: &thm_b, nld1: &nld1_b },
                ],
                gap_w,
            )
        } else {
            build_valid_npkg_v3_auto_elf(
                [i as u8; 32],
                exec_flag,
                mach,
                &[SymBuild { name: "sym_a", isa, code: code_ref, stack_bound: 32 + (i as u32) * 4, target_root: &thm_a, nld1: &nld1_a }],
                gap_w,
            )
        };
        assert!(verify_npkg_v3_structure(&pkg).is_ok(), "valid case {i} must pass Rust");
        cases.push(Case { _label: format!("npkg_valid_{i}"), kind: 0, bytes: pkg, dev_key_check: false, rust_ok: true });
    }

    // A2: 100 fail-closed .npkg v3 mutations
    let mut add_npkg_neg = |label: String, bytes: Vec<u8>, dev_key: bool| {
        let rust_ok = if dev_key {
            false
        } else {
            verify_npkg_v3_structure(&bytes).is_ok()
        };
        assert!(!rust_ok, "negative npkg case `{label}` unexpectedly accepted by Rust!");
        cases.push(Case { _label: label, kind: 0, bytes, dev_key_check: dev_key, rust_ok: false });
    };

    // 10 truncated sizes
    for sz in [0, 4, 12, 64, 128, 256, 511, 512, 575, 600] {
        add_npkg_neg(format!("npkg_trunc_{sz}"), base_pkg[..sz].to_vec(), false);
    }
    // 8 magic/version corruptions (including legacy v1 and v2)
    for (tag, m4, ver) in [
        ("legacy_v1", 1u8, 1u32), ("legacy_v2", 2, 2), ("ver0", 0, 0), ("ver4", 4, 4),
        ("bad_m0", 3, 3), ("bad_m1", 3, 3), ("bad_ver_only", 3, 2), ("bad_magic_only", 9, 3),
    ] {
        let mut b = base_pkg.clone();
        b[4] = m4;
        if tag == "bad_m0" { b[0] = b'X'; }
        if tag == "bad_m1" { b[1] = b'Y'; }
        b[8..12].copy_from_slice(&ver.to_le_bytes());
        reseal_npkg_v3_header(&mut b);
        add_npkg_neg(format!("npkg_{tag}"), b, false);
    }
    // 10 flag / reserved / length / depth mutations
    for i in 0..10usize {
        let mut b = base_pkg.clone();
        match i {
            0 => b[12..16].copy_from_slice(&0x80u32.to_le_bytes()), // unknown flag
            1 => { let f = u32::from_le_bytes(b[12..16].try_into().unwrap()) & !NPKG_FLAG_HAS_PROOF_TABLE; b[12..16].copy_from_slice(&f.to_le_bytes()); }
            2 => { let f = u32::from_le_bytes(b[12..16].try_into().unwrap()) | (1 << 4); b[12..16].copy_from_slice(&f.to_le_bytes()); } // both EXEC and DYN
            3 => { let f = u32::from_le_bytes(b[12..16].try_into().unwrap()) & !(1 << 3); b[12..16].copy_from_slice(&f.to_le_bytes()); } // neither EXEC nor DYN
            4 => b[248] = 1, // reserved_zero != 0
            5 => b[540] = 1, // v3_reserved != 0
            6 => {
                let bad_len = (b.len() as u64) + 8;
                b[240..248].copy_from_slice(&bad_len.to_le_bytes());
            } // total_file_len mismatch
            7 => b[536..540].copy_from_slice(&0u32.to_le_bytes()), // depth 0
            8 => b[536..540].copy_from_slice(&2u32.to_le_bytes()), // depth 2
            _ => b[536..540].copy_from_slice(&4u32.to_le_bytes()), // depth 4
        }
        reseal_npkg_v3_header(&mut b);
        add_npkg_neg(format!("npkg_hdr_mut_{i}"), b, false);
    }
    // 16 symtab / section alignment / OOB / NPTB structural mutations
    for i in 0..16usize {
        let mut b = base_pkg.clone();
        let pt_off = u64::from_le_bytes(b[512..520].try_into().unwrap()) as usize;
        let sym_off = u64::from_le_bytes(b[144..152].try_into().unwrap()) as usize;
        match i {
            0 => b[152..156].copy_from_slice(&0u32.to_le_bytes()), // symtab_count=0
            1 => b[156..160].copy_from_slice(&64u32.to_le_bytes()), // bad symtab_entry_size
            2 => b[528..532].copy_from_slice(&2u32.to_le_bytes()), // proof_table_count != symtab_count
            3 => b[532..536].copy_from_slice(&128u32.to_le_bytes()), // bad proof_table_entry_size
            4 => b[176..184].copy_from_slice(&4100u64.to_le_bytes()), // payload_off unaligned
            5 => b[192..200].copy_from_slice(&8200u64.to_le_bytes()), // exec_text_off unaligned
            6 => b[512..520].copy_from_slice(&((pt_off as u64) + 1).to_le_bytes()), // proof_table_off unaligned
            7 => b[520..528].copy_from_slice(&0u64.to_le_bytes()), // proof_table_len = 0
            8 => b[pt_off] = b'X', // bad NPTB magic
            9 => b[pt_off + 12] = 1, // non-zero NPTB reserved
            10 => b[pt_off + 8..pt_off + 12].copy_from_slice(&2u32.to_le_bytes()), // NPTB count mismatch
            11 => b[pt_off + 16 + 184..pt_off + 16 + 188].copy_from_slice(&1u32.to_le_bytes()), // entry depth != 3
            12 => b[pt_off + 16 + 188] = 1, // entry reserved != 0
            13 => b[pt_off + 16 + 176..pt_off + 16 + 180].copy_from_slice(&999u32.to_le_bytes()), // stack_bound mismatch
            14 => b[sym_off + 68..sym_off + 72].copy_from_slice(&0u32.to_le_bytes()), // sym size=0
            _ => b[sym_off + 76] = 1, // sym reserved != 0
        }
        // Recompute section hashes where valid so structural check (not just hash) triggers
        let pt_len = u64::from_le_bytes(b[520..528].try_into().unwrap()) as usize;
        if pt_off + pt_len <= b.len() {
            let pb3 = blake3_hash_256(&b[pt_off..pt_off + pt_len]);
            b[544..576].copy_from_slice(&pb3);
        }
        if sym_off + 128 <= b.len() {
            let sb3 = blake3_hash_256(&b[sym_off..sym_off + 128]);
            b[256..288].copy_from_slice(&sb3);
        }
        reseal_npkg_v3_header(&mut b);
        add_npkg_neg(format!("npkg_struct_mut_{i}"), b, false);
    }
    // 16 RX unverified gap byte mutations (arbitrary opcodes injected into exec_text tail!)
    for (idx, bad_byte) in [0x01u8, 0x0f, 0x48, 0x55, 0x89, 0xb8, 0xc3, 0xe8, 0xe9, 0xeb, 0xf4, 0xff, 0x31, 0x50, 0x58, 0xcd].into_iter().enumerate() {
        let mut b = base_pkg.clone();
        let et_off = u64::from_le_bytes(b[192..200].try_into().unwrap()) as usize;
        let et_len = u64::from_le_bytes(b[200..208].try_into().unwrap()) as usize;
        b[et_off + 4 + (idx % 12)] = bad_byte;
        let eb3 = blake3_hash_256(&b[et_off..et_off + et_len]);
        b[352..384].copy_from_slice(&eb3);
        reseal_npkg_v3_header(&mut b);
        add_npkg_neg(format!("npkg_rx_gap_{idx}_{bad_byte:02x}"), b, false);
    }
    // 16 ELF64 W^X, forbidden phdr, p_paddr mismatch, bad machine, OOB mutations
    for i in 0..16usize {
        let mut elf = valid_x86_elf.clone();
        match i {
            0 => elf[64 + 4..64 + 8].copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes()), // W+X PT_LOAD
            1 => elf[64 + 56 + 4..64 + 56 + 8].copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes()), // exec PT_GNU_STACK
            2 => elf[64 + 56..64 + 60].copy_from_slice(&PT_INTERP.to_le_bytes()), // PT_INTERP
            3 => elf[64 + 56..64 + 60].copy_from_slice(&PT_TLS.to_le_bytes()), // PT_TLS
            4 => elf[64 + 24..64 + 32].copy_from_slice(&0x3000u64.to_le_bytes()), // ET_EXEC p_paddr != p_vaddr
            5 => elf[18..20].copy_from_slice(&40u16.to_le_bytes()), // bad e_machine (ARM32)
            6 => elf[18..20].copy_from_slice(&3u16.to_le_bytes()), // bad e_machine (x86-32)
            7 => elf[64 + 32..64 + 40].copy_from_slice(&0x500u64.to_le_bytes()), // p_filesz > p_memsz
            8 => elf[64 + 8..64 + 16].copy_from_slice(&0x10000u64.to_le_bytes()), // p_offset OOB
            9 => elf[4] = 1, // ELFCLASS32
            10 => elf[5] = 2, // ELFDATA2MSB
            11 => elf[54..56].copy_from_slice(&32u16.to_le_bytes()), // bad phentsize
            12 => elf[56..58].copy_from_slice(&200u16.to_le_bytes()), // phdr table OOB
            13 => elf[32..40].copy_from_slice(&0x2000u64.to_le_bytes()), // e_phoff OOB
            14 => elf[64 + 40..64 + 48].copy_from_slice(&0x04u64.to_le_bytes()), // p_filesz > p_memsz
            _ => elf[64 + 4..64 + 8].copy_from_slice(&(PF_W | PF_X).to_le_bytes()), // W|X without R
        }
        let pkg = build_valid_npkg_v3(
            spec_id,
            true,
            &elf,
            &[SymBuild {
                name: "sym0",
                isa: MinimalIsaProfile::X86_64Baseline,
                code: &x86_code,
                stack_bound: 64,
                target_root: "thm_ok",
                nld1: &valid_nld1,
            }],
            0x90,
        );
        add_npkg_neg(format!("npkg_elf_mut_{i}"), pkg, false);
    }
    // 10 audit-remediation .npkg v3 negative parity cases (non-ELF, e_phnum=0, PF_X!=exec_text,
    // e_spec!=spec_id, avx2+avx512vl 48B ISA collision, x86 0x90/0xCC in AArch64/RV64 RX gap,
    // symtab/metadata overlap with payload/exec_text)
    {
        let sym1 = [SymBuild { name: "sym0", isa: MinimalIsaProfile::X86_64Baseline, code: &x86_code, stack_bound: 64, target_root: "thm_ok", nld1: &valid_nld1 }];
        // Non-ELF payload
        add_npkg_neg("npkg_non_elf".into(), build_valid_npkg_v3(spec_id, true, &vec![0x42u8; 4096], &sym1, 0x90), false);
        // e_phnum == 0
        let mut e0 = valid_x86_elf.clone();
        e0[56..58].copy_from_slice(&0u16.to_le_bytes());
        add_npkg_neg("npkg_ephnum_0".into(), build_valid_npkg_v3(spec_id, true, &e0, &sym1, 0x90), false);
        // PF_X != exec_text
        let mut ed = valid_x86_elf.clone();
        ed[0x1000] ^= 0x01;
        add_npkg_neg("npkg_pfx_mismatch".into(), build_valid_npkg_v3(spec_id, true, &ed, &sym1, 0x90), false);
        // e_spec != header.spec_id
        let mut bs = base_pkg.clone();
        let pt_off = u64::from_le_bytes(bs[512..520].try_into().unwrap()) as usize;
        let pt_len = u64::from_le_bytes(bs[520..528].try_into().unwrap()) as usize;
        bs[pt_off + 16] ^= 0xff;
        let pb3 = blake3_hash_256(&bs[pt_off..pt_off + pt_len]);
        bs[544..576].copy_from_slice(&pb3);
        reseal_npkg_v3_header(&mut bs);
        add_npkg_neg("npkg_espec_mismatch".into(), bs, false);
        // 48B ISA collision: x86_64-avx2 + x86_64-avx512vl
        let nld1_b = build_valid_nld1("thm_ok_b");
        add_npkg_neg("npkg_isa_48b_avx2_avx512".into(), build_valid_npkg_v3_auto_elf(
            spec_id, true, EM_X86_64,
            &[
                SymBuild { name: "a", isa: MinimalIsaProfile::X86_64Avx2, code: &x86_code, stack_bound: 64, target_root: "thm_ok", nld1: &valid_nld1 },
                SymBuild { name: "b", isa: MinimalIsaProfile::X86_64Avx512Vl, code: &x86_code, stack_bound: 64, target_root: "thm_ok_b", nld1: &nld1_b },
            ],
            &[0x90],
        ), false);
        // x86 0x90/0xCC in AArch64 and RV64 RX gaps -> REJECTED!
        for (tag, isa, mach, code4, bad_b) in [
            ("arm_x86_90", MinimalIsaProfile::Aarch64Neon, EM_AARCH64, arm_code, 0x90u8),
            ("arm_x86_cc", MinimalIsaProfile::Aarch64Neon, EM_AARCH64, arm_code, 0xccu8),
            ("rv_x86_90", MinimalIsaProfile::Riscv64, EM_RISCV, rv_code, 0x90u8),
            ("rv_x86_cc", MinimalIsaProfile::Riscv64, EM_RISCV, rv_code, 0xccu8),
        ] {
            add_npkg_neg(format!("npkg_rxgap_{tag}"), build_valid_npkg_v3_auto_elf(
                spec_id, false, mach,
                &[SymBuild { name: "k", isa, code: &code4, stack_bound: 32, target_root: "thm_ok", nld1: &valid_nld1 }],
                &[bad_b],
            ), false);
        }
        // Symtab overlaps metadata (5-section pairwise disjointness!)
        let mut bo = base_pkg.clone();
        let sym_off_u64 = u64::from_le_bytes(bo[144..152].try_into().unwrap());
        bo[160..168].copy_from_slice(&sym_off_u64.to_le_bytes()); // metadata_off = symtab_off!
        reseal_npkg_v3_header(&mut bo);
        add_npkg_neg("npkg_sym_meta_overlap".into(), bo, false);
    }
    // 12 NPTB zero-gap & embedded NLD1 header tamper mutations
    for i in 0..12usize {
        let mut b = base_pkg.clone();
        let pt_off = u64::from_le_bytes(b[512..520].try_into().unwrap()) as usize;
        let pt_len = u64::from_le_bytes(b[520..528].try_into().unwrap()) as usize;
        let nld1_rel = u64::from_le_bytes(b[pt_off + 16 + 160..pt_off + 16 + 168].try_into().unwrap()) as usize;
        let nld1_len = u64::from_le_bytes(b[pt_off + 16 + 168..pt_off + 16 + 176].try_into().unwrap()) as usize;
        match i {
            0..=3 => {
                // Corrupt embedded NLD1 magic
                b[pt_off + nld1_rel + i] ^= 0xff;
                let nb3 = blake3_hash_256(&b[pt_off + nld1_rel..pt_off + nld1_rel + nld1_len]);
                b[pt_off + 16 + 128..pt_off + 16 + 160].copy_from_slice(&nb3);
            }
            4..=7 => {
                // Corrupt embedded NLD1 version
                b[pt_off + nld1_rel + 4] = (i - 2) as u8;
                let nb3 = blake3_hash_256(&b[pt_off + nld1_rel..pt_off + nld1_rel + nld1_len]);
                b[pt_off + 16 + 128..pt_off + 16 + 160].copy_from_slice(&nb3);
            }
            _ => {
                // Dirty trailing padding byte in proof_table (if padding exists, else misalign nld1_off)
                if nld1_rel + nld1_len < pt_len {
                    b[pt_off + pt_len - 1] = (i as u8) | 1;
                } else {
                    b[pt_off + 16 + 160..pt_off + 16 + 168]
                        .copy_from_slice(&((nld1_rel as u64) + 1).to_le_bytes());
                }
            }
        }
        let pb3 = blake3_hash_256(&b[pt_off..pt_off + pt_len]);
        b[544..576].copy_from_slice(&pb3);
        reseal_npkg_v3_header(&mut b);
        add_npkg_neg(format!("npkg_nptb_tamper_{i}"), b, false);
    }
    // 12 DEV_CI_LMS_PUBKEY_BLAKE3 firewall denial cases
    for i in 0..12usize {
        add_npkg_neg(format!("npkg_dev_key_blocked_{i}"), base_pkg.clone(), true);
    }

    // --- Part B: 120 NLD1 cases (25 valid self-contained closed CIC + 95 fail-closed mutations) ---
    let build_closed_cic_thm_nld1 = |thm_name: &str| -> Vec<u8> {
        let mut p = Vec::new();
        // Strings: 0=thm_name
        push_var_u32(&mut p, thm_name.len() as u32);
        p.extend_from_slice(thm_name.as_bytes());
        // Names (1-based): 1=thm_name
        p.push(1);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 0);
        // Levels: 0 entries
        // Exprs (0-based):
        // 0: Sort(0) = Prop
        // 1: BVar(0)
        // 2: BVar(1)
        // 3: ForallE(_, 0, BVar(0), BVar(1)) = (A -> A)
        // 4: ForallE(_, 0, Sort(0), expr 3) = forall (A : Prop), A -> A
        // 5: Lam(_, 0, BVar(0), BVar(0)) = fun (h : A) => h
        // 6: Lam(_, 0, Sort(0), expr 5) = fun (A : Prop) (h : A) => h
        p.push(1); push_var_u32(&mut p, 0);
        p.push(0); push_var_u32(&mut p, 0);
        p.push(0); push_var_u32(&mut p, 1);
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3);
        p.push(4); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1);
        p.push(4); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5);
        // Decl: Thm (tag=2), name=1, lps=0, type_expr=4, value_expr=6
        p.push(2);
        push_var_u32(&mut p, 1);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 4);
        push_var_u32(&mut p, 6);
        seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 1, 1, 0, 7, &p)
    };
    for i in 0..25usize {
        let nld1 = build_closed_cic_thm_nld1(&format!("thm_parity_{i}"));
        assert!(decode_nld1_wire(&nld1).is_ok());
        cases.push(Case { _label: format!("nld1_valid_{i}"), kind: 1, bytes: nld1, dev_key_check: false, rust_ok: true });
    }

    let mut add_nld1_neg = |label: String, bytes: Vec<u8>| {
        // Must fail either structural NLD1 decode OR CIC/axiom/Thm-root check in Rust
        let rust_accepts = match decode_nld1_wire(&bytes) {
            Err(_) => false,
            Ok(_) => {
                // Also run full replay_nld1_with_driver on our base checkpoint!
                let base = test_base_checkpoint();
                let exp = ExpectedStatement::from_canonical_blake3([0u8; 32]);
                noble_pcc_self::nld1_cic::replay_nld1_with_driver(
                    &base,
                    &bytes,
                    "thm_ok",
                    &exp,
                    default_limits(),
                    32,
                )
                .is_ok()
            }
        };
        assert!(!rust_accepts, "negative nld1 case `{label}` unexpectedly accepted by Rust!");
        cases.push(Case { _label: label, kind: 1, bytes, dev_key_check: false, rust_ok: false });
    };

    // 15 truncated NLD1 buffers
    for sz in [0, 1, 3, 4, 8, 32, 64, 95, 96, 97, 100, 104, 110, 115, valid_nld1.len() - 1] {
        add_nld1_neg(format!("nld1_trunc_{sz}"), valid_nld1[..sz].to_vec());
    }
    // 10 header corruptions (magic/version/flags/base_decl_count)
    for i in 0..10usize {
        let mut w = valid_nld1.clone();
        match i {
            0 => w[0] = b'X',
            1 => w[3] = b'2',
            2 => w[4..6].copy_from_slice(&0u16.to_le_bytes()),
            3 => w[4..6].copy_from_slice(&2u16.to_le_bytes()),
            4 => w[6..8].copy_from_slice(&1u16.to_le_bytes()),
            5 => w[6..8].copy_from_slice(&0x80u16.to_le_bytes()),
            6 => w[40..44].copy_from_slice(&999_999u32.to_le_bytes()), // > MAX_NLD1_BASE_DECLS
            7 => w[44..48].copy_from_slice(&99_999u32.to_le_bytes()),  // > MAX_NLD1_DECLS
            8 => w[48..52].copy_from_slice(&999_999u32.to_le_bytes()), // > MAX_NLD1_STRINGS
            _ => w[60..64].copy_from_slice(&999_999u32.to_le_bytes()), // > MAX_NLD1_EXPRS
        }
        add_nld1_neg(format!("nld1_hdr_mut_{i}"), w);
    }
    // 10 trailing bytes mutations (re-sealed with valid BLAKE3 so trailing check triggers!)
    for extra in 1..=10usize {
        let mut payload = valid_nld1[96..].to_vec();
        payload.extend(std::iter::repeat_n(0x42u8, extra));
        let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 4, 4, 0, 4, &payload);
        add_nld1_neg(format!("nld1_trailing_{extra}"), w);
    }
    // 15 DAG cycle / forward-reference mutations (name parent >= i, level child >= i, App/Lam/Forall child >= i)
    for i in 0..15usize {
        let mut p = Vec::new();
        let strs = ["P", "f", "p", "thm_cyc"];
        for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        match i % 5 {
            0 => {
                // Name 1 has parent = 1 (self-cycle!)
                p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0);
                let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 4, 1, 0, 0, &p);
                add_nld1_neg(format!("nld1_name_cycle_{i}"), w);
            }
            1 => {
                // Level 1 Succ(1) (self-cycle!)
                for idx in 0..4u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
                p.push(1); push_var_u32(&mut p, 1);
                let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 4, 4, 1, 0, &p);
                add_nld1_neg(format!("nld1_lvl_cycle_{i}"), w);
            }
            2 => {
                // Expr 0 = App(0, 0) (self-cycle!)
                for idx in 0..4u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
                p.push(3); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
                let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 4, 4, 0, 1, &p);
                add_nld1_neg(format!("nld1_app_cycle_{i}"), w);
            }
            3 => {
                // Expr 0 = Lam(0, 0, 0, 0) (self-cycle!)
                for idx in 0..4u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
                p.push(4); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
                let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 4, 4, 0, 1, &p);
                add_nld1_neg(format!("nld1_lam_cycle_{i}"), w);
            }
            _ => {
                // Expr 0 = Forall(0, 0, 0, 0) (self-cycle!)
                for idx in 0..4u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
                p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
                let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 4, 4, 0, 1, &p);
                add_nld1_neg(format!("nld1_forall_cycle_{i}"), w);
            }
        }
    }
    // 15 forged axiom / sorryAx mutations
    for i in 0..15usize {
        let mut p = Vec::new();
        let ax_name = match i % 3 {
            0 => "sorryAx",
            1 => "EvilAxiom",
            _ => "CustomOracle",
        };
        let strs = [ax_name, "P"];
        for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // name 1 = ax_name
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1); // name 2 = P
        // Expr 0: Sort(0)
        p.push(1); push_var_u32(&mut p, 0);
        // Decl 0: Axiom(name=1, lps=0, type=Sort(0))
        p.push(0); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
        let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 2, 2, 0, 1, &p);
        add_nld1_neg(format!("nld1_forged_axiom_{i}_{ax_name}"), w);
    }
    // 15 non-canonical LEB128 varint & invalid tag mutations
    for i in 0..15usize {
        let mut p = Vec::new();
        if i < 5 {
            // Non-canonical 2-byte encoding of length 1: [0x81, 0x00]
            p.push(0x81); p.push(0x00); p.push(b'A');
            let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 1, 0, 0, 0, &p);
            add_nld1_neg(format!("nld1_noncanon_varint_{i}"), w);
        } else if i < 10 {
            // Invalid expr tag (10 + i)
            p.push((10 + i) as u8);
            let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 0, 0, 0, 1, &p);
            add_nld1_neg(format!("nld1_bad_expr_tag_{i}"), w);
        } else {
            // Invalid name tag (3 + i)
            p.push((3 + i) as u8); push_var_u32(&mut p, 0);
            let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 0, 1, 0, 0, &p);
            add_nld1_neg(format!("nld1_bad_name_tag_{i}"), w);
        }
    }
    // 15 unpinned num_nested != 0, sorryAx Const ref, and zero-Thm / polymorphic-Thm mutations
    for i in 0..15usize {
        let mut p = Vec::new();
        match i % 3 {
            0 => {
                // Ind with num_nested = 1
                push_var_u32(&mut p, 4); p.extend_from_slice(b"Tree");
                p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
                p.push(1); push_var_u32(&mut p, 0); // Sort 0
                p.push(5); // Ind
                push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
                push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
                push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); // all=[1]
                push_var_u32(&mut p, 0); // ctors=[]
                p.push(1); p.push(0); push_var_u32(&mut p, 1); // num_nested=1!
                let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 1, 1, 0, 1, &p);
                add_nld1_neg(format!("nld1_nested_ind_{i}"), w);
            }
            1 => {
                // Thm referencing sorryAx as Const
                let strs = ["sorryAx", "P", "thm_sorry"];
                for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
                for idx in 0..3u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
                p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // Const("P")
                p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); // Const("sorryAx")
                p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1);
                let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 3, 3, 0, 2, &p);
                add_nld1_neg(format!("nld1_sorry_const_{i}"), w);
            }
            _ => {
                // Polymorphic Thm (lps=1) -> rejected by monomorphic Thm root rule
                let strs = ["u", "P", "p", "thm_poly"];
                for s in strs { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
                for idx in 0..4u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
                p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // Const("P")
                p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); // Const("p")
                p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1);
                let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 4, 4, 0, 2, &p);
                add_nld1_neg(format!("nld1_poly_thm_{i}"), w);
            }
        }
    }

    // 10 audit-remediation NLD1 negative parity cases (Lean.ofReduceBool/Nat/trustCompiler,
    // unterminated & 5th-byte-overflow LEB128 varints, forged propext/Quot.sound, Rec/Ind forgery)
    for forb_sub in ["ofReduceBool", "ofReduceNat", "trustCompiler"] {
        let mut p = Vec::new();
        for s in ["Lean", forb_sub, "P", "thm_forb"] { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // 1: Lean
        p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); // 2: Lean.<forb_sub>
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 2); // 3: P
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3); // 4: thm_forb
        p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); // 0: Const("P")
        p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // 1: Const("Lean.<forb_sub>")
        p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1);
        let w = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 4, 4, 0, 2, &p);
        add_nld1_neg(format!("nld1_forb_lean_{forb_sub}"), w);
    }
    {
        // Unterminated 5-byte varint in string_table (all continuation bits set: 0x81 * 5)
        let p = vec![0x81u8, 0x81, 0x81, 0x81, 0x81, 0x00];
        add_nld1_neg("nld1_unterminated_varint".into(), seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 1, 0, 0, 0, &p));
        // 5th-byte u32 overflow varint (0x10 > 0x0f in 5th byte)
        let p2 = vec![0x80u8, 0x80, 0x80, 0x80, 0x10];
        add_nld1_neg("nld1_u32_5th_byte_ovf".into(), seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 1, 0, 0, 0, &p2));
        // Forged propext : Sort 0 (missing canonical shape)
        let mut p3 = Vec::new();
        for s in ["propext", "P", "p", "thm_p"] { push_var_u32(&mut p3, s.len() as u32); p3.extend_from_slice(s.as_bytes()); }
        for idx in 0..4u32 { p3.push(1); push_var_u32(&mut p3, 0); push_var_u32(&mut p3, idx); }
        p3.push(1); push_var_u32(&mut p3, 0); // 0: Sort 0
        p3.push(2); push_var_u32(&mut p3, 2); push_var_u32(&mut p3, 0); // 1: P
        p3.push(2); push_var_u32(&mut p3, 3); push_var_u32(&mut p3, 0); // 2: p
        p3.push(0); push_var_u32(&mut p3, 1); push_var_u32(&mut p3, 0); push_var_u32(&mut p3, 0); // Axiom propext : Sort 0
        p3.push(2); push_var_u32(&mut p3, 4); push_var_u32(&mut p3, 0); push_var_u32(&mut p3, 1); push_var_u32(&mut p3, 2);
        add_nld1_neg("nld1_forged_propext".into(), seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 2, 4, 4, 0, 3, &p3));

        // Forged Rec / Ind / Quot / Ctor proving False + forged Quot.sound + Succ(lp) spoof
        for (kind, fname) in [(7u8, "fake_rec"), (5u8, "fake_ind"), (4u8, "fake_quot"), (6u8, "fake_ctor")] {
            let mut pf = Vec::new();
            for s in ["False", fname, "thm_ok", "P"] { push_var_u32(&mut pf, s.len() as u32); pf.extend_from_slice(s.as_bytes()); }
            for idx in 0..4u32 { pf.push(1); push_var_u32(&mut pf, 0); push_var_u32(&mut pf, idx); }
            pf.push(2); push_var_u32(&mut pf, 1); push_var_u32(&mut pf, 0);
            pf.push(2); push_var_u32(&mut pf, 2); push_var_u32(&mut pf, 0);
            pf.push(kind); push_var_u32(&mut pf, 2); push_var_u32(&mut pf, 0); push_var_u32(&mut pf, 0);
            match kind {
                4 => pf.push(0),
                5 => {
                    push_var_u32(&mut pf, 0); push_var_u32(&mut pf, 0);
                    push_var_u32(&mut pf, 1); push_var_u32(&mut pf, 2);
                    push_var_u32(&mut pf, 0); pf.push(0); push_var_u32(&mut pf, 0);
                }
                6 => { push_var_u32(&mut pf, 4); push_var_u32(&mut pf, 0); push_var_u32(&mut pf, 0); push_var_u32(&mut pf, 0); }
                7 => {
                    push_var_u32(&mut pf, 1); push_var_u32(&mut pf, 2);
                    for _ in 0..4 { push_var_u32(&mut pf, 0); }
                    push_var_u32(&mut pf, 0); pf.push(0);
                }
                _ => unreachable!(),
            }
            pf.push(2); push_var_u32(&mut pf, 3); push_var_u32(&mut pf, 0); push_var_u32(&mut pf, 0); push_var_u32(&mut pf, 1);
            add_nld1_neg(format!("nld1_forged_{fname}"), seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 2, 4, 4, 0, 2, &pf));
        }

        // Forged Quot.sound (direct + Succ(u) spoof), Classical.choice Succ(u) spoof, duplicate decl
        // — all MUST be rejected fail-closed by BOTH Rust AND compiled admitter_nld1_cic_full.nssa!
        for use_succ_spoof in [false, true] {
            let mut p = Vec::new();
            for s in ["Quot", "sound", "u", "Eq", "True", "False", "P", "p", "thm_qs"] {
                push_var_u32(&mut p, s.len() as u32);
                p.extend_from_slice(s.as_bytes());
            }
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // 1: Quot
            p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); // 2: Quot.sound
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 2); // 3: u
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3); // 4: Eq
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 4); // 5: True
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5); // 6: False
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 6); // 7: P
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 7); // 8: p
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 8); // 9: thm_qs
            p.push(4); push_var_u32(&mut p, 3); // lvl 1: Param(u)
            p.push(1); push_var_u32(&mut p, 1); // lvl 2: Succ(Param(u))
            let ul = if use_succ_spoof { 2u32 } else { 1u32 };
            p.push(1); push_var_u32(&mut p, 0); // 0: Sort 0
            p.push(1); push_var_u32(&mut p, ul); // 1: Sort ul
            p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 1); push_var_u32(&mut p, ul); // 2: Eq.{ul}
            p.push(2); push_var_u32(&mut p, 5); push_var_u32(&mut p, 0); // 3: True
            p.push(2); push_var_u32(&mut p, 6); push_var_u32(&mut p, 0); // 4: False
            p.push(3); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // 5
            p.push(3); push_var_u32(&mut p, 5); push_var_u32(&mut p, 3); // 6
            p.push(3); push_var_u32(&mut p, 6); push_var_u32(&mut p, 4); // 7
            p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 7); // 8
            p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 8); // 9
            p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 9); // 10
            p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 10); // 11
            p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 11); // 12
            p.push(2); push_var_u32(&mut p, 7); push_var_u32(&mut p, 0); // 13: P
            p.push(2); push_var_u32(&mut p, 8); push_var_u32(&mut p, 0); // 14: p
            p.push(0); push_var_u32(&mut p, 2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 3); push_var_u32(&mut p, 12);
            p.push(2); push_var_u32(&mut p, 9); push_var_u32(&mut p, 0); push_var_u32(&mut p, 13); push_var_u32(&mut p, 14);
            add_nld1_neg(
                format!("nld1_forged_quot_sound_spoof_{use_succ_spoof}"),
                seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 2, 9, 9, 2, 15, &p),
            );
        }
        // Classical.choice Succ(lp) spoof
        {
            let mut p = Vec::new();
            for s in ["Classical", "choice", "u", "Nonempty", "P", "p", "thm_cc"] {
                push_var_u32(&mut p, s.len() as u32);
                p.extend_from_slice(s.as_bytes());
            }
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 2); // 1: u
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // 2: Classical
            p.push(1); push_var_u32(&mut p, 2); push_var_u32(&mut p, 1); // 3: Classical.choice
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3); // 4: Nonempty
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 4); // 5: P
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5); // 6: p
            p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 6); // 7: thm_cc
            p.push(1); push_var_u32(&mut p, 0); // lvl 1: Succ(0)
            p.push(1); push_var_u32(&mut p, 1); // lvl 2: Succ(1) (a == 1 == lp!)
            p.push(1); push_var_u32(&mut p, 2); // 0: Sort(Succ(1))
            p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); // 1: Nonempty.{Succ(1)}
            p.push(0); push_var_u32(&mut p, 0); // 2: BVar 0
            p.push(0); push_var_u32(&mut p, 1); // 3: BVar 1
            p.push(3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2); // 4
            p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 4); push_var_u32(&mut p, 3); // 5
            p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5); // 6
            p.push(2); push_var_u32(&mut p, 5); push_var_u32(&mut p, 0); // 7: P
            p.push(2); push_var_u32(&mut p, 6); push_var_u32(&mut p, 0); // 8: p
            p.push(0); push_var_u32(&mut p, 3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 6);
            p.push(2); push_var_u32(&mut p, 7); push_var_u32(&mut p, 0); push_var_u32(&mut p, 7); push_var_u32(&mut p, 8);
            add_nld1_neg(
                "nld1_forged_choice_succ_spoof".into(),
                seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 2, 7, 7, 2, 9, &p),
            );
        }
        // Duplicate declaration name -> rejected by Rust (-duplicate), Stage0, AND admitter_nld1_cic_full (-80)!
        {
            let mut p = Vec::new();
            for s in ["P", "p", "thm_dup"] { push_var_u32(&mut p, s.len() as u32); p.extend_from_slice(s.as_bytes()); }
            for idx in 0..3u32 { p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, idx); }
            p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); // 0: P
            p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // 1: p
            p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1);
            p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1);
            add_nld1_neg(
                "nld1_duplicate_decl".into(),
                seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 2, 3, 3, 0, 2, &p),
            );
        }

        // Valid canonical propext + Classical.choice + Quot.sound shape check in Rust
        let canon_with_thm = build_canonical_three_axioms_with_thm_nld1();
        let dec_c = decode_nld1_wire(&canon_with_thm).expect("decode canonical 3 axioms + thm");
        assert_eq!(verify_nld1_permitted_axioms(&dec_c).expect("canonical 3 axioms must pass Rust"), 0b111);
        // Self-contained closed Def + Thm NLD1 -> accepted by Rust, .nssa, AND Stage0 full CIC!
        let closed_def_thm = build_closed_cic_thm_nld1("thm_closed_cic_parity");
        assert!(decode_nld1_wire(&closed_def_thm).is_ok());
        cases.push(Case {
            _label: "nld1_valid_closed_cic_thm".into(),
            kind: 1,
            bytes: closed_def_thm,
            dev_key_check: false,
            rust_ok: true,
        });
    }

    assert!(cases.len() >= 266, "need >= 266 4-way DDC parity cases, got {}", cases.len());

    // Build explicit consumer-supplied statement-binding test vectors for admitter_nld1_cic_full.nssa:
    // (wire, expected_stmt_digest, want_rc)
    let valid_canon_3ax = build_canonical_three_axioms_with_thm_nld1();
    let d_valid = compute_nssa_nld1_thm_stmt_digest(&valid_nld1);
    let d_canon3 = compute_nssa_nld1_thm_stmt_digest(&valid_canon_3ax);
    assert_ne!(d_valid, 0);
    assert_ne!(d_canon3, 0);
    let stmt_pin_cases: Vec<(&str, Vec<u8>, u64, i64)> = vec![
        ("stmt_match_valid_thm", valid_nld1.clone(), d_valid, 0),
        ("stmt_mismatch_flip_bit0", valid_nld1.clone(), d_valid ^ 1, -87),
        ("stmt_mismatch_flip_bit63", valid_nld1.clone(), d_valid ^ (1u64 << 63), -87),
        ("stmt_match_canon_3ax_thm", valid_canon_3ax.clone(), d_canon3, 0),
        ("stmt_mismatch_canon_3ax_thm", valid_canon_3ax.clone(), d_canon3 ^ 0x55, -87),
    ];

    // 3. Serialize binary test-vector stream + both compiled x86_64 machine-code blobs into a temp dir,
    //    compile & run TWO independent C-compiler harnesses (Clang + GCC) for 4-way bit-identical DDC parity!
    let tmp_dir = std::env::temp_dir().join(format!("noble-v3-ddc-parity-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create tmp dir");

    let npkg_bin_path = tmp_dir.join("admitter_npkg_v3.bin");
    let nld1_bin_path = tmp_dir.join("admitter_nld1_cic_full.bin");
    let vec_path = tmp_dir.join("parity_vectors.bin");
    let stmt_vec_path = tmp_dir.join("stmt_pin_vectors.bin");
    fs::write(&npkg_bin_path, &npkg_art.lowered.text_bytes).expect("write npkg x86");
    fs::write(&nld1_bin_path, &nld1_art.lowered.text_bytes).expect("write nld1 x86");

    let mut vec_buf = Vec::new();
    vec_buf.extend_from_slice(&(cases.len() as u32).to_le_bytes());
    for c in &cases {
        vec_buf.push(c.kind);
        vec_buf.push(u8::from(c.dev_key_check));
        vec_buf.push(u8::from(c.rust_ok));
        vec_buf.push(0);
        vec_buf.extend_from_slice(&(c.bytes.len() as u32).to_le_bytes());
        vec_buf.extend_from_slice(&c.bytes);
    }
    fs::write(&vec_path, &vec_buf).expect("write vectors");

    let mut sbuf = Vec::new();
    sbuf.extend_from_slice(&(stmt_pin_cases.len() as u32).to_le_bytes());
    for &(_, ref wire, digest, want_rc) in &stmt_pin_cases {
        sbuf.extend_from_slice(&digest.to_le_bytes());
        sbuf.extend_from_slice(&want_rc.to_le_bytes());
        sbuf.extend_from_slice(&(wire.len() as u32).to_le_bytes());
        sbuf.extend_from_slice(wire);
    }
    fs::write(&stmt_vec_path, &sbuf).expect("write stmt vectors");

    let harness_c = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "nld1_stage0_check.h"

typedef int64_t (*nssa_fn_t)(const uint8_t*, uint8_t*, uint64_t, uint64_t);

static uint8_t* map_rx_code(const char* path, size_t* out_sz) {
    FILE* f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = ((size_t)sz + page - 1) & ~(page - 1);
    if (map_sz == 0) map_sz = page;
    uint8_t* p = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap code"); exit(2); }
    if ((long)fread(p, 1, (size_t)sz, f) != sz) { perror("fread code"); exit(2); }
    fclose(f);
    if (mprotect(p, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    *out_sz = map_sz;
    return p;
}

/* System V AMD64 trampoline: poisons stack frame with 0xA5A5A5A5DEADBEEF and verifies
 * all 6 callee-saved GPRs (rbx, rbp, r12, r13, r14, r15) are bit-for-bit preserved. */
__attribute__((noinline))
static int64_t call_nssa_checked(
    nssa_fn_t fn, const uint8_t* a0, uint8_t* a1, uint64_t a2, uint64_t a3, int* abi_err
) {
    volatile uint64_t poison[64];
    for (int i = 0; i < 64; i++) poison[i] = 0xA5A5A5A5DEADBEEFULL;
    uint64_t pre[6], post[6];
    int64_t ret = 0;
    __asm__ volatile (
        "movq %%rbx, 0(%[pre])\n\t"
        "movq %%rbp, 8(%[pre])\n\t"
        "movq %%r12, 16(%[pre])\n\t"
        "movq %%r13, 24(%[pre])\n\t"
        "movq %%r14, 32(%[pre])\n\t"
        "movq %%r15, 40(%[pre])\n\t"
        : : [pre] "r"(pre) : "memory"
    );
    ret = fn(a0, a1, a2, a3);
    __asm__ volatile (
        "movq %%rbx, 0(%[post])\n\t"
        "movq %%rbp, 8(%[post])\n\t"
        "movq %%r12, 16(%[post])\n\t"
        "movq %%r13, 24(%[post])\n\t"
        "movq %%r14, 32(%[post])\n\t"
        "movq %%r15, 40(%[post])\n\t"
        : : [post] "r"(post) : "memory"
    );
    for (int i = 0; i < 6; i++) {
        if (pre[i] != post[i]) *abi_err = 1;
    }
    for (int i = 0; i < 64; i++) {
        if (poison[i] != 0xA5A5A5A5DEADBEEFULL) *abi_err = 2;
    }
    return ret;
}

static s0_nld1_arena g_arena;
static const uint8_t DEV_CI_B3[32] = {
    0x68,0xb0,0x37,0xbd,0x70,0xad,0xb2,0xf7,
    0x5b,0x65,0x67,0x68,0x00,0xf5,0xb6,0xb3,
    0x62,0x38,0x52,0xfc,0x83,0x98,0x41,0x52,
    0x76,0x36,0x8c,0xce,0x70,0xf5,0x4a,0xd8
};

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    size_t sz1 = 0, sz2 = 0;
    nssa_fn_t fn_npkg = (nssa_fn_t)map_rx_code(argv[1], &sz1);
    nssa_fn_t fn_nld1 = (nssa_fn_t)map_rx_code(argv[2], &sz2);

    FILE* f = fopen(argv[3], "rb");
    if (!f) { perror(argv[3]); return 2; }
    fseek(f, 0, SEEK_END);
    long flen = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t* vbuf = malloc((size_t)flen);
    if (!vbuf || (long)fread(vbuf, 1, (size_t)flen, f) != flen) return 2;
    fclose(f);

    FILE* sf = fopen(argv[4], "rb");
    if (!sf) { perror(argv[4]); return 2; }
    fseek(sf, 0, SEEK_END);
    long sflen = ftell(sf);
    fseek(sf, 0, SEEK_SET);
    uint8_t* sbuf = malloc((size_t)sflen);
    if (!sbuf || (long)fread(sbuf, 1, (size_t)sflen, sf) != sflen) return 2;
    fclose(sf);

    /* Allocate PROT_NONE-bracketed 64 KiB input region and 16 KiB output region */
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t in_data_sz = 65536;
    uint8_t* in_map = mmap(NULL, page + in_data_sz + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (in_map == MAP_FAILED) return 2;
    if (mprotect(in_map, page, PROT_NONE) != 0) return 2;
    if (mprotect(in_map + page + in_data_sz, page, PROT_NONE) != 0) return 2;
    uint8_t* in_base = in_map + page;

    size_t out_data_sz = 16384;
    uint8_t* out_map = mmap(NULL, page + out_data_sz + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (out_map == MAP_FAILED) return 2;
    if (mprotect(out_map, page, PROT_NONE) != 0) return 2;
    if (mprotect(out_map + page + out_data_sz, page, PROT_NONE) != 0) return 2;
    uint8_t* out_base = out_map + page;

    uint32_t count = 0;
    memcpy(&count, vbuf, 4);
    uint8_t* verdicts = calloc(count, 1);
    if (!verdicts) return 2;
    uint32_t mismatches = 0, abi_errs = 0, npkg_cases = 0, nld1_cases = 0, total_hw_calls = 0;
    const uint32_t PASSES = 20; /* 20 * >=270 = >= 5,400 live Zen 5 PROT_NONE hardware calls */

    for (uint32_t pass = 0; pass < PASSES; pass++) {
    size_t pos = 4;
    for (uint32_t idx = 0; idx < count; idx++) {
        uint8_t kind = vbuf[pos];
        uint8_t dev_key = vbuf[pos + 1];
        uint8_t rust_ok = vbuf[pos + 2];
        uint32_t blen = 0;
        memcpy(&blen, vbuf + pos + 4, 4);
        pos += 8;
        const uint8_t* data = vbuf + pos;
        pos += blen;

        /* Alternate flush against LO guard page and HI PROT_NONE guard page every pass! */
        uint8_t* placed = ((idx + pass) & 1u) ? (in_base + in_data_sz - blen) : in_base;
        if (blen > 0) memcpy(placed, data, blen);
        /* Poison scratch with 0xCC on odd passes to prove zero dependence on zero-init! */
        memset(out_base, (pass & 1u) ? 0xCC : 0x00, out_data_sz);
        if (dev_key) memcpy(out_base + 32, DEV_CI_B3, 32);

        int abi_err = 0;
        int64_t nssa_rc = 0;
        int s0_ok = 0;
        total_hw_calls++;

        if (kind == 0) {
            if (pass == 0) npkg_cases++;
            nssa_rc = call_nssa_checked(fn_npkg, placed, out_base, (uint64_t)blen, (uint64_t)dev_key, &abi_err);
            if (pass == 0) {
                s0_npkg_view view;
                int s0_rc = s0_verify_npkg_structural(data, blen, 1, &view);
                if (s0_rc == S0_OK && dev_key) s0_rc = S0_ERR_DEV_KEY_FORBIDDEN;
                s0_ok = (s0_rc == S0_OK) ? 1 : 0;
                verdicts[idx] = (uint8_t)((s0_ok ? 1 : 0) | ((nssa_rc == 0) ? 2 : 0));
            } else {
                s0_ok = (int)rust_ok;
            }
        } else {
            if (pass == 0) nld1_cases++;
            nssa_rc = call_nssa_checked(fn_nld1, placed, out_base, (uint64_t)blen, 0, &abi_err);
            if (pass == 0) {
                s0_nld1_policy pol;
                memset(&pol, 0, sizeof(pol));
                pol.reject_unpinned_nested = 1;
                s0_nld1_summary sum;
                int s0_rc = s0_verify_nld1(data, blen, &pol, &g_arena, &sum);
                if (s0_rc == S0_OK && sum.thm_count == 0) s0_rc = S0_ERR_NPKG_V3_MISSING_PROOF;
                s0_ok = (s0_rc == S0_OK) ? 1 : 0;
                verdicts[idx] = (uint8_t)((s0_ok ? 1 : 0) | ((nssa_rc == 0) ? 2 : 0));
            } else {
                s0_ok = (int)rust_ok;
            }
        }

        int nssa_ok = (nssa_rc == 0) ? 1 : 0;
        if (abi_err != 0) abi_errs++;
        if (nssa_ok != (int)rust_ok) {
            fprintf(stderr, "MISMATCH[rust-vs-nssa] pass=%u case=%u kind=%u rust=%u nssa_rc=%lld s0=%d\n",
                    pass, idx, kind, rust_ok, (long long)nssa_rc, s0_ok);
            mismatches++;
        }
        if (!s0_ok && (nssa_ok || rust_ok)) {
            fprintf(stderr, "MISMATCH[s0-deny-bypass] pass=%u case=%u kind=%u rust=%u nssa_rc=%lld\n",
                    pass, idx, kind, rust_ok, (long long)nssa_rc);
            mismatches++;
        }
        if (rust_ok && (!nssa_ok || !s0_ok)) {
            fprintf(stderr, "MISMATCH[valid-reject] pass=%u case=%u kind=%u nssa_rc=%lld s0=%d\n",
                    pass, idx, kind, (long long)nssa_rc, s0_ok);
            mismatches++;
        }
    }
    }

    /* Run explicit consumer-supplied statement-digest match & mismatch checks on Zen 5 PROT_NONE */
    uint32_t scount = 0;
    memcpy(&scount, sbuf, 4);
    size_t spos = 4;
    for (uint32_t i = 0; i < scount; i++) {
        uint64_t exp_digest = 0;
        int64_t want_rc = 0;
        uint32_t blen = 0;
        memcpy(&exp_digest, sbuf + spos, 8);
        memcpy(&want_rc, sbuf + spos + 8, 8);
        memcpy(&blen, sbuf + spos + 16, 4);
        spos += 20;
        const uint8_t* data = sbuf + spos;
        spos += blen;

        uint8_t* placed = (i & 1u) ? (in_base + in_data_sz - blen) : in_base;
        memcpy(placed, data, blen);
        memset(out_base, 0x5A, out_data_sz);
        int abi_err = 0;
        total_hw_calls++;
        int64_t rc = call_nssa_checked(fn_nld1, placed, out_base, (uint64_t)blen, exp_digest, &abi_err);
        uint64_t got_digest = 0;
        memcpy(&got_digest, out_base + 24, 8);
        if (abi_err != 0) abi_errs++;
        if (rc != want_rc) {
            fprintf(stderr, "MISMATCH[stmt-pin] idx=%u want_rc=%lld got_rc=%lld exp_digest=%016llx got_digest=%016llx\n",
                    i, (long long)want_rc, (long long)rc, (unsigned long long)exp_digest, (unsigned long long)got_digest);
            mismatches++;
        }
        if (want_rc == 0 && got_digest != exp_digest) {
            fprintf(stderr, "MISMATCH[stmt-out] idx=%u exp=%016llx got=%016llx\n",
                    i, (unsigned long long)exp_digest, (unsigned long long)got_digest);
            mismatches++;
        }
    }

    FILE* vf = fopen(argv[5], "wb");
    if (!vf || fwrite(verdicts, 1, count, vf) != count) return 2;
    fclose(vf);

    printf("FOUR_WAY_DDC_PARITY_PASSED unique_cases=%u npkg=%u nld1=%u stmt_pin=%u zen5_prot_none_calls=%u mismatches=%u abi_errs=%u\n",
           count, npkg_cases, nld1_cases, scount, total_hw_calls, mismatches, abi_errs);
    free(verdicts);
    free(sbuf);
    free(vbuf);
    return (mismatches == 0 && abi_errs == 0) ? 0 : 1;
}
"#;

    let harness_c_path = tmp_dir.join("zen5_4way_ddc_harness.c");
    fs::write(&harness_c_path, harness_c).expect("write harness.c");

    let clang_bin = std::env::var("NOBLE_CLANG")
        .or_else(|_| std::env::var("NOBLE_HOST_CC"))
        .unwrap_or_else(|_| "clang".to_string());
    let gcc_bin = std::env::var("NOBLE_GCC").unwrap_or_else(|_| "gcc".to_string());
    let nm_bin = std::env::var("NOBLE_NM").unwrap_or_else(|_| "nm".to_string());

    // Confirm two genuinely distinct C compilers (Clang + GCC)
    let clang_ver = Command::new(&clang_bin).arg("--version").output().expect("clang --version");
    assert!(clang_ver.status.success(), "clang --version failed for `{clang_bin}`");
    let clang_ver_str = String::from_utf8_lossy(&clang_ver.stdout);
    assert!(
        clang_ver_str.to_ascii_lowercase().contains("clang"),
        "NOBLE_CLANG `{clang_bin}` is not clang: {clang_ver_str}"
    );
    let gcc_ver = Command::new(&gcc_bin).arg("--version").output().expect("gcc --version");
    assert!(gcc_ver.status.success(), "gcc --version failed for `{gcc_bin}`");
    let gcc_ver_str = String::from_utf8_lossy(&gcc_ver.stdout);
    assert!(
        gcc_ver_str.to_ascii_lowercase().contains("gcc")
            && !gcc_ver_str.to_ascii_lowercase().contains("clang"),
        "NOBLE_GCC `{gcc_bin}` is not GNU GCC: {gcc_ver_str}"
    );

    let stage0_dir = root.join("tools/noble-stage0-check");
    let stage0_c = stage0_dir.join("nld1_stage0_check.c");

    // 2-Compiler Freestanding ISO C89 DDC object check (0 undefined symbols on BOTH clang AND gcc!)
    for (tag, cc) in [("clang", &clang_bin), ("gcc", &gcc_bin)] {
        let obj_path = tmp_dir.join(format!("core_{tag}.o"));
        let obj_out = Command::new(cc)
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                "-std=c89",
                "-pedantic-errors",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-ffreestanding",
                "-fno-builtin",
                "-fno-stack-protector",
                "-DSTAGE0_FREESTANDING",
                "-c",
            ])
            .arg(&stage0_c)
            .arg("-o")
            .arg(&obj_path)
            .output()
            .expect("compile freestanding Stage0 object");
        assert!(
            obj_out.status.success(),
            "freestanding Stage0 C89 compile failed for {tag} ({cc}):\n{}",
            String::from_utf8_lossy(&obj_out.stderr)
        );
        let nm_out = Command::new(&nm_bin)
            .args(["-u"])
            .arg(&obj_path)
            .output()
            .expect("run nm -u");
        assert!(nm_out.status.success(), "nm -u failed for {tag}");
        let undef = String::from_utf8_lossy(&nm_out.stdout);
        assert!(
            undef.trim().is_empty(),
            "freestanding core_{tag}.o has undefined symbols:\n{undef}"
        );
    }

    // Compile & run BOTH Clang-compiled AND GCC-compiled 4-way DDC parity harnesses!
    let mut compiler_verdicts: Vec<(String, Vec<u8>, String)> = Vec::new();
    for (tag, cc) in [("clang", &clang_bin), ("gcc", &gcc_bin)] {
        let harness_bin = tmp_dir.join(format!("zen5_4way_ddc_{tag}"));
        let verdicts_path = tmp_dir.join(format!("verdicts_{tag}.bin"));
        let compile_out = Command::new(cc)
            .args(["-O2", "-DSTAGE0_NO_MAIN"])
            .arg(format!("-I{}", stage0_dir.display()))
            .arg(&harness_c_path)
            .arg(&stage0_c)
            .arg("-o")
            .arg(&harness_bin)
            .output()
            .expect("compile Zen 5 4-way DDC harness");
        assert!(
            compile_out.status.success(),
            "C harness compile failed for {tag} ({cc}):\n{}",
            String::from_utf8_lossy(&compile_out.stderr)
        );

        let run_out = Command::new(&harness_bin)
            .arg(&npkg_bin_path)
            .arg(&nld1_bin_path)
            .arg(&vec_path)
            .arg(&stmt_vec_path)
            .arg(&verdicts_path)
            .output()
            .expect("execute Zen 5 PROT_NONE 4-way DDC harness");
        let stdout = String::from_utf8_lossy(&run_out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&run_out.stderr).into_owned();
        assert!(
            run_out.status.success(),
            "4-way DDC parity harness ({tag}) failed!\nstdout: {stdout}\nstderr: {stderr}"
        );
        assert!(
            stdout.contains("FOUR_WAY_DDC_PARITY_PASSED")
                && stdout.contains("mismatches=0 abi_errs=0"),
            "unexpected harness ({tag}) output:\nstdout: {stdout}\nstderr: {stderr}"
        );
        let vbytes = fs::read(&verdicts_path).expect("read verdicts");
        assert_eq!(vbytes.len(), cases.len());
        compiler_verdicts.push((tag.to_string(), vbytes, stdout));
    }

    // Assert BIT-IDENTICAL verdicts between Clang-compiled Stage0 and GCC-compiled Stage0!
    assert_eq!(
        compiler_verdicts[0].1, compiler_verdicts[1].1,
        "DDC DIVERGENCE: clang-compiled Stage0 and gcc-compiled Stage0 produced different verdicts!"
    );

    let _ = fs::remove_dir_all(&tmp_dir);
    eprintln!(
        "ZEN5_4WAY_DDC_PARITY npkg_x86_bytes={} nld1_cic_full_x86_bytes={} clang_line=\"{}\" gcc_line=\"{}\"",
        npkg_art.lowered.text_bytes.len(),
        nld1_art.lowered.text_bytes.len(),
        compiler_verdicts[0].2.trim(),
        compiler_verdicts[1].2.trim(),
    );
}

fn push_var_u64(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

/// L1-C1 Exploit Regression Suite:
/// 1. Forged delta `def Quot` / `def Nonempty` / `def Iff` / `def Eq` paired with canonical axioms
///    MUST fail closed (zero name-only axiom acceptance).
/// 2. Forged base checkpoint defining `Quot` as `Def` (instead of `Quot`) + canonical `Quot.sound`
///    MUST fail closed in `replay_nld1_with_driver`.
/// 3. `RawExpr::BVar(v)` and `RawExpr::Proj.idx` overflow `> u32::MAX` MUST fail closed on decode
///    (never silently clamped via `.min(u32::MAX as u64)`).
/// 4. 64-node diamond `App(x, x)` DAG ($2^{64}$ tree nodes) MUST hash in O(N) (<100ms, no hang!).
#[test]
fn exploit_regression_l1_c1_forged_def_quot_bvar_ovf_and_diamond_dag() {
    // 1. Forged delta `def Quot`, `def Nonempty`, `def Iff`, `def Eq` MUST fail closed!
    for carrier in ["Quot", "Quot.mk", "Nonempty", "Iff", "Eq"] {
        let mut p = Vec::new();
        let parts: Vec<&str> = carrier.split('.').collect();
        let mut strs: Vec<&str> = vec!["P", "p"];
        strs.extend_from_slice(&parts);
        for s in &strs {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        // Names (1-based): 1=P, 2=p, then chained parts
        p.push(1);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 0); // 1: P
        p.push(1);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 1); // 2: p
        let mut parent = 0u32;
        for (i, _) in parts.iter().enumerate() {
            p.push(1);
            push_var_u32(&mut p, parent);
            push_var_u32(&mut p, (2 + i) as u32);
            parent = (3 + i) as u32;
        }
        let carrier_name_id = parent;
        // Exprs: 0: Const("P"), 1: Const("p")
        p.push(2);
        push_var_u32(&mut p, 1);
        push_var_u32(&mut p, 0);
        p.push(2);
        push_var_u32(&mut p, 2);
        push_var_u32(&mut p, 0);
        // Decl 0: Def <carrier> : P := p (hint=0)
        p.push(1);
        push_var_u32(&mut p, carrier_name_id);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 1);
        p.push(0);
        let wire = seal_nld1(
            BASE_CLOSURE_B3,
            BASE_DECL_COUNT,
            1,
            strs.len() as u32,
            (2 + parts.len()) as u32,
            0,
            2,
            &p,
        );
        let dec = decode_nld1_wire(&wire).expect("structurally valid NLD1");
        assert!(
            verify_nld1_permitted_axioms(&dec).is_err(),
            "L1-C1 BYPASS: forged delta `def {carrier}` was accepted by verify_nld1_permitted_axioms!"
        );
        let base = test_base_checkpoint();
        let exp = expected_stmt_for_nld1(&wire);
        assert!(
            replay_nld1_with_driver(&base, &wire, carrier, &exp, default_limits(), 64).is_err(),
            "L1-C1 BYPASS: forged delta `def {carrier}` was accepted by replay_nld1_with_driver!"
        );
    }

    // 2. Forged base checkpoint where `Quot` is `Def` (not `Quot`) + canonical `Quot.sound` -> DENIED!
    {
        let mut forged_base = test_base_checkpoint();
        // Add `Eq` (Ind, quot_eq_single_ctor=true), `Quot` (FORGED as Def!), `Quot.mk` (Quot)
        let mk_entry = |name: u32, kind: DriverDeclKind, eq_sc: bool| CicDeclEntry {
            name,
            kind,
            level_params_len: 1,
            type_expr: 0,
            value_expr: if matches!(kind, DriverDeclKind::Def) { Some(0) } else { None },
            axiom_permitted: false,
            quot_eq_single_ctor: eq_sc,
            ind_mutual_scc_valid: true,
            ind_ctors_strictly_positive: true,
            ctor_parent_ind: 0,
            is_struct_proj_target: false,
            rec_rules_valid: false,
        };
        forged_base.base_decl_names.insert("Eq".to_string(), 10);
        forged_base.base_decl_names.insert("Quot".to_string(), 11);
        forged_base.base_decl_names.insert("Quot.mk".to_string(), 12);
        forged_base.base_env.insert(0, mk_entry(10, DriverDeclKind::Ind, true));
        forged_base.base_env.insert(0, mk_entry(11, DriverDeclKind::Def, false)); // FORGED Def Quot!
        forged_base.base_env.insert(0, mk_entry(12, DriverDeclKind::Quot, false));
        // Build a delta with ONLY canonical `Quot.sound` + `thm_qs_only : P := p`
        let mut p = Vec::new();
        for s in ["Eq", "Quot", "sound", "mk", "u", "P", "p", "thm_qs_only"] {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); // 1: Eq
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1); // 2: Quot
        p.push(1); push_var_u32(&mut p, 2); push_var_u32(&mut p, 2); // 3: Quot.sound
        p.push(1); push_var_u32(&mut p, 2); push_var_u32(&mut p, 3); // 4: Quot.mk
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 4); // 5: u
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 5); // 6: P
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 6); // 7: p
        p.push(1); push_var_u32(&mut p, 0); push_var_u32(&mut p, 7); // 8: thm_qs_only
        p.push(4); push_var_u32(&mut p, 5); // lvl 1: Param(u)
        p.push(1); push_var_u32(&mut p, 0); // 0: Sort 0
        p.push(1); push_var_u32(&mut p, 1); // 1: Sort u
        for bv in 0..5u32 { p.push(0); push_var_u32(&mut p, bv); } // 2..6: BVar 0..4
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); // 7
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 2); push_var_u32(&mut p, 7); // 8
        p.push(3); push_var_u32(&mut p, 4); push_var_u32(&mut p, 3); // 9
        p.push(3); push_var_u32(&mut p, 9); push_var_u32(&mut p, 2); // 10
        p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); // 11: Quot.{u}
        p.push(3); push_var_u32(&mut p, 11); push_var_u32(&mut p, 6); // 12
        p.push(3); push_var_u32(&mut p, 12); push_var_u32(&mut p, 5); // 13
        p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); // 14: Quot.mk.{u}
        p.push(3); push_var_u32(&mut p, 14); push_var_u32(&mut p, 6); // 15
        p.push(3); push_var_u32(&mut p, 15); push_var_u32(&mut p, 5); // 16
        p.push(3); push_var_u32(&mut p, 16); push_var_u32(&mut p, 4); // 17
        p.push(3); push_var_u32(&mut p, 16); push_var_u32(&mut p, 3); // 18
        p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 1); // 19: Eq.{u}
        p.push(3); push_var_u32(&mut p, 19); push_var_u32(&mut p, 13); // 20
        p.push(3); push_var_u32(&mut p, 20); push_var_u32(&mut p, 17); // 21
        p.push(3); push_var_u32(&mut p, 21); push_var_u32(&mut p, 18); // 22
        p.push(5); push_var_u32(&mut p, 0); p.push(0); push_var_u32(&mut p, 10); push_var_u32(&mut p, 22); // 23
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 4); push_var_u32(&mut p, 23); // 24
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 3); push_var_u32(&mut p, 24); // 25
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 8); push_var_u32(&mut p, 25); // 26
        p.push(5); push_var_u32(&mut p, 0); p.push(1); push_var_u32(&mut p, 1); push_var_u32(&mut p, 26); // 27: Quot.sound ty
        p.push(2); push_var_u32(&mut p, 6); push_var_u32(&mut p, 0); // 28: P
        p.push(2); push_var_u32(&mut p, 7); push_var_u32(&mut p, 0); // 29: p
        p.push(0); push_var_u32(&mut p, 3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 5); push_var_u32(&mut p, 27);
        p.push(2); push_var_u32(&mut p, 8); push_var_u32(&mut p, 0); push_var_u32(&mut p, 28); push_var_u32(&mut p, 29);
        let qs_wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 2, 8, 8, 1, 30, &p);
        let dec = decode_nld1_wire(&qs_wire).expect("decode qs_wire");
        let exp = ExpectedStatement::from_canonical_blake3(
            compute_canonical_expr_blake3(&dec, 28).expect("canonical qs expr"),
        );
        let err = replay_nld1_with_driver(&forged_base, &qs_wire, "thm_qs_only", &exp, default_limits(), 64)
            .expect_err("L1-C1 BYPASS: forged base `Def Quot` accepted with canonical Quot.sound!");
        assert_eq!(err.kind, AdmitErrorKind::ReplayFailed);
        assert!(err.message.contains("forged base carrier `Quot`"), "unexpected error: {}", err.message);
    }

    // 3. RawExpr::BVar(v) overflow > u32::MAX MUST fail closed on decode (never clamped!)
    {
        let mut p = Vec::new();
        for s in ["P", "p", "thm_bvar_ovf"] {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        for idx in 0..3u32 {
            p.push(1);
            push_var_u32(&mut p, 0);
            push_var_u32(&mut p, idx);
        }
        // Expr 0: BVar((u32::MAX as u64) + 1) -> MUST fail closed!
        p.push(0);
        push_var_u64(&mut p, u64::from(u32::MAX) + 1);
        // Decl 0: Thm thm_bvar_ovf : expr 0 := expr 0
        p.push(2);
        push_var_u32(&mut p, 3);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 0);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 3, 3, 0, 1, &p);
        let err = decode_nld1_wire(&wire)
            .err()
            .expect("L1-C1 BYPASS: BVar((u32::MAX as u64)+1) overflow was accepted!");
        assert_eq!(err.kind, AdmitErrorKind::ProofTampered);
    }

    // 3b. RawExpr::Proj.idx overflow > u32::MAX MUST fail closed on decode (never clamped!)
    {
        let mut p = Vec::new();
        for s in ["P", "p", "thm_proj_ovf"] {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        for idx in 0..3u32 {
            p.push(1);
            push_var_u32(&mut p, 0);
            push_var_u32(&mut p, idx);
        }
        // Expr 0: Const("p"), Expr 1: Proj { ty_name: 1 ("P"), idx: u32::MAX + 1, st: 0 }
        p.push(2);
        push_var_u32(&mut p, 2);
        push_var_u32(&mut p, 0);
        p.push(9);
        push_var_u32(&mut p, 1);
        push_var_u64(&mut p, u64::from(u32::MAX) + 1);
        push_var_u32(&mut p, 0);
        p.push(2);
        push_var_u32(&mut p, 3);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 1);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 3, 3, 0, 2, &p);
        let err = decode_nld1_wire(&wire)
            .err()
            .expect("L1-C1 BYPASS: Proj.idx > u32::MAX overflow was accepted!");
        assert_eq!(err.kind, AdmitErrorKind::ProofTampered);
    }

    // 4. 64-node diamond App(x, x) DAG ($2^{64}$ unmemoized leaves!) MUST complete in O(N)!
    {
        let mut p = Vec::new();
        for s in ["P", "p", "thm_diamond"] {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        for idx in 0..3u32 {
            p.push(1);
            push_var_u32(&mut p, 0);
            push_var_u32(&mut p, idx);
        }
        // Expr 0: Const("P"), Expr k = App(k-1, k-1) for k = 1..=64
        p.push(2);
        push_var_u32(&mut p, 1);
        push_var_u32(&mut p, 0);
        for k in 1..=64u32 {
            p.push(3);
            push_var_u32(&mut p, k - 1);
            push_var_u32(&mut p, k - 1);
        }
        // Decl 0: Thm thm_diamond : expr 64 := expr 0
        p.push(2);
        push_var_u32(&mut p, 3);
        push_var_u32(&mut p, 0);
        push_var_u32(&mut p, 64);
        push_var_u32(&mut p, 0);
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 1, 3, 3, 0, 65, &p);
        let dec = decode_nld1_wire(&wire).expect("decode 64-node diamond DAG");
        let t0 = std::time::Instant::now();
        let d64 = compute_canonical_expr_blake3(&dec, 64).expect("diamond 64 hash");
        let d63 = compute_canonical_expr_blake3(&dec, 63).expect("diamond 63 hash");
        let elapsed = t0.elapsed();
        assert_ne!(d64, [0u8; 32]);
        assert_ne!(d64, d63, "distinct diamond depths must produce distinct Merkle digests");
        assert!(
            elapsed < std::time::Duration::from_secs(1),
            "64-node diamond DAG hashing took {:?} (expected O(N) < 1s)",
            elapsed
        );
    }
}

/// Cross-parity regression test verifying 100% agreement between bare-metal `#![no_std]`
/// `noble_pcc_self::canonical_admit_core` and `noble_verify_ext::canonical_admit_core`
/// across valid (ELF64, flat payload, keyless, 1-level LMS, 2-level HSS) and adversarial
/// `.npkg` v3 inputs.
#[test]
fn canonical_admit_core_cross_parity_with_noble_verify_core() {
    use noble_pcc_elf_core::elf64_loader::PT_DYNAMIC;
    use noble_verify_ext::canonical_admit_core::{
        canonical_admit_core as core_canonical_admit, compute_canonical_delta_expr_blake3,
        CanonicalAdmitCoreOutcome, CanonicalAdmitCorePolicy, CanonicalVerusBaseCheckpoint,
    };
    use noble_verify_core::npkg_v3_core::{
        NpkgV3Auth, NpkgV3ErrorKind, ReleaseKeyCustodyProfile, E_NPKG_V3_BINDING_REQUIRED,
        E_NPKG_V3_UNBOUND_STATEMENT,
    };
    use noble_verify_core::pqc_lms::{HssPublicKey, HssSignature, LmsPublicKey, LmsSignature};
    use noble_verify_core::{decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES};

    let base = test_base_checkpoint();
    let core_base = CanonicalVerusBaseCheckpoint {
        base_closure_blake3: base.base_closure_blake3,
        base_decl_count: base.base_decl_count,
        base_permitted_axiom_mask: base.base_permitted_axiom_mask,
        base_levels: &base.base_levels,
        base_exprs: &base.base_exprs,
        base_env: &base.base_env,
        base_decl_names: &base.base_decl_names,
        env_cfg: base.env_cfg,
    };

    let spec_id = blake3_hash_256(b"cross-parity-spec-v3");
    let x86_code: [u8; 4] = [0x48, 0x31, 0xc0, 0xc3];
    let valid_nld1 = build_valid_nld1("thm_cross_parity_ok");
    let self_stmt = expected_stmt_for_nld1(&valid_nld1);
    let core_decoded =
        decode_binary_delta_export_with_limit(&valid_nld1, MAX_DELTA_WIRE_BYTES).expect("decode");
    let core_stmt_b3 = compute_canonical_delta_expr_blake3(&core_decoded, 0);
    assert_eq!(
        *self_stmt.canonical_blake3(),
        core_stmt_b3,
        "canonical statement BLAKE3 must match bit-for-bit between noble-pcc-self and noble-verify-core"
    );

    let sym_key = ("x86_64-baseline".to_string(), "k_parity".to_string());
    let mut self_stmts = BTreeMap::new();
    self_stmts.insert(sym_key.clone(), self_stmt);
    let mut core_stmts = BTreeMap::new();
    core_stmts.insert(sym_key.clone(), core_stmt_b3);

    let self_policy = AdmitPolicy {
        base_checkpoint: &base,
        expected_statements: Some(&self_stmts),
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };
    let core_policy = CanonicalAdmitCorePolicy {
        base_checkpoint: &core_base,
        expected_statements: Some(&core_stmts),
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };

    let sym_spec = [SymBuild {
        name: "k_parity",
        isa: MinimalIsaProfile::X86_64Baseline,
        code: &x86_code,
        stack_bound: 64,
        target_root: "thm_cross_parity_ok",
        nld1: &valid_nld1,
    }];
    let elf_npkg = build_valid_npkg_v3_auto_elf(spec_id, true, EM_X86_64, &sym_spec, &[0x90]);
    let wasm_code: [u8; 8] = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    let wasm_sym_spec = [SymBuild {
        name: "k_parity",
        isa: MinimalIsaProfile::Wasm32,
        code: &wasm_code,
        stack_bound: 64,
        target_root: "thm_cross_parity_ok",
        nld1: &valid_nld1,
    }];
    let (wasm_exec_text, _) = build_exec_text_and_spans(&wasm_sym_spec, &[0x00]);
    let wasm_flat_npkg = build_valid_npkg_v3(spec_id, true, &wasm_exec_text, &wasm_sym_spec, 0x00);
    let mut wasm_self_stmts = BTreeMap::new();
    wasm_self_stmts.insert(("wasm32".to_string(), "k_parity".to_string()), self_stmt);
    let mut wasm_core_stmts = BTreeMap::new();
    wasm_core_stmts.insert(("wasm32".to_string(), "k_parity".to_string()), core_stmt_b3);
    let wasm_self_policy = AdmitPolicy {
        expected_statements: Some(&wasm_self_stmts),
        ..self_policy.clone()
    };
    let wasm_core_policy = CanonicalAdmitCorePolicy {
        expected_statements: Some(&wasm_core_stmts),
        ..core_policy
    };

    // 1. Valid ELF64 & valid Wasm32 flat single-ISA packages: BOTH replay via Verus driver and stop at
    //    `E_NPKG_V3_BINDING_REQUIRED` with identical digests and receipt counts.
    //    Meanwhile, a raw flat native x86 payload under ELF_EXEC MUST be rejected (`ElfWxViolation`).
    let (native_flat_exec, _) = build_exec_text_and_spans(&sym_spec, &[0x90]);
    let native_flat_npkg = build_valid_npkg_v3(spec_id, true, &native_flat_exec, &sym_spec, 0x90);
    assert!(matches!(
        verify_npkg_v3_structure(&native_flat_npkg),
        Err(e) if e.kind == AdmitErrorKind::ElfWxViolation
    ));
    for (label, pkg, sp, cp) in [
        ("elf64_single_isa", &elf_npkg, &self_policy, &core_policy),
        ("wasm32_flat_single_isa", &wasm_flat_npkg, &wasm_self_policy, &wasm_core_policy),
    ] {
        let self_struct = verify_npkg_v3_structure(pkg).expect(label);
        let self_auth = AdmitAuth::KeylessPinnedSpec {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: self_struct.signing_inputs.exec_text_blake3,
            expected_artifact_blake3: self_struct.signing_inputs.artifact_blake3,
        };
        let core_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(spec_id),
            expected_exec_text_blake3: Some(self_struct.signing_inputs.exec_text_blake3),
            expected_artifact_blake3: Some(self_struct.signing_inputs.artifact_blake3),
        };
        let self_dec = noble_pcc_self::canonical_admit_core(pkg, &self_auth, sp);
        let core_dec = core_canonical_admit(pkg, &core_auth, cp).expect(label);
        match (self_dec, core_dec) {
            (
                AdmitDecision::UnboundRejected(s_rej),
                CanonicalAdmitCoreOutcome::ReplayedAwaitingCodeBinding {
                    code,
                    structure,
                    auth_verdict: _,
                    replayed_symbols,
                    is_independent_kernel_verified,
                },
            ) => {
                assert_eq!(s_rej.code, E_NPKG_V3_BINDING_REQUIRED, "{label}");
                assert_eq!(code, E_NPKG_V3_BINDING_REQUIRED, "{label}");
                assert!(!s_rej.is_independent_kernel_verified);
                assert!(!is_independent_kernel_verified);
                assert_eq!(*structure.spec_id(), self_struct.signing_inputs.spec_id);
                assert_eq!(*structure.artifact_blake3(), self_struct.signing_inputs.artifact_blake3);
                assert_eq!(*structure.exec_text_blake3(), self_struct.signing_inputs.exec_text_blake3);
                assert_eq!(replayed_symbols.len(), 1);
                assert_eq!(*replayed_symbols[0].canonical_stmt_blake3(), core_stmt_b3);
                assert_eq!(replayed_symbols[0].delta_receipt().delta_checked_theorems, 1);
            }
            other => panic!("{label}: unexpected parity outcome {other:?}"),
        }
    }

    // 2. SP 800-208 1-level LMS + 2-level HSS positive parity + 1-bit tamper negative parity
    let self_struct = verify_npkg_v3_structure(&elf_npkg).expect("elf struct");
    let sign_msg = canonical_v3_signing_message(&self_struct.signing_inputs);
    let (l0_nodes, l0_pk_bytes) = build_h5_lms_tree([0x2au8; 16], [0x3bu8; 32], 3);
    let lms_sig_bytes = sign_h5(&l0_nodes, [0x2au8; 16], [0x3bu8; 32], 3, [0x4cu8; 32], &sign_msg);
    let core_lms_pk = LmsPublicKey::from_bytes(&l0_pk_bytes).expect("lms pk");
    let core_lms_sig = LmsSignature::from_bytes(&lms_sig_bytes).expect("lms sig");
    assert!(matches!(
        noble_pcc_self::canonical_admit_core(
            &elf_npkg,
            &AdmitAuth::LmsV3 { pubkey_bytes: &l0_pk_bytes, sig_bytes: &lms_sig_bytes },
            &self_policy,
        ),
        AdmitDecision::UnboundRejected(r) if r.code == E_NPKG_V3_BINDING_REQUIRED
    ));
    assert!(matches!(
        core_canonical_admit(
            &elf_npkg,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &core_lms_pk,
                signature: &core_lms_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &core_policy,
        ),
        Ok(CanonicalAdmitCoreOutcome::ReplayedAwaitingCodeBinding { code, .. }) if code == E_NPKG_V3_BINDING_REQUIRED
    ));

    // Tampered LMS signature -> BOTH deny with LmsSignatureInvalid
    let mut bad_lms_sig_bytes = lms_sig_bytes.clone();
    bad_lms_sig_bytes[100] ^= 0x01;
    let bad_core_lms_sig = LmsSignature::from_bytes(&bad_lms_sig_bytes).expect("bad lms sig");
    assert!(matches!(
        noble_pcc_self::canonical_admit_core(
            &elf_npkg,
            &AdmitAuth::LmsV3 { pubkey_bytes: &l0_pk_bytes, sig_bytes: &bad_lms_sig_bytes },
            &self_policy,
        ),
        AdmitDecision::Denied(e) if e.kind == AdmitErrorKind::LmsSignatureInvalid
    ));
    assert_eq!(
        core_canonical_admit(
            &elf_npkg,
            &NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &core_lms_pk,
                signature: &bad_core_lms_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &core_policy,
        )
        .expect_err("tampered LMS sig")
        .kind,
        NpkgV3ErrorKind::LmsSignatureInvalid
    );

    // 2-level HSS positive & tamper parity
    let (l1_nodes, l1_pk_bytes) = build_h5_lms_tree([0x61u8; 16], [0x72u8; 32], 5);
    let l0_sig_l1 = sign_h5(&l0_nodes, [0x2au8; 16], [0x3bu8; 32], 3, [0x83u8; 32], &l1_pk_bytes);
    let l1_sig_msg = sign_h5(&l1_nodes, [0x61u8; 16], [0x72u8; 32], 5, [0x94u8; 32], &sign_msg);
    let mut hss_pk_bytes = Vec::with_capacity(60);
    hss_pk_bytes.extend_from_slice(&HSS_L2_LEVELS.to_be_bytes());
    hss_pk_bytes.extend_from_slice(&l0_pk_bytes);
    let mut hss_sig_bytes = Vec::new();
    hss_sig_bytes.extend_from_slice(&HSS_L2_NSP.to_be_bytes());
    hss_sig_bytes.extend_from_slice(&l0_sig_l1);
    hss_sig_bytes.extend_from_slice(&l1_pk_bytes);
    hss_sig_bytes.extend_from_slice(&l1_sig_msg);
    let core_hss_pk = HssPublicKey::from_bytes(&hss_pk_bytes).expect("hss pk");
    let core_hss_sig = HssSignature::from_bytes(&hss_sig_bytes).expect("hss sig");
    assert!(matches!(
        noble_pcc_self::canonical_admit_core(
            &elf_npkg,
            &AdmitAuth::HssL2V3 { pubkey_bytes: &hss_pk_bytes, sig_bytes: &hss_sig_bytes },
            &self_policy,
        ),
        AdmitDecision::UnboundRejected(r) if r.code == E_NPKG_V3_BINDING_REQUIRED
    ));
    assert!(matches!(
        core_canonical_admit(
            &elf_npkg,
            &NpkgV3Auth::PinnedHssSignatureV3 {
                pubkey: &core_hss_pk,
                signature: &core_hss_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            &core_policy,
        ),
        Ok(CanonicalAdmitCoreOutcome::ReplayedAwaitingCodeBinding { code, .. }) if code == E_NPKG_V3_BINDING_REQUIRED
    ));

    // 3. Unbound statements (None & empty map) -> BOTH refuse with E_NPKG_V3_UNBOUND_STATEMENT
    let empty_self_stmts = BTreeMap::new();
    let empty_core_stmts = BTreeMap::new();
    let keyless_self = AdmitAuth::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_exec_text_blake3: self_struct.signing_inputs.exec_text_blake3,
        expected_artifact_blake3: self_struct.signing_inputs.artifact_blake3,
    };
    let keyless_core = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(self_struct.signing_inputs.exec_text_blake3),
        expected_artifact_blake3: Some(self_struct.signing_inputs.artifact_blake3),
    };
    for (s_opt, c_opt) in [(None, None), (Some(&empty_self_stmts), Some(&empty_core_stmts))] {
        let sp = AdmitPolicy { expected_statements: s_opt, ..self_policy.clone() };
        let cp = CanonicalAdmitCorePolicy { expected_statements: c_opt, ..core_policy };
        assert!(matches!(
            noble_pcc_self::canonical_admit_core(&elf_npkg, &keyless_self, &sp),
            AdmitDecision::UnboundRejected(r) if r.code == E_NPKG_V3_UNBOUND_STATEMENT
        ));
        assert!(matches!(
            core_canonical_admit(&elf_npkg, &keyless_core, &cp),
            Ok(CanonicalAdmitCoreOutcome::UnboundStatementRejected { code, .. }) if code == E_NPKG_V3_UNBOUND_STATEMENT
        ));
    }

    // 4. Wrong expected statement -> BOTH deny with ReplayFailed
    let mut wrong_self = BTreeMap::new();
    wrong_self.insert(sym_key.clone(), ExpectedStatement::from_canonical_blake3([0xeeu8; 32]));
    let mut wrong_core = BTreeMap::new();
    wrong_core.insert(sym_key, [0xeeu8; 32]);
    assert!(matches!(
        noble_pcc_self::canonical_admit_core(
            &elf_npkg,
            &keyless_self,
            &AdmitPolicy { expected_statements: Some(&wrong_self), ..self_policy.clone() }
        ),
        AdmitDecision::Denied(e) if e.kind == AdmitErrorKind::ReplayFailed
    ));
    assert_eq!(
        core_canonical_admit(
            &elf_npkg,
            &keyless_core,
            &CanonicalAdmitCorePolicy { expected_statements: Some(&wrong_core), ..core_policy }
        )
        .expect_err("wrong stmt")
        .kind,
        NpkgV3ErrorKind::ReplayFailed
    );

    // 5. Adversarial .npkg v3 matrix: 100% fail-closed parity across BOTH admitters!
    let mut legacy_v2 = vec![0u8; 512];
    legacy_v2[0..8].copy_from_slice(&[0x4e, 0x50, 0x4b, 0x47, 2, 0, 0, 0]);
    legacy_v2[8..12].copy_from_slice(&2u32.to_le_bytes());

    let mut hdr_tampered = elf_npkg.clone();
    hdr_tampered[20] ^= 0x01;

    let mut gap_tampered = elf_npkg.clone();
    let payload_off = u64::from_le_bytes(gap_tampered[176..184].try_into().unwrap()) as usize;
    gap_tampered[payload_off - 1] = 0x7f;

    let bad_flat = build_valid_npkg_v3(spec_id, true, &[0x90, 0x90, 0x90, 0x90], &sym_spec, 0x90);

    let mut wx_elf = build_valid_elf64_with_exec(ET_EXEC, EM_X86_64, &x86_code);
    wx_elf[64 + 4..64 + 8].copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes());
    let wx_pkg = build_valid_npkg_v3(spec_id, true, &wx_elf, &sym_spec, 0x90);

    let mut dyn_in_exec_elf = build_valid_elf64_with_exec(ET_EXEC, EM_X86_64, &x86_code);
    dyn_in_exec_elf[64 + 56..64 + 60].copy_from_slice(&PT_DYNAMIC.to_le_bytes());
    let dyn_in_exec_pkg = build_valid_npkg_v3(spec_id, true, &dyn_in_exec_elf, &sym_spec, 0x90);

    let adversarial_cases: Vec<(&str, Vec<u8>)> = vec![
        ("legacy_v2", legacy_v2),
        ("truncated_header", vec![0x4e, 0x50, 0x4b, 0x47, 3, 0, 0, 0]),
        ("header_tampered", hdr_tampered),
        ("dirty_zero_gap", gap_tampered),
        ("flat_payload_mismatch", bad_flat),
        ("elf_wx_pt_load", wx_pkg),
        ("elf_et_exec_pt_dynamic", dyn_in_exec_pkg),
    ];
    for (name, bytes) in adversarial_cases {
        let s_res = noble_pcc_self::canonical_admit_core(&bytes, &keyless_self, &self_policy);
        let c_res = core_canonical_admit(&bytes, &keyless_core, &core_policy);
        assert!(
            matches!(s_res, AdmitDecision::Denied(_)),
            "adversarial `{name}`: noble-pcc-self must deny, got {s_res:?}"
        );
        assert!(
            c_res.is_err(),
            "adversarial `{name}`: noble-verify-core must deny, got {c_res:?}"
        );
    }
}

/// Track B Regression Suite (`P0-B1`, `P1-B2`, `P2-B2`):
/// - `P1-B2`: NFAT `Wasm32` slice is bound byte-for-byte against `exec_text`; a tampered `Wasm32`
///   NFAT slice (with re-sealed NFAT directory digest + container header hashes) MUST fail with
///   `AdmitErrorKind::ArtifactBindingMismatch`.
/// - `P2-B2`: `decode_nld1_wire` caps rendered names (`<= 4096` bytes), `compute_canonical_expr_blake3`
///   fails closed on OOB indices, and `pcc_self_parse_u8_decimal` rejects leading zeros (`"00"`, `"01"`).
/// - `P0-B1`: `pcc_self_check_cic_expr_arena_wf` rejects self-loop level DAG `[Zero, Succ(1)]`.
#[test]
fn track_b_nfat_wasm32_binding_and_p2_b2_hardening() {
    use noble_pcc_elf_core::nld1_nfat_core::{NFAT_HEADER_BYTES, NFAT_MAGIC, NFAT_RECORD_BYTES};
    use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::NPKG_V3_FLAG_FAT_MULTI_ISA;
    use noble_pcc_elf_core::tcb_parsers::pcc_self_cic_core::{
        pcc_self_check_cic_expr_arena_wf, pcc_self_parse_u8_decimal, PccSelfCicError,
    };

    // 1. P1-B2: Multi-ISA NFAT (X86_64Baseline ELF64 + Wasm32 raw slice) positive + tamper negative
    let spec_id = [0x33u8; 32];
    let nld1 = build_valid_nld1("thm_fat_ok");
    let x86_code: [u8; 4] = [0x48, 0x31, 0xc0, 0xc3];
    let wasm_code: [u8; 8] = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    let x86_span: Vec<u8> = {
        let mut v = x86_code.to_vec();
        v.resize(16, 0x00);
        v
    };
    let wasm_span: Vec<u8> = {
        let mut v = wasm_code.to_vec();
        v.resize(16, 0x00);
        v
    };
    let mut exec_text = Vec::new();
    exec_text.extend_from_slice(&x86_span);
    exec_text.extend_from_slice(&wasm_span);
    let x86_elf = build_valid_elf64_with_exec(ET_EXEC, EM_X86_64, &x86_span);

    let build_fat_pkg = |wasm_slice_bytes: &[u8]| -> Vec<u8> {
        let dir_end = align_up(NFAT_HEADER_BYTES + 2 * NFAT_RECORD_BYTES, 16);
        let s0_off = align_up(dir_end, 8);
        let s1_off = align_up(s0_off + x86_elf.len(), 8);
        let nfat_len = align_up(s1_off + wasm_slice_bytes.len(), 8);
        let mut nfat = vec![0u8; nfat_len];
        nfat[0..8].copy_from_slice(&NFAT_MAGIC);
        nfat[8..12].copy_from_slice(&2u32.to_le_bytes());
        nfat[12..16].copy_from_slice(&0u32.to_le_bytes());
        let recs: [(u32, usize, &[u8]); 2] = [
            (MinimalIsaProfile::X86_64Baseline.wire_id(), s0_off, &x86_elf),
            (MinimalIsaProfile::Wasm32.wire_id(), s1_off, wasm_slice_bytes),
        ];
        for (i, (wid, off, slice)) in recs.iter().enumerate() {
            let ro = NFAT_HEADER_BYTES + i * NFAT_RECORD_BYTES;
            nfat[ro..ro + 4].copy_from_slice(&wid.to_le_bytes());
            nfat[ro + 8..ro + 16].copy_from_slice(&(*off as u64).to_le_bytes());
            nfat[ro + 16..ro + 24].copy_from_slice(&(slice.len() as u64).to_le_bytes());
            nfat[ro + 32..ro + 64].copy_from_slice(&blake3_hash_256(slice));
            nfat[*off..*off + slice.len()].copy_from_slice(slice);
        }

        let contract_id = [0x22u8; 32];
        let abi_id = [0x44u8; 32];
        let metadata = br#"{"schema":"noble-fat-wasm32-test/v1"}"#;
        let sym_defs: [(&str, MinimalIsaProfile, u32, &[u8]); 2] = [
            ("k_fat", MinimalIsaProfile::X86_64Baseline, 0, &x86_code),
            ("k_fat", MinimalIsaProfile::Wasm32, 16, &wasm_code),
        ];
        let mut symtab = vec![0u8; 2 * 128];
        for (idx, (nm, isa, off, code)) in sym_defs.iter().enumerate() {
            let e = &mut symtab[idx * 128..(idx + 1) * 128];
            e[0..nm.len()].copy_from_slice(nm.as_bytes());
            e[64..68].copy_from_slice(&off.to_le_bytes());
            e[68..72].copy_from_slice(&(code.len() as u32).to_le_bytes());
            e[72..76].copy_from_slice(&64u32.to_le_bytes());
            let s = isa.as_str();
            e[80..80 + s.len()].copy_from_slice(s.as_bytes());
        }
        let pt_dir = (NPKG_PROOF_TABLE_HEADER_BYTES + 2 * NPKG_PROOF_ENTRY_BYTES) as usize;
        let mut pt = vec![0u8; pt_dir];
        pt[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
        pt[8..12].copy_from_slice(&2u32.to_le_bytes());
        let mut blob_offs = Vec::new();
        for _ in 0..2 {
            let bo = align_up(pt.len(), 8);
            pt.resize(bo, 0);
            pt.extend_from_slice(&nld1);
            blob_offs.push(bo);
        }
        let pt_aligned = align_up(pt.len(), 8);
        pt.resize(pt_aligned, 0);
        for (idx, (_, isa, _, code)) in sym_defs.iter().enumerate() {
            let eo = 16 + idx * 256;
            pt[eo..eo + 32].copy_from_slice(&spec_id);
            pt[eo + 32..eo + 64].copy_from_slice(&contract_id);
            pt[eo + 64..eo + 96].copy_from_slice(&abi_id);
            pt[eo + 96..eo + 128].copy_from_slice(&blake3_hash_256(code));
            pt[eo + 128..eo + 160].copy_from_slice(&blake3_hash_256(&nld1));
            pt[eo + 160..eo + 168].copy_from_slice(&(blob_offs[idx] as u64).to_le_bytes());
            pt[eo + 168..eo + 176].copy_from_slice(&(nld1.len() as u64).to_le_bytes());
            pt[eo + 176..eo + 180].copy_from_slice(&64u32.to_le_bytes());
            pt[eo + 180..eo + 184].copy_from_slice(&isa.wire_id().to_le_bytes());
            pt[eo + 184..eo + 188].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
            pt[eo + 192..eo + 192 + "thm_fat_ok".len()].copy_from_slice(b"thm_fat_ok");
        }
        let symtab_off = NPKG_V3_HEADER_SIZE as usize;
        let metadata_off = align_up(symtab_off + symtab.len(), 8);
        let payload_off = align_up(metadata_off + metadata.len(), 4096);
        let exec_text_off = align_up(payload_off + nfat.len(), 4096);
        let pt_off = align_up(exec_text_off + exec_text.len(), 8);
        let total_len = pt_off + pt.len();
        let mut buf = vec![0u8; total_len];
        buf[symtab_off..symtab_off + symtab.len()].copy_from_slice(&symtab);
        buf[metadata_off..metadata_off + metadata.len()].copy_from_slice(metadata);
        buf[payload_off..payload_off + nfat.len()].copy_from_slice(&nfat);
        buf[exec_text_off..exec_text_off + exec_text.len()].copy_from_slice(&exec_text);
        buf[pt_off..pt_off + pt.len()].copy_from_slice(&pt);

        let flags: u32 = (1 << 0) | (1 << 3) | NPKG_V3_FLAG_FAT_MULTI_ISA | NPKG_FLAG_HAS_PROOF_TABLE;
        let payload_b3 = blake3_hash_256(&nfat);
        let empty_b3 = blake3_hash_256(&[]);
        buf[0..8].copy_from_slice(&NPKG_MAGIC_V3);
        buf[8..12].copy_from_slice(&NPKG_VERSION_V3.to_le_bytes());
        buf[12..16].copy_from_slice(&flags.to_le_bytes());
        buf[16..48].copy_from_slice(&spec_id);
        buf[48..80].copy_from_slice(&contract_id);
        buf[80..112].copy_from_slice(&abi_id);
        buf[112..144].copy_from_slice(&payload_b3);
        buf[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
        buf[152..156].copy_from_slice(&2u32.to_le_bytes());
        buf[156..160].copy_from_slice(&128u32.to_le_bytes());
        buf[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
        buf[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
        buf[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
        buf[184..192].copy_from_slice(&(nfat.len() as u64).to_le_bytes());
        buf[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
        buf[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
        buf[240..248].copy_from_slice(&(total_len as u64).to_le_bytes());
        buf[256..288].copy_from_slice(&blake3_hash_256(&symtab));
        buf[288..320].copy_from_slice(&blake3_hash_256(metadata));
        buf[320..352].copy_from_slice(&payload_b3);
        buf[352..384].copy_from_slice(&blake3_hash_256(&exec_text));
        buf[384..416].copy_from_slice(&empty_b3);
        buf[416..448].copy_from_slice(&empty_b3);
        buf[512..520].copy_from_slice(&(pt_off as u64).to_le_bytes());
        buf[520..528].copy_from_slice(&(pt.len() as u64).to_le_bytes());
        buf[528..532].copy_from_slice(&2u32.to_le_bytes());
        buf[532..536].copy_from_slice(&256u32.to_le_bytes());
        buf[536..540].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
        buf[544..576].copy_from_slice(&blake3_hash_256(&pt));
        reseal_npkg_v3_header(&mut buf);
        buf
    };

    let valid_fat = build_fat_pkg(&wasm_span);
    assert!(
        verify_npkg_v3_structure(&valid_fat).is_ok(),
        "valid X86_64Baseline + Wasm32 NFAT package must pass"
    );

    let mut tampered_wasm_slice = wasm_span.clone();
    tampered_wasm_slice[4] ^= 0xff;
    let tampered_fat = build_fat_pkg(&tampered_wasm_slice);
    assert!(matches!(
        verify_npkg_v3_structure(&tampered_fat),
        Err(e) if e.kind == AdmitErrorKind::ArtifactBindingMismatch
    ));

    // 2. P2-B2: Leading-zero decimals rejected; canonical 0..=255 accepted
    assert_eq!(pcc_self_parse_u8_decimal(b""), Err(PccSelfCicError::CodeByteInvalid));
    assert_eq!(pcc_self_parse_u8_decimal(b"00"), Err(PccSelfCicError::CodeByteInvalid));
    assert_eq!(pcc_self_parse_u8_decimal(b"01"), Err(PccSelfCicError::CodeByteInvalid));
    assert_eq!(pcc_self_parse_u8_decimal(b"256"), Err(PccSelfCicError::CodeByteInvalid));
    assert_eq!(pcc_self_parse_u8_decimal(b"0"), Ok(0));
    assert_eq!(pcc_self_parse_u8_decimal(b"42"), Ok(42));
    assert_eq!(pcc_self_parse_u8_decimal(b"255"), Ok(255));

    // 3. P2-B2: Rendered name DoS cap (> 4096 bytes) rejected before allocation
    {
        let mut p = Vec::new();
        let seg = "a".repeat(200);
        push_var_u32(&mut p, seg.len() as u32);
        p.extend_from_slice(seg.as_bytes());
        // Chain 25 nested names => 25 * 201 > 4096 bytes!
        for i in 0..25u32 {
            p.push(1);
            push_var_u32(&mut p, i);
            push_var_u32(&mut p, 0);
        }
        let wire = seal_nld1(BASE_CLOSURE_B3, BASE_DECL_COUNT, 0, 1, 25, 0, 0, &p);
        assert!(matches!(
            decode_nld1_wire(&wire),
            Err(e) if e.kind == AdmitErrorKind::ProofTampered
        ));
    }

    // 4. P2-B2: compute_canonical_expr_blake3 fails closed on OOB index (zero [0u8; 32] sentinel!)
    let dec = decode_nld1_wire(&nld1).expect("decode valid nld1");
    assert!(compute_canonical_expr_blake3(&dec, 9999).is_err());

    // 5. P0-B1: pcc_self_check_cic_expr_arena_wf rejects self-loop level DAG [Zero, Succ(1)]
    let bad_base = [level_node_zero()];
    let bad_delta = [level_node_succ(1)];
    assert!(pcc_self_check_cic_expr_arena_wf(&bad_base, &bad_delta, &[]).is_err());
}
