use std::collections::BTreeMap;

use noble_pcc_elf_core::blake3_core::{
    blake3_hash_256, blake3_hash_domain_nul_payload, Blake3CoreHasher,
};
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_EXEC,
    EV_CURRENT, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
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
use noble_pcc_elf_core::ouroboros_binding_core::{
    verify_genesis_delta_code_binding, verify_ouroboros_four_way_fixedpoint,
    verify_ouroboros_step_refinement, OuroborosBindingError,
};
use noble_pcc_elf_core::pqc_lms_core::{
    lmots_chain_step, lmots_derive_kc, lmots_q_with_cksm, lms_internal_hash, lms_leaf_hash,
    lms_max_leaves, shake256_32, CoreLmsTreeHeight, D_MESG, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_SHAKE_M32_H5,
};

use noble_pcc_self::auth::{
    canonical_v3_signing_message, is_dev_ci_pubkey_wire, DEV_CI_LMS_PUBKEY_BLAKE3,
};
use noble_pcc_self::nld1_cic::{
    compute_canonical_expr_blake3, decode_nld1_wire, derive_genesis_meaning_closure_blake3,
    extract_genesis_code_binding,
};
use noble_pcc_self::npkg_v3::verify_npkg_v3_structure;
use noble_pcc_self::types::{
    AdmitAuth, AdmitDecision, AdmitErrorKind, AdmitPolicy, ExpectedStatement, GenesisCodeBinding,
    MinimalBaseCheckpoint, MinimalIsaProfile, E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_CODE_NOT_REFERENCED,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH, E_NPKG_V3_UNAUTHENTICATED, E_NPKG_V3_UNBOUND_STATEMENT,
    E_RELEASE_DEV_KEY_FORBIDDEN, E_SECONDARY_CONTAINER_FORBIDDEN,
};
use noble_pcc_self::{canonical_admit_code_bound_genesis, canonical_admit_core};

const GENESIS_BASE_CLOSURE: [u8; 32] = [0x77u8; 32];
const GENESIS_BASE_DECL_COUNT: u32 = 15;

fn default_limits() -> DriverLimits {
    DriverLimits {
        max_steps: 100_000,
        max_depth: 512,
        max_expr_nodes: 65_536,
        max_decls: 4_096,
    }
}

/// Lean-4.35-shaped base checkpoint with `Nat`, `UInt8`, `List`, `List.nil`, `List.cons`,
/// `OfNatUInt8`, `UInt8.instOfNat`, `OfNat.ofNat`, `Refines`, `TrivialTrue`,
/// `prove_refines : ∀ (xs : List UInt8), Refines xs`, `prove_trivial : ∀ (xs : List UInt8), TrivialTrue xs`,
/// plus `P : Prop`, `f : P -> P`, `p : P` (for unreferenced decoy theorem tests).
fn genesis_base_checkpoint() -> MinimalBaseCheckpoint {
    let base_levels = vec![
        level_node_zero(),  // 0: Prop
        level_node_succ(0), // 1: Type 0
        level_node_succ(1), // 2: Type 1
    ];
    let mut e = Vec::<CicExprNode>::new();
    let push = |v: &mut Vec<CicExprNode>, n: CicExprNode| -> u32 {
        let id = v.len() as u32;
        v.push(n);
        id
    };
    let prop = push(&mut e, CicExprNode { kind: CicExprKind::Sort, a: 0, b: 1, c: 0 }); // 0
    let type0 = push(&mut e, CicExprNode { kind: CicExprKind::Sort, a: 1, b: 2, c: 0 }); // 1
    let type1 = push(&mut e, CicExprNode { kind: CicExprKind::Sort, a: 2, b: 2, c: 0 }); // 2
    let nat_e = push(&mut e, CicExprNode { kind: CicExprKind::Const, a: 1, b: 0, c: type0 }); // 3
    let u8_e = push(&mut e, CicExprNode { kind: CicExprKind::Const, a: 2, b: 0, c: type0 }); // 4
    let ty_to_ty = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: type0, b: type0, c: type1 }); // 5
    let list_c = push(&mut e, CicExprNode { kind: CicExprKind::Const, a: 3, b: 0, c: ty_to_ty }); // 6
    let list_u8 = push(&mut e, CicExprNode { kind: CicExprKind::App, a: list_c, b: u8_e, c: type0 }); // 7
    let nil_ty = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: type0, b: list_u8, c: type1 }); // 8
    let l8_to_l8 = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: list_u8, b: list_u8, c: type0 }); // 9
    let u8_to_l8_to_l8 = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: u8_e, b: l8_to_l8, c: type0 }); // 10
    let cons_ty = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: type0, b: u8_to_l8_to_l8, c: type1 }); // 11
    let ofnat_u8_e = push(&mut e, CicExprNode { kind: CicExprKind::Const, a: 6, b: 0, c: type0 }); // 12
    let inst_ty = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: nat_e, b: ofnat_u8_e, c: type0 }); // 13
    let ofnat_to_u8 = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: ofnat_u8_e, b: u8_e, c: type0 }); // 14
    let nat_to_ofnat_to_u8 = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: nat_e, b: ofnat_to_u8, c: type0 }); // 15
    let ofnat_ty = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: type0, b: nat_to_ofnat_to_u8, c: type1 }); // 16
    let l8_to_prop = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: list_u8, b: prop, c: type0 }); // 17
    let refines_c = push(&mut e, CicExprNode { kind: CicExprKind::Const, a: 9, b: 0, c: l8_to_prop }); // 18
    let trivial_c = push(&mut e, CicExprNode { kind: CicExprKind::Const, a: 10, b: 0, c: l8_to_prop }); // 19
    let bv0 = push(&mut e, CicExprNode { kind: CicExprKind::BVar, a: 0, b: 0, c: 0 }); // 20
    let refines_bv0 = push(&mut e, CicExprNode { kind: CicExprKind::App, a: refines_c, b: bv0, c: prop }); // 21
    let prove_refines_ty = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: list_u8, b: refines_bv0, c: prop }); // 22
    let trivial_bv0 = push(&mut e, CicExprNode { kind: CicExprKind::App, a: trivial_c, b: bv0, c: prop }); // 23
    let prove_trivial_ty = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: list_u8, b: trivial_bv0, c: prop }); // 24
    let p_prop_e = push(&mut e, CicExprNode { kind: CicExprKind::Const, a: 13, b: 0, c: prop }); // 25
    let p_to_p = push(&mut e, CicExprNode { kind: CicExprKind::ForallE, a: p_prop_e, b: p_prop_e, c: prop }); // 26

    let mk = |name: u32, ty: u32| CicDeclEntry {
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

    // Chronological newest-first:
    let base_env = vec![
        mk(15, p_prop_e),         // p : P
        mk(14, p_to_p),           // f : P -> P
        mk(13, prop),             // P : Prop
        mk(12, prove_trivial_ty), // prove_trivial : ∀ xs, TrivialTrue xs
        mk(11, prove_refines_ty), // prove_refines : ∀ xs, Refines xs
        mk(10, l8_to_prop),       // TrivialTrue : List UInt8 -> Prop
        mk(9, l8_to_prop),        // Refines : List UInt8 -> Prop
        mk(8, ofnat_ty),          // OfNat.ofNat
        mk(7, inst_ty),           // UInt8.instOfNat
        mk(6, type0),             // OfNatUInt8
        mk(5, cons_ty),           // List.cons
        mk(4, nil_ty),            // List.nil
        mk(3, ty_to_ty),          // List
        mk(2, type0),             // UInt8
        mk(1, type0),             // Nat
    ];

    let mut base_decl_names = BTreeMap::new();
    for (nm, id) in [
        ("Nat", 1),
        ("UInt8", 2),
        ("List", 3),
        ("List.nil", 4),
        ("List.cons", 5),
        ("OfNatUInt8", 6),
        ("UInt8.instOfNat", 7),
        ("OfNat.ofNat", 8),
        ("Refines", 9),
        ("TrivialTrue", 10),
        ("prove_refines", 11),
        ("prove_trivial", 12),
        ("P", 13),
        ("f", 14),
        ("p", 15),
    ] {
        base_decl_names.insert(nm.to_string(), id);
    }

    MinimalBaseCheckpoint {
        base_closure_blake3: GENESIS_BASE_CLOSURE,
        base_decl_count: GENESIS_BASE_DECL_COUNT,
        base_permitted_axiom_mask: 0,
        base_levels,
        base_exprs: e,
        base_env,
        base_decl_names,
        env_cfg: CicEnvConfig {
            nat_name: 1,
            nat_const_expr: nat_e,
            nat_pinned: true,
            string_name: 200,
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

struct Nld1Builder {
    strings: Vec<String>,
    str_idx: BTreeMap<String, u32>,
    names: Vec<(u32, u32)>, // (parent, str_idx)
    name_idx: BTreeMap<String, u32>,
    exprs: Vec<Vec<u8>>,
    decls: Vec<Vec<u8>>,
}

impl Nld1Builder {
    fn new() -> Self {
        Self {
            strings: Vec::new(),
            str_idx: BTreeMap::new(),
            names: Vec::new(),
            name_idx: BTreeMap::new(),
            exprs: Vec::new(),
            decls: Vec::new(),
        }
    }
    fn intern_str(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.str_idx.get(s) {
            return id;
        }
        let id = self.strings.len() as u32;
        self.strings.push(s.to_string());
        self.str_idx.insert(s.to_string(), id);
        id
    }
    fn intern_name(&mut self, dotted: &str) -> u32 {
        if let Some(&id) = self.name_idx.get(dotted) {
            return id;
        }
        let mut parent = 0u32;
        let mut prefix = String::new();
        for (i, seg) in dotted.split('.').enumerate() {
            if i > 0 {
                prefix.push('.');
            }
            prefix.push_str(seg);
            if let Some(&id) = self.name_idx.get(&prefix) {
                parent = id;
                continue;
            }
            let si = self.intern_str(seg);
            self.names.push((parent, si));
            let id = self.names.len() as u32;
            self.name_idx.insert(prefix.clone(), id);
            parent = id;
        }
        parent
    }
    fn expr_bvar(&mut self, v: u32) -> u32 {
        let mut b = vec![0u8];
        push_var_u32(&mut b, v);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }
    fn expr_sort(&mut self, lvl: u32) -> u32 {
        let mut b = vec![1u8];
        push_var_u32(&mut b, lvl);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }
    fn expr_const(&mut self, name: &str, us: &[u32]) -> u32 {
        let nid = self.intern_name(name);
        let mut b = vec![2u8];
        push_var_u32(&mut b, nid);
        push_var_u32(&mut b, us.len() as u32);
        for &u in us {
            push_var_u32(&mut b, u);
        }
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }
    fn expr_app(&mut self, f: u32, a: u32) -> u32 {
        let mut b = vec![3u8];
        push_var_u32(&mut b, f);
        push_var_u32(&mut b, a);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }
    fn expr_forall(&mut self, ty: u32, body: u32) -> u32 {
        let mut b = vec![5u8];
        push_var_u32(&mut b, 0); // anon binder
        b.push(0); // default binder info
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, body);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }
    fn expr_let(&mut self, ty: u32, val: u32, body: u32) -> u32 {
        let mut b = vec![6u8];
        push_var_u32(&mut b, 0);
        b.push(0); // nondep = false
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, val);
        push_var_u32(&mut b, body);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }
    fn expr_nat_lit(&mut self, n: u8) -> u32 {
        let si = self.intern_str(&n.to_string());
        let mut b = vec![7u8];
        push_var_u32(&mut b, si);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }
    fn expr_u8_byte(&mut self, byte: u8) -> u32 {
        let ofnat = self.expr_const("OfNat.ofNat", &[]);
        let u8c = self.expr_const("UInt8", &[]);
        let lit = self.expr_nat_lit(byte);
        let inst_fn = self.expr_const("UInt8.instOfNat", &[]);
        let inst = self.expr_app(inst_fn, lit);
        let a1 = self.expr_app(ofnat, u8c);
        let a2 = self.expr_app(a1, lit);
        self.expr_app(a2, inst)
    }
    fn expr_list_u8_type(&mut self) -> u32 {
        let list = self.expr_const("List", &[]);
        let u8c = self.expr_const("UInt8", &[]);
        self.expr_app(list, u8c)
    }
    fn expr_list_u8_literal(&mut self, bytes: &[u8]) -> u32 {
        let u8c = self.expr_const("UInt8", &[]);
        let nil_c = self.expr_const("List.nil", &[]);
        let mut acc = self.expr_app(nil_c, u8c);
        for &byte in bytes.iter().rev() {
            let cons_c = self.expr_const("List.cons", &[]);
            let b_e = self.expr_u8_byte(byte);
            let a1 = self.expr_app(cons_c, u8c);
            let a2 = self.expr_app(a1, b_e);
            acc = self.expr_app(a2, acc);
        }
        acc
    }
    fn add_def(&mut self, name: &str, ty: u32, val: u32) {
        let nid = self.intern_name(name);
        let mut d = vec![1u8]; // Def
        push_var_u32(&mut d, nid);
        push_var_u32(&mut d, 0); // level_params
        push_var_u32(&mut d, ty);
        push_var_u32(&mut d, val);
        d.push(1); // Abbrev hint
        self.decls.push(d);
    }
    fn add_thm(&mut self, name: &str, ty: u32, val: u32) {
        let nid = self.intern_name(name);
        let mut d = vec![2u8]; // Thm
        push_var_u32(&mut d, nid);
        push_var_u32(&mut d, 0);
        push_var_u32(&mut d, ty);
        push_var_u32(&mut d, val);
        self.decls.push(d);
    }
    fn seal(&self) -> Vec<u8> {
        let mut p = Vec::new();
        for s in &self.strings {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        for &(parent, si) in &self.names {
            p.push(1);
            push_var_u32(&mut p, parent);
            push_var_u32(&mut p, si);
        }
        for ex in &self.exprs {
            p.extend_from_slice(ex);
        }
        for d in &self.decls {
            p.extend_from_slice(d);
        }
        let mut wire = Vec::with_capacity(96 + p.len());
        wire.extend_from_slice(b"NLD1");
        wire.extend_from_slice(&1u16.to_le_bytes());
        wire.extend_from_slice(&0u16.to_le_bytes());
        wire.extend_from_slice(&GENESIS_BASE_CLOSURE);
        wire.extend_from_slice(&GENESIS_BASE_DECL_COUNT.to_le_bytes());
        wire.extend_from_slice(&(self.decls.len() as u32).to_le_bytes());
        wire.extend_from_slice(&(self.strings.len() as u32).to_le_bytes());
        wire.extend_from_slice(&(self.names.len() as u32).to_le_bytes());
        wire.extend_from_slice(&0u32.to_le_bytes()); // levels
        wire.extend_from_slice(&(self.exprs.len() as u32).to_le_bytes());
        wire.extend_from_slice(&[0u8; 32]);
        wire.extend_from_slice(&p);

        let mut h = Blake3CoreHasher::new();
        h.update(b"noble-lean-delta-export/v1");
        h.update(&[0u8]);
        h.update(&wire[..64]);
        h.update(&wire[96..]);
        let digest = h.finalize();
        wire[64..96].copy_from_slice(&digest);
        wire
    }
}

/// Builds a genuine code-bound NLD1 delta:
/// - `def <code_def_name> : List UInt8 := <bytes>`
/// - `def meaning_pred : List UInt8 -> Prop := <pred_base_const>` (`Refines` or `TrivialTrue`)
/// - `thm <thm_name> : meaning_pred <code_def_name> := <proof_base_const> <code_def_name>`
/// Returns `(nld1_wire, expected_stmt)`.
fn build_code_bound_nld1(
    code_def_name: &str,
    bytes: &[u8],
    pred_base_const: &str,
    proof_base_const: &str,
    thm_name: &str,
) -> (Vec<u8>, ExpectedStatement) {
    let mut b = Nld1Builder::new();
    let list_u8_ty = b.expr_list_u8_type();
    let code_val = b.expr_list_u8_literal(bytes);
    b.add_def(code_def_name, list_u8_ty, code_val);

    let prop = b.expr_sort(0);
    let pred_ty = b.expr_forall(list_u8_ty, prop);
    let pred_val = b.expr_const(pred_base_const, &[]);
    b.add_def("meaning_pred", pred_ty, pred_val);

    let mp_c = b.expr_const("meaning_pred", &[]);
    let code_c = b.expr_const(code_def_name, &[]);
    let stmt_ty = b.expr_app(mp_c, code_c);
    let proof_fn = b.expr_const(proof_base_const, &[]);
    let proof_val = b.expr_app(proof_fn, code_c);
    b.add_thm(thm_name, stmt_ty, proof_val);

    let wire = b.seal();
    let dec = decode_nld1_wire(&wire).expect("decode valid code-bound nld1");
    let stmt = ExpectedStatement::from_canonical_blake3(
        compute_canonical_expr_blake3(&dec, stmt_ty).expect("canonical stmt hash"),
    );
    (wire, stmt)
}

/// Builds an unreferenced decoy NLD1 delta: ships exact `code_def_name` bytes,
/// PLUS a theorem `thm <thm_name> : P := f p` whose statement NEVER mentions `code_def_name`!
fn build_decoy_unreferenced_nld1(code_def_name: &str, bytes: &[u8], thm_name: &str) -> (Vec<u8>, ExpectedStatement) {
    let mut b = Nld1Builder::new();
    let list_u8_ty = b.expr_list_u8_type();
    let code_val = b.expr_list_u8_literal(bytes);
    b.add_def(code_def_name, list_u8_ty, code_val);

    let p_ty = b.expr_const("P", &[]);
    let f_c = b.expr_const("f", &[]);
    let p_c = b.expr_const("p", &[]);
    let fp = b.expr_app(f_c, p_c);
    b.add_thm(thm_name, p_ty, fp);

    let wire = b.seal();
    let dec = decode_nld1_wire(&wire).expect("decode decoy nld1");
    let stmt = ExpectedStatement::from_canonical_blake3(
        compute_canonical_expr_blake3(&dec, p_ty).expect("canonical decoy hash"),
    );
    (wire, stmt)
}

fn align_up(v: usize, a: usize) -> usize {
    (v + a - 1) & !(a - 1)
}

fn build_elf64_exec(exec_text: &[u8]) -> Vec<u8> {
    let p_off: usize = 0x1000;
    let mut elf = vec![0u8; p_off + exec_text.len()];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
    let entry: u64 = 0x2000;
    elf[24..32].copy_from_slice(&entry.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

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

    let p1 = 64 + 56;
    elf[p1..p1 + 4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());

    elf[p_off..p_off + exec_text.len()].copy_from_slice(exec_text);
    elf
}

fn build_single_sym_npkg_v3(
    spec_id: [u8; 32],
    sym_name: &str,
    code: &[u8],
    target_root: &str,
    nld1: &[u8],
) -> Vec<u8> {
    let contract_id = [0x22u8; 32];
    let abi_id = [0x33u8; 32];
    let metadata = br#"{"schema":"noble-genesis-e2e/v1"}"#;
    let isa = MinimalIsaProfile::X86_64Baseline;
    let stack_bound: u32 = 64;

    let mut exec_text = code.to_vec();
    let padded = align_up(exec_text.len().max(16), 16);
    exec_text.resize(padded, 0x90);
    let elf = build_elf64_exec(&exec_text);

    let mut symtab = vec![0u8; 128];
    symtab[0..sym_name.len()].copy_from_slice(sym_name.as_bytes());
    symtab[64..68].copy_from_slice(&0u32.to_le_bytes());
    symtab[68..72].copy_from_slice(&(code.len() as u32).to_le_bytes());
    symtab[72..76].copy_from_slice(&stack_bound.to_le_bytes());
    let isa_s = isa.as_str();
    symtab[80..80 + isa_s.len()].copy_from_slice(isa_s.as_bytes());

    let dir_end = (NPKG_PROOF_TABLE_HEADER_BYTES + NPKG_PROOF_ENTRY_BYTES) as usize;
    let mut proof_table = vec![0u8; dir_end];
    proof_table[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
    proof_table[8..12].copy_from_slice(&1u32.to_le_bytes());
    let blob_off = align_up(proof_table.len(), 8);
    proof_table.resize(blob_off, 0u8);
    proof_table.extend_from_slice(nld1);
    let pt_aligned = align_up(proof_table.len(), 8);
    proof_table.resize(pt_aligned, 0u8);

    let art_b3 = blake3_hash_256(code);
    let nld1_b3 = blake3_hash_256(nld1);
    let eoff = 16;
    proof_table[eoff..eoff + 32].copy_from_slice(&spec_id);
    proof_table[eoff + 32..eoff + 64].copy_from_slice(&contract_id);
    proof_table[eoff + 64..eoff + 96].copy_from_slice(&abi_id);
    proof_table[eoff + 96..eoff + 128].copy_from_slice(&art_b3);
    proof_table[eoff + 128..eoff + 160].copy_from_slice(&nld1_b3);
    proof_table[eoff + 160..eoff + 168].copy_from_slice(&(blob_off as u64).to_le_bytes());
    proof_table[eoff + 168..eoff + 176].copy_from_slice(&(nld1.len() as u64).to_le_bytes());
    proof_table[eoff + 176..eoff + 180].copy_from_slice(&stack_bound.to_le_bytes());
    proof_table[eoff + 180..eoff + 184].copy_from_slice(&isa.wire_id().to_le_bytes());
    proof_table[eoff + 184..eoff + 188].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
    proof_table[eoff + 192..eoff + 192 + target_root.len()].copy_from_slice(target_root.as_bytes());

    let symtab_off = NPKG_V3_HEADER_SIZE as usize;
    let metadata_off = align_up(symtab_off + symtab.len(), 8);
    let payload_off = align_up(metadata_off + metadata.len(), 4096);
    let exec_text_off = align_up(payload_off + elf.len(), 4096);
    let proof_table_off = align_up(exec_text_off + exec_text.len(), 8);
    let total_len = proof_table_off + proof_table.len();

    let mut buf = vec![0u8; total_len];
    buf[symtab_off..symtab_off + symtab.len()].copy_from_slice(&symtab);
    buf[metadata_off..metadata_off + metadata.len()].copy_from_slice(metadata);
    buf[payload_off..payload_off + elf.len()].copy_from_slice(&elf);
    buf[exec_text_off..exec_text_off + exec_text.len()].copy_from_slice(&exec_text);
    buf[proof_table_off..proof_table_off + proof_table.len()].copy_from_slice(&proof_table);

    let flags: u32 = (1 << 0) | (1 << 3) | NPKG_FLAG_HAS_PROOF_TABLE;
    let payload_b3 = blake3_hash_256(&elf);
    let empty_b3 = blake3_hash_256(&[]);

    buf[0..8].copy_from_slice(&NPKG_MAGIC_V3);
    buf[8..12].copy_from_slice(&NPKG_VERSION_V3.to_le_bytes());
    buf[12..16].copy_from_slice(&flags.to_le_bytes());
    buf[16..48].copy_from_slice(&spec_id);
    buf[48..80].copy_from_slice(&contract_id);
    buf[80..112].copy_from_slice(&abi_id);
    buf[112..144].copy_from_slice(&payload_b3);
    buf[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    buf[152..156].copy_from_slice(&1u32.to_le_bytes());
    buf[156..160].copy_from_slice(&128u32.to_le_bytes());
    buf[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    buf[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    buf[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    buf[184..192].copy_from_slice(&(elf.len() as u64).to_le_bytes());
    buf[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    buf[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    buf[240..248].copy_from_slice(&(total_len as u64).to_le_bytes());
    buf[256..288].copy_from_slice(&blake3_hash_256(&symtab));
    buf[288..320].copy_from_slice(&blake3_hash_256(metadata));
    buf[320..352].copy_from_slice(&payload_b3);
    buf[352..384].copy_from_slice(&blake3_hash_256(&exec_text));
    buf[384..416].copy_from_slice(&empty_b3);
    buf[416..448].copy_from_slice(&empty_b3);

    buf[512..520].copy_from_slice(&(proof_table_off as u64).to_le_bytes());
    buf[520..528].copy_from_slice(&(proof_table.len() as u64).to_le_bytes());
    buf[528..532].copy_from_slice(&1u32.to_le_bytes());
    buf[532..536].copy_from_slice(&256u32.to_le_bytes());
    buf[536..540].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
    buf[544..576].copy_from_slice(&blake3_hash_256(&proof_table));

    let mut ext = [0u8; 64];
    ext.copy_from_slice(&buf[512..576]);
    let ext_b3 = blake3_hash_domain_nul_payload(b"noble-npkg-v3-ext-hdr/v1", &ext);
    buf[448..480].copy_from_slice(&ext_b3);
    let hdr_b3 = blake3_hash_256(&buf[..480]);
    buf[480..512].copy_from_slice(&hdr_b3);
    buf
}

fn build_h5_lms_key_and_sig(tree_i: [u8; 16], seed: [u8; 32], leaf_q: u32, msg: &[u8]) -> ([u8; 56], Vec<u8>) {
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
            let mut dbuf = [0u8; 52];
            dbuf[0..16].copy_from_slice(&tree_i);
            dbuf[16..20].copy_from_slice(&q.to_be_bytes());
            dbuf[20..52].copy_from_slice(&seed);
            shake256_32(&dbuf)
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

    let q_be = leaf_q.to_be_bytes();
    let c = [0xabu8; 32];
    let mut mbuf = Vec::with_capacity(54 + msg.len());
    mbuf.extend_from_slice(&tree_i);
    mbuf.extend_from_slice(&q_be);
    mbuf.extend_from_slice(&D_MESG);
    mbuf.extend_from_slice(&c);
    mbuf.extend_from_slice(msg);
    let q_hash = shake256_32(&mbuf);
    let q_ck = lmots_q_with_cksm(&q_hash);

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
        for j in 0..q_ck[i] {
            tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
        }
        sig.extend_from_slice(&tmp);
    }
    sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    let mut r = (max_leaves + leaf_q) as usize;
    for _ in 0..5 {
        sig.extend_from_slice(&nodes[r ^ 1]);
        r >>= 1;
    }
    (pk, sig)
}

#[test]
fn genesis_positive_keyless_and_lms_v3_admission() {
    let base = genesis_base_checkpoint();
    let spec_id = [0x11u8; 32];
    let shipped_code = [0x48u8, 0x31, 0xc0, 0xc3]; // xor rax, rax; ret

    // Derive expected meaning closure from a SPEC build with DIFFERENT placeholder bytes [0x90]!
    let (spec_nld1, _) = build_code_bound_nld1("k0_code", &[0x90], "Refines", "prove_refines", "thm_k0_ok");
    let expected_closure =
        derive_genesis_meaning_closure_blake3(&base, &spec_nld1, "thm_k0_ok", "k0_code")
            .expect("derive spec meaning closure");

    // Build implementation NLD1 + .npkg v3 with real shipped bytes
    let (impl_nld1, expected_stmt) =
        build_code_bound_nld1("k0_code", &shipped_code, "Refines", "prove_refines", "thm_k0_ok");
    let npkg = build_single_sym_npkg_v3(spec_id, "k0", &shipped_code, "thm_k0_ok", &impl_nld1);

    let key = ("x86_64-baseline".to_string(), "k0".to_string());
    let mut stmts = BTreeMap::new();
    stmts.insert(key.clone(), expected_stmt);
    let mut bindings = BTreeMap::new();
    bindings.insert(
        key,
        GenesisCodeBinding {
            code_def_name: "k0_code".to_string(),
            expected_meaning_closure_blake3: expected_closure,
        },
    );

    let policy = AdmitPolicy {
        base_checkpoint: &base,
        expected_statements: Some(&stmts),
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };

    // 1. KeylessPinnedSpec Genesis admission (all 3 pins non-zero & matching) -> Ok(GenesisAdmitted)
    let structure = verify_npkg_v3_structure(&npkg).expect("parse v3 envelope");
    let auth_keyless = AdmitAuth::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_exec_text_blake3: structure.signing_inputs.exec_text_blake3,
        expected_artifact_blake3: structure.signing_inputs.artifact_blake3,
    };
    let admitted = canonical_admit_code_bound_genesis(&npkg, &auth_keyless, &policy, &bindings)
        .expect("Genesis code-bound admission must succeed");
    assert_eq!(admitted.spec_id(), &spec_id);
    assert!(admitted.code_bound());
    assert!(admitted.dev_key_rejected());
    assert!(!admitted.is_independent_kernel_verified());
    assert_eq!(admitted.bound_symbols().len(), 1);
    let sym = &admitted.bound_symbols()[0];
    assert_eq!(sym.code_def_name(), "k0_code");
    assert_eq!(sym.code_len(), shipped_code.len());
    assert_eq!(sym.meaning_closure_blake3(), expected_closure);
    assert!(sym.witness().thm_references_code_def());
    assert!(sym.witness().dev_key_rejected());
    assert!(sym.witness().single_container_npkg_v3());

    // 2. Non-dev-CI SP 800-208 LMS v3 Genesis admission -> Ok(GenesisAdmitted)
    let msg = canonical_v3_signing_message(&structure.signing_inputs);
    let (pk, sig) = build_h5_lms_key_and_sig([0x42u8; 16], [0x55u8; 32], 3, &msg);
    assert!(!is_dev_ci_pubkey_wire(&pk));
    let auth_lms = AdmitAuth::LmsV3 {
        pubkey_bytes: &pk,
        sig_bytes: &sig,
    };
    let admitted_lms = canonical_admit_code_bound_genesis(&npkg, &auth_lms, &policy, &bindings)
        .expect("LMS v3 Genesis code-bound admission must succeed");
    assert_eq!(admitted_lms.bound_symbols().len(), 1);
    assert!(admitted_lms.dev_key_rejected());

    // 3. Unbound canonical_admit_core MUST still refuse with E_NPKG_V3_BINDING_REQUIRED!
    match canonical_admit_core(&npkg, &auth_keyless, &policy) {
        AdmitDecision::UnboundRejected(rej) => assert_eq!(rej.code, E_NPKG_V3_BINDING_REQUIRED),
        other => panic!("expected UnboundRejected(E_NPKG_V3_BINDING_REQUIRED), got {other:?}"),
    }

    // 4. Verify `let`-bound tail `List UInt8` decoding in `extract_genesis_code_binding`
    let mut b = Nld1Builder::new();
    let list_u8_ty = b.expr_list_u8_type();
    let tail_lit = b.expr_list_u8_literal(&[0xc0, 0xc3]);
    let u8c = b.expr_const("UInt8", &[]);
    let cons_c = b.expr_const("List.cons", &[]);
    let b0 = b.expr_u8_byte(0x48);
    let b1 = b.expr_u8_byte(0x31);
    let bv0 = b.expr_bvar(0);
    let cons_u8 = b.expr_app(cons_c, u8c);
    let c1_a = b.expr_app(cons_u8, b1);
    let c1 = b.expr_app(c1_a, bv0);
    let c0_a = b.expr_app(cons_u8, b0);
    let c0 = b.expr_app(c0_a, c1);
    let let_val = b.expr_let(list_u8_ty, tail_lit, c0);
    b.add_def("let_code", list_u8_ty, let_val);
    let refines = b.expr_const("Refines", &[]);
    let lc = b.expr_const("let_code", &[]);
    let stmt_ty = b.expr_app(refines, lc);
    let proof_fn = b.expr_const("prove_refines", &[]);
    let proof_val = b.expr_app(proof_fn, lc);
    b.add_thm("thm_let", stmt_ty, proof_val);
    let let_dec = decode_nld1_wire(&b.seal()).expect("decode let-bound nld1");
    let (decoded_let, refs_let, _) =
        extract_genesis_code_binding(&base, &let_dec, "thm_let", "let_code")
            .expect("extract let-bound code bytes");
    assert_eq!(decoded_let, shipped_code);
    assert!(refs_let);
}

#[test]
fn genesis_negative_controls_all_fail_closed() {
    let base = genesis_base_checkpoint();
    let spec_id = [0x11u8; 32];
    let shipped_code = [0x48u8, 0x31, 0xc0, 0xc3];

    let (impl_nld1, expected_stmt) =
        build_code_bound_nld1("k0_code", &shipped_code, "Refines", "prove_refines", "thm_k0_ok");
    let expected_closure =
        derive_genesis_meaning_closure_blake3(&base, &impl_nld1, "thm_k0_ok", "k0_code")
            .expect("derive expected closure");
    let npkg = build_single_sym_npkg_v3(spec_id, "k0", &shipped_code, "thm_k0_ok", &impl_nld1);

    let key = ("x86_64-baseline".to_string(), "k0".to_string());
    let mut stmts = BTreeMap::new();
    stmts.insert(key.clone(), expected_stmt);
    let mut bindings = BTreeMap::new();
    bindings.insert(
        key.clone(),
        GenesisCodeBinding {
            code_def_name: "k0_code".to_string(),
            expected_meaning_closure_blake3: expected_closure,
        },
    );
    let structure = verify_npkg_v3_structure(&npkg).expect("parse v3 envelope");
    let auth = AdmitAuth::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_exec_text_blake3: structure.signing_inputs.exec_text_blake3,
        expected_artifact_blake3: structure.signing_inputs.artifact_blake3,
    };
    let policy = AdmitPolicy {
        base_checkpoint: &base,
        expected_statements: Some(&stmts),
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };

    // Negative 0 (P1-B1): Unauthenticated / zero-pin KeylessPinnedSpec -> E_NPKG_V3_UNAUTHENTICATED
    for bad_auth in [
        AdmitAuth::KeylessPinnedSpec {
            expected_spec_id: [0u8; 32],
            expected_exec_text_blake3: structure.signing_inputs.exec_text_blake3,
            expected_artifact_blake3: structure.signing_inputs.artifact_blake3,
        },
        AdmitAuth::KeylessPinnedSpec {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: [0u8; 32],
            expected_artifact_blake3: structure.signing_inputs.artifact_blake3,
        },
        AdmitAuth::KeylessPinnedSpec {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: structure.signing_inputs.exec_text_blake3,
            expected_artifact_blake3: [0u8; 32],
        },
    ] {
        let err = canonical_admit_code_bound_genesis(&npkg, &bad_auth, &policy, &bindings)
            .expect_err("zero pin in KeylessPinnedSpec must fail with Unauthenticated");
        assert_eq!(err.kind, AdmitErrorKind::Unauthenticated);
        assert_eq!(err.code, E_NPKG_V3_UNAUTHENTICATED);
    }

    // Negative 0b (P1-B1): Stripped-symbol package (consumer expects 2 symbols, pkg ships 1) -> REJECTED!
    {
        let extra_key = ("x86_64-baseline".to_string(), "k1_stripped".to_string());
        let mut stmts2 = stmts.clone();
        stmts2.insert(extra_key.clone(), expected_stmt);
        let mut bindings2 = bindings.clone();
        bindings2.insert(
            extra_key.clone(),
            GenesisCodeBinding {
                code_def_name: "k1_code".to_string(),
                expected_meaning_closure_blake3: expected_closure,
            },
        );
        let pol2 = AdmitPolicy {
            expected_statements: Some(&stmts2),
            ..policy.clone()
        };
        let err = canonical_admit_code_bound_genesis(&npkg, &auth, &pol2, &bindings2)
            .expect_err("stripped symbol missing from package must fail statement cardinality");
        assert_eq!(err.kind, AdmitErrorKind::UnboundStatement);

        // Extra binding with matching statement count -> BindingRequired
        let err = canonical_admit_code_bound_genesis(&npkg, &auth, &policy, &bindings2)
            .expect_err("extra expected code binding must fail cardinality");
        assert_eq!(err.kind, AdmitErrorKind::BindingRequired);

        // Extra symbol spec pin -> SpecIdMismatch
        let mut spec_map2 = BTreeMap::new();
        spec_map2.insert(key.clone(), spec_id);
        spec_map2.insert(extra_key, spec_id);
        let pol_spec2 = AdmitPolicy {
            expected_symbol_spec_ids: Some(&spec_map2),
            ..policy.clone()
        };
        let err = canonical_admit_code_bound_genesis(&npkg, &auth, &pol_spec2, &bindings)
            .expect_err("extra expected_symbol_spec_ids must fail cardinality");
        assert_eq!(err.kind, AdmitErrorKind::SpecIdMismatch);
    }

    // Negative 1: Missing code binding -> E_NPKG_V3_BINDING_REQUIRED
    let empty_bindings = BTreeMap::new();
    let err = canonical_admit_code_bound_genesis(&npkg, &auth, &policy, &empty_bindings)
        .expect_err("missing binding must fail");
    assert_eq!(err.kind, AdmitErrorKind::BindingRequired);
    assert_eq!(err.code, E_NPKG_V3_BINDING_REQUIRED);

    // Negative 2: Missing expected_statements -> E_NPKG_V3_UNBOUND_STATEMENT
    let policy_no_stmts = AdmitPolicy {
        base_checkpoint: &base,
        expected_statements: None,
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };
    let err = canonical_admit_code_bound_genesis(&npkg, &auth, &policy_no_stmts, &bindings)
        .expect_err("missing expected_statements must fail");
    assert_eq!(err.kind, AdmitErrorKind::UnboundStatement);
    assert_eq!(err.code, E_NPKG_V3_UNBOUND_STATEMENT);

    // Negative 3 (C2): Tampered symbol RX byte (re-sealed .npkg v3 shipping 0x90 instead of 0xc3)
    let tampered_code = [0x48u8, 0x31, 0xc0, 0x90];
    let npkg_tampered_byte =
        build_single_sym_npkg_v3(spec_id, "k0", &tampered_code, "thm_k0_ok", &impl_nld1);
    let tamper_struct = verify_npkg_v3_structure(&npkg_tampered_byte).expect("tampered struct");
    let auth_tampered_pins = AdmitAuth::KeylessPinnedSpec {
        expected_spec_id: spec_id,
        expected_exec_text_blake3: tamper_struct.signing_inputs.exec_text_blake3,
        expected_artifact_blake3: tamper_struct.signing_inputs.artifact_blake3,
    };
    let err = canonical_admit_code_bound_genesis(
        &npkg_tampered_byte,
        &auth_tampered_pins,
        &policy,
        &bindings,
    )
    .expect_err("tampered symbol byte must fail");
    assert_eq!(err.kind, AdmitErrorKind::CodeBindingMismatch);
    assert_eq!(err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);

    // Negative 4 (C1): Tampered meaning closure (redefines `meaning_pred := TrivialTrue` with
    // identical theorem statement AST `meaning_pred k0_code` and exact shipped bytes!)
    let (redef_nld1, redef_stmt) =
        build_code_bound_nld1("k0_code", &shipped_code, "TrivialTrue", "prove_trivial", "thm_k0_ok");
    assert_eq!(redef_stmt, expected_stmt, "statement AST matches identically — only meaning changed!");
    let npkg_redef = build_single_sym_npkg_v3(spec_id, "k0", &shipped_code, "thm_k0_ok", &redef_nld1);
    let err = canonical_admit_code_bound_genesis(&npkg_redef, &auth, &policy, &bindings)
        .expect_err("redefined meaning closure must fail");
    assert_eq!(err.kind, AdmitErrorKind::MeaningClosureMismatch);
    assert_eq!(err.code, E_NPKG_V3_MEANING_CLOSURE_MISMATCH);

    // Negative 5 (C2): Unreferenced decoy code def (exact bytes in delta, theorem never mentions it)
    let (decoy_nld1, decoy_stmt) = build_decoy_unreferenced_nld1("k0_code", &shipped_code, "thm_decoy");
    let npkg_decoy = build_single_sym_npkg_v3(spec_id, "k0", &shipped_code, "thm_decoy", &decoy_nld1);
    let mut decoy_stmts = BTreeMap::new();
    decoy_stmts.insert(key, decoy_stmt);
    let policy_decoy = AdmitPolicy {
        base_checkpoint: &base,
        expected_statements: Some(&decoy_stmts),
        expected_symbol_spec_ids: None,
        limits: default_limits(),
        fuel: 64,
    };
    let err = canonical_admit_code_bound_genesis(&npkg_decoy, &auth, &policy_decoy, &bindings)
        .expect_err("unreferenced decoy code def must fail");
    assert_eq!(err.kind, AdmitErrorKind::CodeNotReferenced);
    assert_eq!(err.code, E_NPKG_V3_CODE_NOT_REFERENCED);

    // Negative 6: Dev-key smuggle (deterministic dev/CI LMS key matching DEV_CI_LMS_PUBKEY_BLAKE3)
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
        dev_nodes[(max_leaves + q) as usize] = lms_leaf_hash(&dev_tree_i, CoreLmsTreeHeight::H5, q, &kc);
    }
    for r in (1..max_leaves as usize).rev() {
        dev_nodes[r] = lms_internal_hash(&dev_tree_i, r as u32, &dev_nodes[2 * r], &dev_nodes[2 * r + 1]);
    }
    let mut dev_pk = [0u8; 56];
    dev_pk[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    dev_pk[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    dev_pk[8..24].copy_from_slice(&dev_tree_i);
    dev_pk[24..56].copy_from_slice(&dev_nodes[1]);
    assert_eq!(blake3_hash_256(&dev_pk), DEV_CI_LMS_PUBKEY_BLAKE3);
    assert!(is_dev_ci_pubkey_wire(&dev_pk));
    let auth_dev = AdmitAuth::LmsV3 {
        pubkey_bytes: &dev_pk,
        sig_bytes: &[0u8; 1292],
    };
    let err = canonical_admit_code_bound_genesis(&npkg, &auth_dev, &policy, &bindings)
        .expect_err("dev CI key must be rejected");
    assert_eq!(err.kind, AdmitErrorKind::DevKeyForbidden);
    assert_eq!(err.code, E_RELEASE_DEV_KEY_FORBIDDEN);

    // Negative 7: Retired `.nsto` and `.unpkg` containers + legacy `.npkg` v2
    let mut nsto = vec![0u8; 64];
    nsto[0..8].copy_from_slice(b"NSTO\x01\x00\x00\x00");
    let err = canonical_admit_code_bound_genesis(&nsto, &auth, &policy, &bindings)
        .expect_err(".nsto must be rejected");
    assert_eq!(err.kind, AdmitErrorKind::SecondaryContainerForbidden);
    assert_eq!(err.code, E_SECONDARY_CONTAINER_FORBIDDEN);

    let mut unpkg = vec![0u8; 64];
    unpkg[0..8].copy_from_slice(b"UNPK\x01\x00\x00\x00");
    let err = canonical_admit_code_bound_genesis(&unpkg, &auth, &policy, &bindings)
        .expect_err(".unpkg must be rejected");
    assert_eq!(err.kind, AdmitErrorKind::SecondaryContainerForbidden);
    assert_eq!(err.code, E_SECONDARY_CONTAINER_FORBIDDEN);

    let mut v2 = vec![0u8; 64];
    v2[0..8].copy_from_slice(b"NPKG\x02\x00\x00\x00");
    v2[8..12].copy_from_slice(&2u32.to_le_bytes());
    let err = canonical_admit_code_bound_genesis(&v2, &auth, &policy, &bindings)
        .expect_err(".npkg v2 must be rejected");
    assert_eq!(err.kind, AdmitErrorKind::LegacyUnreplayedRetired);
}

#[test]
fn verus_ouroboros_binding_core_direct_witness_and_refutations() {
    let hdr = NPKG_MAGIC_V3;
    let code = [0x48u8, 0x31, 0xc0, 0xc3];
    let mc = [0xaau8; 32];
    let mc_bad = [0xbbu8; 32];
    let spec = [0x11u8; 32];
    let spec_bad = [0x22u8; 32];

    let gw = verify_genesis_delta_code_binding(&hdr, &code, &code, true, &mc, &mc, true)
        .expect("valid genesis binding");
    assert_eq!(gw.code_len(), 4);
    assert_eq!(gw.meaning_closure_blake3(), mc);
    assert!(gw.thm_references_code_def());
    assert!(gw.dev_key_rejected());
    assert!(gw.single_container_npkg_v3());

    assert_eq!(
        verify_genesis_delta_code_binding(b"NSTO\x01\x00\x00\x00", &code, &code, true, &mc, &mc, true),
        Err(OuroborosBindingError::NonNpkgV3Container)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&hdr, &[], &[], true, &mc, &mc, true),
        Err(OuroborosBindingError::EmptyShippedCode)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&hdr, &code, &code, true, &mc, &mc, false),
        Err(OuroborosBindingError::DevKeyNotRejected)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&hdr, &code, &code, false, &mc, &mc, true),
        Err(OuroborosBindingError::CodeDefNotReferenced)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&hdr, &code, &[0x48, 0x31, 0xc0, 0x90], true, &mc, &mc, true),
        Err(OuroborosBindingError::CodeBytesMismatch)
    );
    assert_eq!(
        verify_genesis_delta_code_binding(&hdr, &code, &code, true, &mc, &mc_bad, true),
        Err(OuroborosBindingError::MeaningClosureMismatch)
    );

    // Step refinement: Gen 1 (468 steps) -> Gen 2 (370 steps)
    let sw = verify_ouroboros_step_refinement(true, 1, 2, &spec, &spec, 8, 8, 4096, 2, 2, 2, 468, 370)
        .expect("valid Gen-1 -> Gen-2 step");
    assert_eq!(sw.gen_old(), 1);
    assert_eq!(sw.gen_new(), 2);
    assert_eq!(sw.spec_id(), spec);
    assert_eq!(sw.stack_bytes(), 8);
    assert_eq!(sw.ct_level(), 2);
    assert_eq!(sw.step_bound(), 370);
    assert!(sw.genesis_anchored());

    assert_eq!(
        verify_ouroboros_step_refinement(false, 1, 2, &spec, &spec, 8, 8, 4096, 2, 2, 2, 468, 370),
        Err(OuroborosBindingError::UnanchoredCircularBootstrap)
    );
    assert_eq!(
        verify_ouroboros_step_refinement(true, 2, 2, &spec, &spec, 8, 8, 4096, 2, 2, 2, 468, 370),
        Err(OuroborosBindingError::GenerationNotMonotone)
    );
    assert_eq!(
        verify_ouroboros_step_refinement(true, 1, 2, &spec, &spec_bad, 8, 8, 4096, 2, 2, 2, 468, 370),
        Err(OuroborosBindingError::SpecIdMismatch)
    );
    assert_eq!(
        verify_ouroboros_step_refinement(true, 1, 2, &spec, &spec, 8, 16, 4096, 2, 2, 2, 468, 370),
        Err(OuroborosBindingError::StackWidened)
    );
    assert_eq!(
        verify_ouroboros_step_refinement(true, 1, 2, &spec, &spec, 8192, 8192, 4096, 2, 2, 2, 468, 370),
        Err(OuroborosBindingError::StackExceedsAbiCap)
    );
    assert_eq!(
        verify_ouroboros_step_refinement(true, 1, 2, &spec, &spec, 8, 8, 4096, 2, 1, 1, 468, 370),
        Err(OuroborosBindingError::CtLevelDowngraded)
    );
    assert_eq!(
        verify_ouroboros_step_refinement(true, 1, 2, &spec, &spec, 8, 8, 4096, 1, 1, 2, 468, 370),
        Err(OuroborosBindingError::CtLevelBelowMinimum)
    );
    assert_eq!(
        verify_ouroboros_step_refinement(true, 1, 2, &spec, &spec, 8, 8, 4096, 2, 2, 2, 370, 468),
        Err(OuroborosBindingError::StepBoundRegressed)
    );

    // 4-way fixed-point
    let fp = verify_ouroboros_four_way_fixedpoint(true, true, 0, 0, 0, 0, 0xdead_beef, 0xdead_beef)
        .expect("valid 4-way fixedpoint");
    assert!(fp.genesis_anchored());
    assert!(fp.self_admitted());
    assert_eq!(fp.fixedpoint_digest(), 0xdead_beef);

    assert_eq!(
        verify_ouroboros_four_way_fixedpoint(false, true, 0, 0, 0, 0, 1, 1),
        Err(OuroborosBindingError::UnanchoredCircularBootstrap)
    );
    assert_eq!(
        verify_ouroboros_four_way_fixedpoint(true, false, 0, 0, 0, 0, 1, 1),
        Err(OuroborosBindingError::NotSelfAdmitted)
    );
    assert_eq!(
        verify_ouroboros_four_way_fixedpoint(true, true, 105, 0, 0, 0, 1, 1),
        Err(OuroborosBindingError::Stage0NonZeroRc)
    );
    assert_eq!(
        verify_ouroboros_four_way_fixedpoint(true, true, 0, 1, 0, 0, 1, 1),
        Err(OuroborosBindingError::VerusSelfNonZeroRc)
    );
    assert_eq!(
        verify_ouroboros_four_way_fixedpoint(true, true, 0, 0, 105, 0, 1, 1),
        Err(OuroborosBindingError::X86NonZeroRc)
    );
    assert_eq!(
        verify_ouroboros_four_way_fixedpoint(true, true, 0, 0, 0, 105, 1, 1),
        Err(OuroborosBindingError::WasmNonZeroRc)
    );
    assert_eq!(
        verify_ouroboros_four_way_fixedpoint(true, true, 0, 0, 0, 0, 1, 2),
        Err(OuroborosBindingError::CrossIsaDigestDivergence)
    );
}

#[test]
fn r2_p2_5_subst_bvar0_rejects_open_repl_and_r2_p3_2_param_level_remap() {
    use noble_pcc_elf_core::lean_kernel_level_core::{level_node_param, level_node_succ};
    use noble_pcc_elf_core::tcb_parsers::pcc_self_cic_core::{
        pcc_self_check_expr_closed, pcc_self_remap_delta_level, pcc_self_subst_bvar0_core,
        PccExprArena, PccSelfCicError,
    };

    // R2-P3-2: Param.a is a name index and MUST NOT overflow when remapping with base_lvl_len > 0.
    let huge_param = level_node_param(u32::MAX);
    assert_eq!(pcc_self_remap_delta_level(huge_param, 10), Ok(huge_param));
    assert_eq!(
        pcc_self_remap_delta_level(level_node_succ(u32::MAX), 10),
        Err(PccSelfCicError::LowerFailed)
    );

    // R2-P2-5: pcc_self_check_expr_closed + capture-avoiding pcc_self_subst_bvar0_core.
    struct VecArena(Vec<CicExprNode>);
    impl PccExprArena for VecArena {
        fn expr_slice(&self) -> &[CicExprNode] {
            &self.0
        }
        fn expr_get(&self, idx: usize) -> Option<CicExprNode> {
            self.0.get(idx).copied()
        }
        fn expr_push(&mut self, node: CicExprNode) -> Result<u32, PccSelfCicError> {
            let id = u32::try_from(self.0.len()).map_err(|_| PccSelfCicError::DriverError)?;
            self.0.push(node);
            Ok(id)
        }
    }

    let mut arena = VecArena(vec![
        CicExprNode { kind: CicExprKind::Sort, a: 0, b: 0, c: 0 },     // 0: Prop
        CicExprNode { kind: CicExprKind::Const, a: 1, b: 0, c: 0 },    // 1: closed Const
        CicExprNode { kind: CicExprKind::BVar, a: 0, b: 0, c: 0 },     // 2: open BVar(0)
        CicExprNode { kind: CicExprKind::BVar, a: 1, b: 0, c: 0 },     // 3: BVar(1)
        CicExprNode { kind: CicExprKind::Lam, a: 0, b: 2, c: 0 },      // 4: λ x, BVar(0) (closed)
        CicExprNode { kind: CicExprKind::Lam, a: 0, b: 3, c: 0 },      // 5: λ x, BVar(1) (open)
    ]);

    let mut budget = 1024usize;
    assert_eq!(pcc_self_check_expr_closed(&arena.0, 1, 0, 16, &mut budget), Ok(()));
    assert_eq!(pcc_self_check_expr_closed(&arena.0, 4, 0, 16, &mut budget), Ok(()));
    assert_eq!(
        pcc_self_check_expr_closed(&arena.0, 2, 0, 16, &mut budget),
        Err(PccSelfCicError::DriverError)
    );
    assert_eq!(
        pcc_self_check_expr_closed(&arena.0, 5, 0, 16, &mut budget),
        Err(PccSelfCicError::DriverError)
    );

    let (mut md, mut mv) = (vec![0u32; 16], vec![u32::MAX; 16]);
    // Open `repl` (id 2 = BVar(0)) MUST fail closed even when substituting under binder (id 5).
    assert_eq!(
        pcc_self_subst_bvar0_core(&mut arena, 5, 2, 0, 32, &mut budget, &mut md, &mut mv),
        Err(PccSelfCicError::DriverError)
    );
    // Closed `repl` (id 1 = Const) succeeds.
    let (mut md2, mut mv2) = (vec![0u32; 16], vec![u32::MAX; 16]);
    let res = pcc_self_subst_bvar0_core(&mut arena, 5, 1, 0, 32, &mut budget, &mut md2, &mut mv2);
    assert!(res.is_ok(), "closed repl must succeed: {res:?}");
}

#[test]
fn r2_p1_4_helper_dep_app_does_not_bypass_non_dep_target_checking() {
    use noble_pcc_self::nld1_cic::replay_nld1_with_driver;

    let base = genesis_base_checkpoint();
    let code = [0x90u8; 8];

    // Helper dep_app theorem followed by a valid non-dep target theorem: MUST PASS.
    let mut b_ok = Nld1Builder::new();
    let list_u8_ty = b_ok.expr_list_u8_type();
    let code_val = b_ok.expr_list_u8_literal(&code);
    b_ok.add_def("code_bytes", list_u8_ty, code_val);
    let prop = b_ok.expr_sort(0);
    let pred_ty = b_ok.expr_forall(list_u8_ty, prop);
    let refines_c = b_ok.expr_const("Refines", &[]);
    b_ok.add_def("meaning_pred", pred_ty, refines_c);
    let mp_c = b_ok.expr_const("meaning_pred", &[]);
    let code_c = b_ok.expr_const("code_bytes", &[]);
    let helper_ty = b_ok.expr_app(mp_c, code_c);
    let prove_ref = b_ok.expr_const("prove_refines", &[]);
    let helper_val = b_ok.expr_app(prove_ref, code_c);
    b_ok.add_thm("helper_dep_thm", helper_ty, helper_val);

    let p_ty = b_ok.expr_const("P", &[]);
    let f_c = b_ok.expr_const("f", &[]);
    let p_c = b_ok.expr_const("p", &[]);
    let fp = b_ok.expr_app(f_c, p_c);
    b_ok.add_thm("non_dep_target", p_ty, fp);
    let wire_ok = b_ok.seal();
    let dec_ok = decode_nld1_wire(&wire_ok).expect("decode valid mixed nld1");
    let stmt_ok = ExpectedStatement::from_canonical_blake3(
        compute_canonical_expr_blake3(&dec_ok, p_ty).expect("stmt hash"),
    );
    let (receipt, _) = replay_nld1_with_driver(
        &base,
        &wire_ok,
        "non_dep_target",
        &stmt_ok,
        default_limits(),
        64,
    )
    .expect("mixed dep_app helper + valid non-dep target must pass");
    assert_eq!(receipt.delta_checked_theorems, 2);

    // Helper dep_app theorem followed by an ILL-TYPED non-dep target theorem: MUST FAIL CLOSED.
    let mut b_bad = Nld1Builder::new();
    let list_u8_ty = b_bad.expr_list_u8_type();
    let code_val = b_bad.expr_list_u8_literal(&code);
    b_bad.add_def("code_bytes", list_u8_ty, code_val);
    let prop = b_bad.expr_sort(0);
    let pred_ty = b_bad.expr_forall(list_u8_ty, prop);
    let refines_c = b_bad.expr_const("Refines", &[]);
    b_bad.add_def("meaning_pred", pred_ty, refines_c);
    let mp_c = b_bad.expr_const("meaning_pred", &[]);
    let code_c = b_bad.expr_const("code_bytes", &[]);
    let helper_ty = b_bad.expr_app(mp_c, code_c);
    let prove_ref = b_bad.expr_const("prove_refines", &[]);
    let helper_val = b_bad.expr_app(prove_ref, code_c);
    b_bad.add_thm("helper_dep_thm", helper_ty, helper_val);

    let p_ty = b_bad.expr_const("P", &[]);
    let f_c = b_bad.expr_const("f", &[]); // f : P -> P, NOT P!
    b_bad.add_thm("bad_non_dep_target", p_ty, f_c);
    let wire_bad = b_bad.seal();
    let dec_bad = decode_nld1_wire(&wire_bad).expect("decode bad mixed nld1");
    let stmt_bad = ExpectedStatement::from_canonical_blake3(
        compute_canonical_expr_blake3(&dec_bad, p_ty).expect("stmt hash"),
    );
    let err = replay_nld1_with_driver(
        &base,
        &wire_bad,
        "bad_non_dep_target",
        &stmt_bad,
        default_limits(),
        64,
    )
    .expect_err("ill-typed non-dep target MUST fail closed even after helper dep_app");
    assert_eq!(err.kind, AdmitErrorKind::ReplayFailed);
}
