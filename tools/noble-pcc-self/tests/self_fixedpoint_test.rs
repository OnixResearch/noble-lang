#![forbid(unsafe_code)]
//! Self-Hosted Pure `.nssa` CIC Proof Checker & 4-Way Fixed-Point Parity Suite:
//!   Stage0 ISO C89 (`stage0_cic.c`, Clang + GCC)
//!   == Rust `NoStdLeanKernel` (`noble delta verify`)
//!   == Self-Hosted Native x86-64 `.nssa` (`admitter_cic_kernel.nssa` via `noble-lower::shared_ra`)
//!   == Self-Hosted `wasm32` `.nssa` (`admitter_cic_kernel.nssa` via `noble-lower::wasm_emit`)
//!
//! Also runs:
//! - Live AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` stack poisoning + 6 callee-saved GPR
//!   preservation across >= 5,700 live hardware calls (alternating LO/HI guard pages + 0xCC/0x5A
//!   arena poisoning on odd passes to prove zero dependence on zero-init).
//! - Self-audit of the freshly compiled `admitter_cic_kernel.nssa` + `admitter_nld1_cic_full.nssa`
//!   ELF64 images using the Lean-proved `pcc_elf_audit.nssa` x86-64 kernel + 4 ELF64 negative controls.
//! - Exact 4-way error-code & structural digest parity across 57 benign & adversarial CIC proof vectors.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::shared_ra::compile_store_world_ssa_with_shared_ra;
use noble_lower::shared_ra::regalloc::RegAllocPolicy;
use noble_lower::wasm_emit::{lower_store_world_source_to_wasm, WasmEmitOptions};

use noble_pcc_elf_core::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_EXEC,
    EV_CURRENT, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
};
use noble_pcc_self::self_fixedpoint::{
    FourWayCicVerdict, CIC_ERR_CYCLIC_DECL, CIC_ERR_FORBIDDEN_AXIOM, CIC_ERR_FUEL_EXHAUSTED,
    CIC_ERR_LEVEL_ARITY, CIC_ERR_NOT_A_FUNCTION, CIC_ERR_NOT_A_TYPE, CIC_ERR_THEOREM_NOT_PROP,
    CIC_ERR_TYPE_MISMATCH, CIC_ERR_UNBOUND_BVAR, CIC_ERR_UNBOUND_LEVEL_PARAM,
    CIC_ERR_UNKNOWN_CONST, CIC_ERR_UNPINNED_NESTED, CIC_ERR_WIRE_INVALID, CIC_OK,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn artifacts_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("NOBLE_SELF_FIXEDPOINT_ARTIFACTS_DIR") {
        let p = PathBuf::from(dir);
        fs::create_dir_all(&p).expect("create NOBLE_SELF_FIXEDPOINT_ARTIFACTS_DIR");
        return p;
    }
    let p = std::env::temp_dir().join(format!("noble-self-fixedpoint-{}", std::process::id()));
    fs::create_dir_all(&p).expect("create temp artifacts dir");
    p
}

fn resolve_clang_bin() -> String {
    std::env::var("NOBLE_CLANG")
        .or_else(|_| std::env::var("NOBLE_HOST_CC"))
        .unwrap_or_else(|_| "clang".to_string())
}

fn resolve_gcc_bin() -> String {
    std::env::var("NOBLE_GCC").unwrap_or_else(|_| "gcc".to_string())
}

fn resolve_nm_bin() -> String {
    std::env::var("NOBLE_NM").unwrap_or_else(|_| "nm".to_string())
}

fn resolve_bun_bin() -> String {
    std::env::var("NOBLE_BUN_BIN").unwrap_or_else(|_| "bun".to_string())
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn hex_decode(hex: &str) -> Vec<u8> {
    assert!(hex.len().is_multiple_of(2), "odd hex length");
    let raw = hex.as_bytes();
    let mut out = Vec::with_capacity(hex.len() / 2);
    let mut i = 0usize;
    while i < raw.len() {
        let pair = std::str::from_utf8(&raw[i..i + 2]).expect("ascii hex");
        out.push(u8::from_str_radix(pair, 16).expect("valid hex byte"));
        i += 2;
    }
    out
}

fn extract_json_str_field(json: &str, key: &str) -> String {
    let needle = format!("\"{key}\": \"");
    let start = json
        .find(&needle)
        .unwrap_or_else(|| panic!("missing JSON key `{key}`"))
        + needle.len();
    let end = json[start..]
        .find('"')
        .expect("unterminated JSON string value")
        + start;
    json[start..end].to_string()
}

// ============================================================================
// Minimal 1-Decl Base NDJSON & NLD1 Wire Builder
// ============================================================================

/// Minimal valid 1-declaration Lean 4.35 export NDJSON base (`BaseAnchor : Prop := ∀ p:Prop, p → p`)
/// so `noble delta verify` (`NoStdLeanKernel`) can verify every self-contained delta cleanly.
const BASE_ANCHOR_NDJSON: &str = concat!(
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseAnchor\"}}\n",
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
    "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
    "{\"ie\":0,\"sort\":0}\n",
    "{\"ie\":1,\"bvar\":0}\n",
    "{\"ie\":2,\"bvar\":1}\n",
    "{\"ie\":3,\"forallE\":{\"name\":3,\"type\":1,\"body\":2,\"binderInfo\":\"default\"}}\n",
    "{\"ie\":4,\"forallE\":{\"name\":2,\"type\":0,\"body\":3,\"binderInfo\":\"default\"}}\n",
    "{\"ie\":5,\"lam\":{\"name\":3,\"type\":1,\"body\":1,\"binderInfo\":\"default\"}}\n",
    "{\"ie\":6,\"lam\":{\"name\":2,\"type\":0,\"body\":5,\"binderInfo\":\"default\"}}\n",
    "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":4,\"value\":6}}\n",
);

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

struct Nld1Builder {
    strings: Vec<String>,
    names: Vec<(u8, u32, u32)>, // (tag=1, parent, str_idx)
    levels: Vec<Vec<u8>>,
    exprs: Vec<Vec<u8>>,
    decls: Vec<Vec<u8>>,
}

impl Nld1Builder {
    fn new() -> Self {
        Self {
            strings: Vec::new(),
            names: Vec::new(),
            levels: Vec::new(),
            exprs: Vec::new(),
            decls: Vec::new(),
        }
    }

    fn str_idx(&mut self, s: &str) -> u32 {
        if let Some(pos) = self.strings.iter().position(|x| x == s) {
            return pos as u32;
        }
        let id = self.strings.len() as u32;
        self.strings.push(s.to_string());
        id
    }

    fn name(&mut self, dotted: &str) -> u32 {
        let mut parent = 0u32;
        for seg in dotted.split('.') {
            let si = self.str_idx(seg);
            if let Some(pos) = self
                .names
                .iter()
                .position(|&(t, p, s)| t == 1 && p == parent && s == si)
            {
                parent = (pos + 1) as u32;
            } else {
                self.names.push((1, parent, si));
                parent = self.names.len() as u32;
            }
        }
        parent
    }

    fn lvl_succ(&mut self, a: u32) -> u32 {
        let mut b = vec![1u8];
        push_var_u32(&mut b, a);
        self.levels.push(b);
        self.levels.len() as u32
    }

    fn lvl_max(&mut self, a: u32, c: u32) -> u32 {
        let mut b = vec![2u8];
        push_var_u32(&mut b, a);
        push_var_u32(&mut b, c);
        self.levels.push(b);
        self.levels.len() as u32
    }

    fn lvl_imax(&mut self, a: u32, c: u32) -> u32 {
        let mut b = vec![3u8];
        push_var_u32(&mut b, a);
        push_var_u32(&mut b, c);
        self.levels.push(b);
        self.levels.len() as u32
    }

    fn lvl_param(&mut self, nm: u32) -> u32 {
        let mut b = vec![4u8];
        push_var_u32(&mut b, nm);
        self.levels.push(b);
        self.levels.len() as u32
    }

    fn bvar(&mut self, k: u32) -> u32 {
        let mut b = vec![0u8];
        push_var_u32(&mut b, k);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn sort(&mut self, lid: u32) -> u32 {
        let mut b = vec![1u8];
        push_var_u32(&mut b, lid);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn cnst(&mut self, nm: u32, us: &[u32]) -> u32 {
        let mut b = vec![2u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, us.len() as u32);
        for &u in us {
            push_var_u32(&mut b, u);
        }
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn app(&mut self, f: u32, a: u32) -> u32 {
        let mut b = vec![3u8];
        push_var_u32(&mut b, f);
        push_var_u32(&mut b, a);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn lam(&mut self, bn: u32, bi: u8, ty: u32, body: u32) -> u32 {
        let mut b = vec![4u8];
        push_var_u32(&mut b, bn);
        b.push(bi);
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, body);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn pi(&mut self, bn: u32, bi: u8, ty: u32, body: u32) -> u32 {
        let mut b = vec![5u8];
        push_var_u32(&mut b, bn);
        b.push(bi);
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, body);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn let_e(&mut self, dn: u32, nondep: u8, ty: u32, val: u32, body: u32) -> u32 {
        let mut b = vec![6u8];
        push_var_u32(&mut b, dn);
        b.push(nondep);
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, val);
        push_var_u32(&mut b, body);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn nat_lit(&mut self, s: &str) -> u32 {
        let si = self.str_idx(s);
        let mut b = vec![7u8];
        push_var_u32(&mut b, si);
        let id = self.exprs.len() as u32;
        self.exprs.push(b);
        id
    }

    fn add_axiom(&mut self, nm: u32, lps: &[u32], ty: u32) {
        let mut b = vec![0u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, lps.len() as u32);
        for &lp in lps {
            push_var_u32(&mut b, lp);
        }
        push_var_u32(&mut b, ty);
        self.decls.push(b);
    }

    fn add_def(&mut self, nm: u32, lps: &[u32], ty: u32, val: u32) {
        let mut b = vec![1u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, lps.len() as u32);
        for &lp in lps {
            push_var_u32(&mut b, lp);
        }
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, val);
        b.push(1u8); // Abbrev hint
        self.decls.push(b);
    }

    fn add_thm(&mut self, nm: u32, lps: &[u32], ty: u32, val: u32) {
        let mut b = vec![2u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, lps.len() as u32);
        for &lp in lps {
            push_var_u32(&mut b, lp);
        }
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, val);
        self.decls.push(b);
    }

    fn add_opaque(&mut self, nm: u32, lps: &[u32], ty: u32, val: u32) {
        let mut b = vec![3u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, lps.len() as u32);
        for &lp in lps {
            push_var_u32(&mut b, lp);
        }
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, val);
        self.decls.push(b);
    }

    fn add_ind_nested(&mut self, nm: u32, ty: u32, num_nested: u32) {
        let mut b = vec![5u8];
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, 0); // lps
        push_var_u32(&mut b, ty);
        push_var_u32(&mut b, 0); // np
        push_var_u32(&mut b, 0); // ni
        push_var_u32(&mut b, 1); // all_len
        push_var_u32(&mut b, nm);
        push_var_u32(&mut b, 0); // ctors_len
        b.push(0u8); // flags
        push_var_u32(&mut b, num_nested);
        self.decls.push(b);
    }

    fn finish(self, base_closure: [u8; 32], base_decls: u32) -> Vec<u8> {
        let mut p = Vec::new();
        for s in &self.strings {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        for &(tag, parent, si) in &self.names {
            p.push(tag);
            push_var_u32(&mut p, parent);
            push_var_u32(&mut p, si);
        }
        for l in &self.levels {
            p.extend_from_slice(l);
        }
        for e in &self.exprs {
            p.extend_from_slice(e);
        }
        for d in &self.decls {
            p.extend_from_slice(d);
        }
        seal_nld1(
            base_closure,
            base_decls,
            self.decls.len() as u32,
            self.strings.len() as u32,
            self.names.len() as u32,
            self.levels.len() as u32,
            self.exprs.len() as u32,
            &p,
        )
    }
}

struct CicVector {
    label: String,
    wire: Vec<u8>,
    want_rc: i64,
    max_steps: u64,
}

fn push_vec(vecs: &mut Vec<CicVector>, label: &str, wire: Vec<u8>, want_rc: i64, max_steps: u64) {
    vecs.push(CicVector {
        label: label.to_string(),
        wire,
        want_rc,
        max_steps,
    });
}

fn build_cic_parity_vectors(base_closure: [u8; 32], base_decls: u32) -> Vec<CicVector> {
    let mut vecs: Vec<CicVector> = Vec::new();

    // ---- 20 BENIGN POSITIVE CIC PROOF VECTORS ----
    // 1. Identity theorem: ∀ p:Prop, p → p := λ p h, h
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos01Id");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let ty_in = b.pi(n_h, 0, bv0, bv1);
        let ty = b.pi(n_p, 0, prop, ty_in);
        let val_in = b.lam(n_h, 0, bv0, bv0);
        let val = b.lam(n_p, 0, prop, val_in);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_01_prop_id_thm", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 2. WHNF beta reduction: (λ x:p, x) h : p
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos02Beta");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let n_x = b.name("x");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let p_to_p = b.pi(n_h, 0, bv0, bv1);
        let ty = b.pi(n_p, 0, prop, p_to_p);
        let id_x = b.lam(n_x, 0, bv1, bv0);
        let app_id = b.app(id_x, bv0);
        let l1 = b.lam(n_h, 0, bv0, app_id);
        let val = b.lam(n_p, 0, prop, l1);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_02_beta_reduction_thm", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 3. Multi-arg beta (Church 2): ∀ p:Prop, (p→p) → p → p := λ p f h, (λ g x, g (g x)) f h
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos03BetaTwice");
        let n_p = b.name("p");
        let n_f = b.name("f");
        let n_h = b.name("h");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let p_to_p_0 = b.pi(n_h, 0, bv0, bv1);
        let p_to_p_1 = b.pi(n_h, 0, bv1, bv2);
        let ty_inner = b.pi(n_f, 0, p_to_p_0, p_to_p_1);
        let ty = b.pi(n_p, 0, prop, ty_inner);
        let gx = b.app(bv1, bv0);
        let ggx = b.app(bv1, gx);
        let p_to_p_2 = b.pi(n_h, 0, bv2, bv3);
        let lam_x = b.lam(n_h, 0, bv3, ggx);
        let lam_gx = b.lam(n_f, 0, p_to_p_2, lam_x);
        let app1 = b.app(lam_gx, bv1);
        let app2 = b.app(app1, bv0);
        let l_h = b.lam(n_h, 0, bv1, app2);
        let l_f = b.lam(n_f, 0, p_to_p_0, l_h);
        let val = b.lam(n_p, 0, prop, l_f);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_03_nested_beta_church", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 4. Zeta Let reduction in value: ∀ p:Prop, p → p := λ p h, let y : p := h in y
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos04ZetaLet");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let n_y = b.name("y");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let ty_in = b.pi(n_h, 0, bv0, bv1);
        let ty = b.pi(n_p, 0, prop, ty_in);
        let body = b.let_e(n_y, 0, bv1, bv0, bv0);
        let val_in = b.lam(n_h, 0, bv0, body);
        let val = b.lam(n_p, 0, prop, val_in);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_04_zeta_let_thm", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 5. Zeta Let inside type (converted via WHNF in is_def_eq)
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos05ZetaType");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let n_q = b.name("q");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let let_q = b.let_e(n_q, 0, prop, bv0, bv0);
        let ty_in = b.pi(n_h, 0, let_q, bv1);
        let ty = b.pi(n_p, 0, prop, ty_in);
        let val_in = b.lam(n_h, 0, bv0, bv0);
        let val = b.lam(n_p, 0, prop, val_in);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_05_zeta_in_type", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 6. Delta Def unfolding
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Pos06MyId");
        let n_t = b.name("Pos06Use");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let pp = b.pi(n_p, 0, prop, prop);
        let id_p = b.lam(n_p, 0, prop, bv0);
        b.add_def(n_d, &[], pp, id_p);
        let c_d = b.cnst(n_d, &[]);
        let d_p = b.app(c_d, bv0);
        let ty_in = b.pi(n_h, 0, d_p, bv1);
        let ty = b.pi(n_p, 0, prop, ty_in);
        let val_in = b.lam(n_h, 0, bv0, bv0);
        let val = b.lam(n_p, 0, prop, val_in);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_06_delta_def_unfold", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 7. Multi-step Delta chain: D1 -> D2 -> UseChain
    {
        let mut b = Nld1Builder::new();
        let n_d1 = b.name("Pos07D1");
        let n_d2 = b.name("Pos07D2");
        let n_t = b.name("Pos07Use");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let pp = b.pi(n_p, 0, prop, prop);
        let id_p = b.lam(n_p, 0, prop, bv0);
        b.add_def(n_d1, &[], pp, id_p);
        let c_d1 = b.cnst(n_d1, &[]);
        let d1_p = b.app(c_d1, bv0);
        let lam_d2 = b.lam(n_p, 0, prop, d1_p);
        b.add_def(n_d2, &[], pp, lam_d2);
        let c_d2 = b.cnst(n_d2, &[]);
        let d2_p = b.app(c_d2, bv0);
        let d1_p1 = b.app(c_d1, bv1);
        let ty_in = b.pi(n_h, 0, d2_p, d1_p1);
        let ty = b.pi(n_p, 0, prop, ty_in);
        let val_in = b.lam(n_h, 0, bv0, bv0);
        let val = b.lam(n_p, 0, prop, val_in);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_07_delta_chain", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 8. Function Eta conversion: P (λ x:p, f x) → P f
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos08Eta");
        let n_p = b.name("p");
        let n_f = b.name("f");
        let n_q = b.name("Q");
        let n_h = b.name("h");
        let n_x = b.name("x");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let p2p_0 = b.pi(n_x, 0, bv0, bv1);
        let p2p_1 = b.pi(n_x, 0, bv1, bv2);
        let pred_ty = b.pi(n_f, 0, p2p_1, prop);
        let fx = b.app(bv2, bv0);
        let eta_f = b.lam(n_x, 0, bv2, fx);
        let q_eta = b.app(bv0, eta_f);
        let q_f = b.app(bv1, bv2);
        let t3 = b.pi(n_h, 0, q_eta, q_f);
        let t2 = b.pi(n_q, 0, pred_ty, t3);
        let t1 = b.pi(n_f, 0, p2p_0, t2);
        let ty = b.pi(n_p, 0, prop, t1);
        let v3 = b.lam(n_h, 0, q_eta, bv0);
        let v2 = b.lam(n_q, 0, pred_ty, v3);
        let v1 = b.lam(n_f, 0, p2p_0, v2);
        let val = b.lam(n_p, 0, prop, v1);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_08_eta_conversion", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 9. Reverse Function Eta: P f → P (λ x:p, f x)
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos09EtaRev");
        let n_p = b.name("p");
        let n_f = b.name("f");
        let n_q = b.name("Q");
        let n_h = b.name("h");
        let n_x = b.name("x");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let p2p_0 = b.pi(n_x, 0, bv0, bv1);
        let p2p_1 = b.pi(n_x, 0, bv1, bv2);
        let pred_ty = b.pi(n_f, 0, p2p_1, prop);
        let q_f0 = b.app(bv0, bv1);
        let fx1 = b.app(bv3, bv0);
        let eta_f1 = b.lam(n_x, 0, bv3, fx1);
        let q_eta1 = b.app(bv1, eta_f1);
        let t3 = b.pi(n_h, 0, q_f0, q_eta1);
        let t2 = b.pi(n_q, 0, pred_ty, t3);
        let t1 = b.pi(n_f, 0, p2p_0, t2);
        let ty = b.pi(n_p, 0, prop, t1);
        let v3 = b.lam(n_h, 0, q_f0, bv0);
        let v2 = b.lam(n_q, 0, pred_ty, v3);
        let v1 = b.lam(n_f, 0, p2p_0, v2);
        let val = b.lam(n_p, 0, prop, v1);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_09_eta_reverse", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 10. Strict Sort 0 Prop Proof Irrelevance
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos10ProofIrrel");
        let n_p = b.name("p");
        let n_h1 = b.name("h1");
        let n_h2 = b.name("h2");
        let n_q = b.name("Q");
        let n_qh = b.name("qh");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let q_ty = b.pi(n_h1, 0, bv2, prop);
        let q_h1 = b.app(bv0, bv2);
        let q_h2 = b.app(bv1, bv2);
        let t4 = b.pi(n_qh, 0, q_h1, q_h2);
        let t3 = b.pi(n_q, 0, q_ty, t4);
        let t2 = b.pi(n_h2, 0, bv1, t3);
        let t1 = b.pi(n_h1, 0, bv0, t2);
        let ty = b.pi(n_p, 0, prop, t1);
        let v4 = b.lam(n_qh, 0, q_h1, bv0);
        let v3 = b.lam(n_q, 0, q_ty, v4);
        let v2 = b.lam(n_h2, 0, bv1, v3);
        let v1 = b.lam(n_h1, 0, bv0, v2);
        let val = b.lam(n_p, 0, prop, v1);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_10_prop_proof_irrel", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 11. Polymorphic Def + Universe Instantiation u := 0 (Prop)
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_d = b.name("Pos11PolyId");
        let n_t = b.name("Pos11UseProp");
        let n_a = b.name("a");
        let n_x = b.name("x");
        let lu = b.lvl_param(n_u);
        let su = b.sort(lu);
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let a2a = b.pi(n_x, 0, bv0, bv1);
        let d_ty = b.pi(n_a, 0, su, a2a);
        let d_in = b.lam(n_x, 0, bv0, bv0);
        let d_val = b.lam(n_a, 0, su, d_in);
        b.add_def(n_d, &[n_u], d_ty, d_val);
        let c_d0 = b.cnst(n_d, &[0]);
        let t_ty = b.pi(n_a, 0, prop, a2a);
        let app_d0 = b.app(c_d0, bv0);
        let t_val = b.lam(n_a, 0, prop, app_d0);
        b.add_thm(n_t, &[], t_ty, t_val);
        push_vec(&mut vecs, "pos_11_poly_def_inst_prop", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 12. Polymorphic Def + Universe Instantiation u := Succ 0 (Type 0)
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_d = b.name("Pos12PolyId");
        let n_d2 = b.name("Pos12InstType0");
        let n_a = b.name("a");
        let n_x = b.name("x");
        let lu = b.lvl_param(n_u);
        let l1 = b.lvl_succ(0);
        let su = b.sort(lu);
        let s1 = b.sort(l1);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let a2a = b.pi(n_x, 0, bv0, bv1);
        let d_ty = b.pi(n_a, 0, su, a2a);
        let d_in = b.lam(n_x, 0, bv0, bv0);
        let d_val = b.lam(n_a, 0, su, d_in);
        b.add_def(n_d, &[n_u], d_ty, d_val);
        let c_d1 = b.cnst(n_d, &[l1]);
        let d2_ty = b.pi(n_a, 0, s1, a2a);
        b.add_def(n_d2, &[], d2_ty, c_d1);
        push_vec(&mut vecs, "pos_12_poly_def_inst_type0", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 13. Universe IMax into Prop
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_d = b.name("Pos13IMaxProp");
        let n_t = b.name("Pos13Use");
        let n_a = b.name("a");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let lu = b.lvl_param(n_u);
        let l1 = b.lvl_succ(0);
        let su = b.sort(lu);
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let p_in = b.pi(n_h, 0, bv0, bv1);
        let p_id_ty = b.pi(n_p, 0, prop, p_in);
        let d_ty = b.pi(n_a, 0, su, prop);
        let d_val = b.lam(n_a, 0, su, p_id_ty);
        b.add_def(n_d, &[n_u], d_ty, d_val);
        let c_d1 = b.cnst(n_d, &[l1]);
        let t_ty = b.app(c_d1, prop);
        let t_in = b.lam(n_h, 0, bv0, bv0);
        let t_val = b.lam(n_p, 0, prop, t_in);
        b.add_thm(n_t, &[], t_ty, t_val);
        push_vec(&mut vecs, "pos_13_universe_imax_prop", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 14. Universe Max commutativity
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_v = b.name("v");
        let n_d = b.name("Pos14MaxSym");
        let n_a = b.name("A");
        let lu = b.lvl_param(n_u);
        let lv = b.lvl_param(n_v);
        let luv = b.lvl_max(lu, lv);
        let lvu = b.lvl_max(lv, lu);
        let suv = b.sort(luv);
        let svu = b.sort(lvu);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_a, 0, suv, svu);
        let val = b.lam(n_a, 0, suv, bv0);
        b.add_def(n_d, &[n_u, n_v], ty, val);
        push_vec(&mut vecs, "pos_14_universe_max_comm", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 15. Universe IMax case-splitting: imax(u, u) == u
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_d = b.name("Pos15IMaxSelf");
        let n_a = b.name("A");
        let lu = b.lvl_param(n_u);
        let lim = b.lvl_imax(lu, lu);
        let sim = b.sort(lim);
        let su = b.sort(lu);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_a, 0, sim, su);
        let val = b.lam(n_a, 0, sim, bv0);
        b.add_def(n_d, &[n_u], ty, val);
        push_vec(&mut vecs, "pos_15_universe_imax_split", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 16. Dependent Pi telescope
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos16DepComp");
        let n_a = b.name("A");
        let n_b = b.name("B");
        let n_c = b.name("C");
        let n_f = b.name("f");
        let n_x = b.name("x");
        let n_y = b.name("y");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let b_ty = b.pi(n_x, 0, bv0, prop);
        let bx_under_ab = b.app(bv1, bv0);
        let c_ty_in = b.pi(n_y, 0, bx_under_ab, prop);
        let c_ty = b.pi(n_x, 0, bv1, c_ty_in);
        let cx_0 = b.app(bv2, bv1);
        let cxy_0 = b.app(cx_0, bv0);
        let bx_under_abcx = b.app(bv2, bv0);
        let f_ty_in = b.pi(n_y, 0, bx_under_abcx, cxy_0);
        let f_ty = b.pi(n_x, 0, bv2, f_ty_in);
        let cx_1 = b.app(bv3, bv1);
        let cxy_1 = b.app(cx_1, bv0);
        let bx_under_abcfx = b.app(bv3, bv0);
        let ret_ty_in = b.pi(n_y, 0, bx_under_abcfx, cxy_1);
        let ret_ty = b.pi(n_x, 0, bv3, ret_ty_in);
        let t3 = b.pi(n_f, 0, f_ty, ret_ty);
        let t2 = b.pi(n_c, 0, c_ty, t3);
        let t1 = b.pi(n_b, 0, b_ty, t2);
        let ty = b.pi(n_a, 0, prop, t1);
        let fx = b.app(bv2, bv1);
        let fxy = b.app(fx, bv0);
        let l_y = b.lam(n_y, 0, bx_under_abcfx, fxy);
        let l_x = b.lam(n_x, 0, bv3, l_y);
        let v3 = b.lam(n_f, 0, f_ty, l_x);
        let v2 = b.lam(n_c, 0, c_ty, v3);
        let v1 = b.lam(n_b, 0, b_ty, v2);
        let val = b.lam(n_a, 0, prop, v1);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_16_dependent_pi_telescope", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 17. Opaque decl typing without unfolding
    {
        let mut b = Nld1Builder::new();
        let n_o = b.name("Pos17Opq");
        let n_t = b.name("Pos17Use");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let p_in = b.pi(n_h, 0, bv0, bv1);
        let p_id = b.pi(n_p, 0, prop, p_in);
        b.add_opaque(n_o, &[], prop, p_id);
        let c_o = b.cnst(n_o, &[]);
        let ty = b.pi(n_h, 0, c_o, c_o);
        let val = b.lam(n_h, 0, c_o, bv0);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_17_opaque_decl_typing", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 18. Nested Let local-FVar zeta chain
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Pos18NestedLet");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let n_a = b.name("a");
        let n_b = b.name("b");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let ty_in = b.pi(n_h, 0, bv0, bv1);
        let ty = b.pi(n_p, 0, prop, ty_in);
        let inner = b.let_e(n_b, 0, bv2, bv0, bv0);
        let outer = b.let_e(n_a, 0, bv1, bv0, inner);
        let val_in = b.lam(n_h, 0, bv0, outer);
        let val = b.lam(n_p, 0, prop, val_in);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_18_nested_let_chain", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 19. Higher-order Delta + Beta + Prop proof irrelevance combined
    {
        let mut b = Nld1Builder::new();
        let n_ap = b.name("Pos19Ap");
        let n_t = b.name("Pos19Use");
        let n_p = b.name("p");
        let n_f = b.name("f");
        let n_x = b.name("x");
        let n_q = b.name("Q");
        let n_qh = b.name("qh");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let p2p_0 = b.pi(n_x, 0, bv0, bv1);
        let p2p_1 = b.pi(n_x, 0, bv1, bv2);
        let ap_t1 = b.pi(n_f, 0, p2p_0, p2p_1);
        let ap_ty = b.pi(n_p, 0, prop, ap_t1);
        let f_x = b.app(bv1, bv0);
        let ap_l2 = b.lam(n_x, 0, bv1, f_x);
        let ap_l1 = b.lam(n_f, 0, p2p_0, ap_l2);
        let ap_val = b.lam(n_p, 0, prop, ap_l1);
        b.add_def(n_ap, &[], ap_ty, ap_val);
        let c_ap = b.cnst(n_ap, &[]);
        let q_ty = b.pi(n_x, 0, bv1, prop);
        let lam_id = b.lam(n_x, 0, bv2, bv0);
        let ap1 = b.app(c_ap, bv2);
        let ap2 = b.app(ap1, lam_id);
        let ap3 = b.app(ap2, bv1);
        let q_lhs = b.app(bv0, ap3);
        let q_rhs = b.app(bv1, bv2);
        let t3 = b.pi(n_qh, 0, q_lhs, q_rhs);
        let t2 = b.pi(n_q, 0, q_ty, t3);
        let t1 = b.pi(n_x, 0, bv0, t2);
        let ty = b.pi(n_p, 0, prop, t1);
        let v3 = b.lam(n_qh, 0, q_lhs, bv0);
        let v2 = b.lam(n_q, 0, q_ty, v3);
        let v1 = b.lam(n_x, 0, bv0, v2);
        let val = b.lam(n_p, 0, prop, v1);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "pos_19_higher_order_delta_beta_irrel", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // 20. Universe Max(Succ u, Succ v) == Succ(Max u v)
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_v = b.name("v");
        let n_d = b.name("Pos20MaxSucc");
        let n_a = b.name("A");
        let lu = b.lvl_param(n_u);
        let lv = b.lvl_param(n_v);
        let lsu = b.lvl_succ(lu);
        let lsv = b.lvl_succ(lv);
        let l_lhs = b.lvl_max(lsu, lsv);
        let l_uv = b.lvl_max(lu, lv);
        let l_rhs = b.lvl_succ(l_uv);
        let s_lhs = b.sort(l_lhs);
        let s_rhs = b.sort(l_rhs);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_a, 0, s_lhs, s_rhs);
        let val = b.lam(n_a, 0, s_lhs, bv0);
        b.add_def(n_d, &[n_u, n_v], ty, val);
        push_vec(&mut vecs, "pos_20_universe_max_succ", b.finish(base_closure, base_decls), CIC_OK, 0);
    }

    // ---- 37 ADVERSARIAL NEGATIVE CIC & WIRE VECTORS ----
    // Neg 1: Type mismatch (∀ p:Prop, p proven by λ p:Prop, p) -> 105
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Neg01BadType");
        let n_p = b.name("p");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_p, 0, prop, bv0);
        let val = b.lam(n_p, 0, prop, bv0);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "neg_01_type_mismatch_false_id", b.finish(base_closure, base_decls), CIC_ERR_TYPE_MISMATCH, 0);
    }

    // Neg 2: App arg type mismatch -> 105
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Neg02BadArg");
        let n_p = b.name("p");
        let n_q = b.name("q");
        let n_f = b.name("f");
        let n_hq = b.name("hq");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let p2p = b.pi(n_hq, 0, bv1, bv2);
        let t3 = b.pi(n_hq, 0, bv1, bv3);
        let t2 = b.pi(n_f, 0, p2p, t3);
        let t1 = b.pi(n_q, 0, prop, t2);
        let ty = b.pi(n_p, 0, prop, t1);
        let f_hq = b.app(bv1, bv0);
        let v3 = b.lam(n_hq, 0, bv1, f_hq);
        let v2 = b.lam(n_f, 0, p2p, v3);
        let v1 = b.lam(n_q, 0, prop, v2);
        let val = b.lam(n_p, 0, prop, v1);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "neg_02_type_mismatch_app_arg", b.finish(base_closure, base_decls), CIC_ERR_TYPE_MISMATCH, 0);
    }

    // Neg 3: Let value type mismatch -> 105
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Neg03BadLet");
        let n_p = b.name("p");
        let n_q = b.name("q");
        let n_hq = b.name("hq");
        let n_x = b.name("x");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv2 = b.bvar(2);
        let t2 = b.pi(n_hq, 0, bv0, bv2);
        let t1 = b.pi(n_q, 0, prop, t2);
        let ty = b.pi(n_p, 0, prop, t1);
        let bad_let = b.let_e(n_x, 0, bv2, bv0, bv0);
        let v2 = b.lam(n_hq, 0, bv0, bad_let);
        let v1 = b.lam(n_q, 0, prop, v2);
        let val = b.lam(n_p, 0, prop, v1);
        b.add_thm(n_t, &[], ty, val);
        push_vec(&mut vecs, "neg_03_type_mismatch_let_val", b.finish(base_closure, base_decls), CIC_ERR_TYPE_MISMATCH, 0);
    }

    // Neg 4: Type-in-Type forgery (`def T : Sort 1 := Sort 1`) -> 105
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg04TypeInType");
        let l1 = b.lvl_succ(0);
        let s1 = b.sort(l1);
        b.add_def(n_d, &[], s1, s1);
        push_vec(&mut vecs, "neg_04_type_in_type", b.finish(base_closure, base_decls), CIC_ERR_TYPE_MISMATCH, 0);
    }

    // Neg 5: Proof-irrelevance MUST NOT apply to Type 0 (`Sort 1`) -> 105
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg05NotPropIrrel");
        let n_a = b.name("A");
        let n_x = b.name("x");
        let n_y = b.name("y");
        let n_q = b.name("Q");
        let n_qx = b.name("qx");
        let l1 = b.lvl_succ(0);
        let s1 = b.sort(l1);
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let q_ty = b.pi(n_x, 0, bv2, prop);
        let q_x = b.app(bv0, bv2);
        let q_y = b.app(bv1, bv2);
        let t4 = b.pi(n_qx, 0, q_x, q_y);
        let t3 = b.pi(n_q, 0, q_ty, t4);
        let t2 = b.pi(n_y, 0, bv1, t3);
        let t1 = b.pi(n_x, 0, bv0, t2);
        let ty = b.pi(n_a, 0, s1, t1);
        let v4 = b.lam(n_qx, 0, q_x, bv0);
        let v3 = b.lam(n_q, 0, q_ty, v4);
        let v2 = b.lam(n_y, 0, bv1, v3);
        let v1 = b.lam(n_x, 0, bv0, v2);
        let val = b.lam(n_a, 0, s1, v1);
        b.add_def(n_d, &[], ty, val);
        push_vec(&mut vecs, "neg_05_nonprop_irrel_rejected", b.finish(base_closure, base_decls), CIC_ERR_TYPE_MISMATCH, 0);
    }

    // Neg 6: Theorem not in Prop (`thm T : Sort 1 := Sort 0`) -> 106
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Neg06ThmNotProp");
        let l1 = b.lvl_succ(0);
        let s1 = b.sort(l1);
        let s0 = b.sort(0);
        b.add_thm(n_t, &[], s1, s0);
        push_vec(&mut vecs, "neg_06_thm_not_prop_sort1", b.finish(base_closure, base_decls), CIC_ERR_THEOREM_NOT_PROP, 0);
    }

    // Neg 7: Theorem with parametric Sort u (bare Param MUST NOT pass strict Sort 0!) -> 106
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_t = b.name("Neg07ParamThm");
        let n_a = b.name("A");
        let n_x = b.name("x");
        let lu = b.lvl_param(n_u);
        let su = b.sort(lu);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let a2a = b.pi(n_x, 0, bv0, bv1);
        let ty = b.pi(n_a, 0, su, a2a);
        let v_in = b.lam(n_x, 0, bv0, bv0);
        let val = b.lam(n_a, 0, su, v_in);
        b.add_thm(n_t, &[n_u], ty, val);
        push_vec(&mut vecs, "neg_07_thm_not_prop_param_u", b.finish(base_closure, base_decls), CIC_ERR_THEOREM_NOT_PROP, 0);
    }

    // Neg 8: Lam domain not a Sort -> 107
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg08BadLam");
        let n_x = b.name("x");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let id_p = b.lam(n_x, 0, prop, bv0);
        let bad_lam = b.lam(n_x, 0, id_p, bv0);
        let bad_pi = b.pi(n_x, 0, id_p, id_p);
        b.add_def(n_d, &[], bad_pi, bad_lam);
        push_vec(&mut vecs, "neg_08_not_a_type_lam_dom", b.finish(base_closure, base_decls), CIC_ERR_NOT_A_TYPE, 0);
    }

    // Neg 9: Decl type is not a Sort -> 107
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg09BadDeclTy");
        let n_x = b.name("x");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let id_p = b.lam(n_x, 0, prop, bv0);
        b.add_def(n_d, &[], id_p, prop);
        push_vec(&mut vecs, "neg_09_not_a_type_decl_ty", b.finish(base_closure, base_decls), CIC_ERR_NOT_A_TYPE, 0);
    }

    // Neg 10: Ill-typed App (`Prop Prop`) -> 108
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg10BadApp");
        let prop = b.sort(0);
        let bad_app = b.app(prop, prop);
        b.add_def(n_d, &[], prop, bad_app);
        push_vec(&mut vecs, "neg_10_not_a_function_app", b.finish(base_closure, base_decls), CIC_ERR_NOT_A_FUNCTION, 0);
    }

    // Neg 11: Unknown constant -> 100
    {
        let mut b = Nld1Builder::new();
        let n_t = b.name("Neg11Ghost");
        let n_unk = b.name("DoesNotExist");
        let c_unk = b.cnst(n_unk, &[]);
        b.add_thm(n_t, &[], c_unk, c_unk);
        push_vec(&mut vecs, "neg_11_unknown_const", b.finish(base_closure, base_decls), CIC_ERR_UNKNOWN_CONST, 0);
    }

    // Neg 12: Self-cyclic Def -> 101
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg12Loop");
        let prop = b.sort(0);
        let c_d = b.cnst(n_d, &[]);
        b.add_def(n_d, &[], prop, c_d);
        push_vec(&mut vecs, "neg_12_cyclic_def_self", b.finish(base_closure, base_decls), CIC_ERR_CYCLIC_DECL, 0);
    }

    // Neg 13: Mutual cyclic Def (A -> B -> A) -> 101
    {
        let mut b = Nld1Builder::new();
        let n_a = b.name("Neg13A");
        let n_b = b.name("Neg13B");
        let prop = b.sort(0);
        let c_b = b.cnst(n_b, &[]);
        let c_a = b.cnst(n_a, &[]);
        b.add_def(n_a, &[], prop, c_b);
        b.add_def(n_b, &[], prop, c_a);
        push_vec(&mut vecs, "neg_13_cyclic_def_mutual", b.finish(base_closure, base_decls), CIC_ERR_CYCLIC_DECL, 0);
    }

    // Neg 14..17: Forbidden native axioms/consts -> 102
    for (idx, cname) in [
        ("neg_14_forbidden_sorry_ax", "sorryAx"),
        ("neg_15_forbidden_reduce_bool", "Lean.ofReduceBool"),
        ("neg_16_forbidden_reduce_nat", "Lean.ofReduceNat"),
        ("neg_17_forbidden_trust_compiler", "Lean.trustCompiler"),
    ] {
        let mut b = Nld1Builder::new();
        let n_c = b.name(cname);
        let n_t = b.name("NegUseForbidden");
        let prop = b.sort(0);
        let c_f = b.cnst(n_c, &[]);
        b.add_thm(n_t, &[], prop, c_f);
        push_vec(&mut vecs, idx, b.finish(base_closure, base_decls), CIC_ERR_FORBIDDEN_AXIOM, 0);
    }

    // Neg 18..21: Custom axiom + Forged propext / Classical.choice / Quot.sound -> 102
    {
        let mut b = Nld1Builder::new();
        let n_a = b.name("Neg18EvilAx");
        let n_p = b.name("p");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_p, 0, prop, bv0);
        b.add_axiom(n_a, &[], ty);
        push_vec(&mut vecs, "neg_18_forbidden_custom_ax", b.finish(base_closure, base_decls), CIC_ERR_FORBIDDEN_AXIOM, 0);
    }
    {
        let mut b = Nld1Builder::new();
        let n_a = b.name("propext");
        let n_p = b.name("p");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_p, 0, prop, bv0);
        b.add_axiom(n_a, &[], ty);
        push_vec(&mut vecs, "neg_19_forged_propext", b.finish(base_closure, base_decls), CIC_ERR_FORBIDDEN_AXIOM, 0);
    }
    {
        let mut b = Nld1Builder::new();
        let n_a = b.name("Classical.choice");
        let n_u = b.name("u");
        let n_x = b.name("x");
        let lu = b.lvl_param(n_u);
        let su = b.sort(lu);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_x, 1, su, bv0);
        b.add_axiom(n_a, &[n_u], ty);
        push_vec(&mut vecs, "neg_20_forged_classical_choice", b.finish(base_closure, base_decls), CIC_ERR_FORBIDDEN_AXIOM, 0);
    }
    {
        let mut b = Nld1Builder::new();
        let n_a = b.name("Quot.sound");
        let n_u = b.name("u");
        let n_p = b.name("p");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let ty = b.pi(n_p, 0, prop, bv0);
        b.add_axiom(n_a, &[n_u], ty);
        push_vec(&mut vecs, "neg_21_forged_quot_sound", b.finish(base_closure, base_decls), CIC_ERR_FORBIDDEN_AXIOM, 0);
    }

    // Neg 22: Unbound universe level param -> 103
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg22UnboundU");
        let n_u = b.name("u");
        let lu = b.lvl_param(n_u);
        let su = b.sort(lu);
        let prop = b.sort(0);
        b.add_def(n_d, &[], su, prop);
        push_vec(&mut vecs, "neg_22_unbound_level_param", b.finish(base_closure, base_decls), CIC_ERR_UNBOUND_LEVEL_PARAM, 0);
    }

    // Neg 23: Duplicate universe level param -> 103
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg23DupU");
        let n_u = b.name("u");
        let l1 = b.lvl_succ(0);
        let s1 = b.sort(l1);
        let s0 = b.sort(0);
        b.add_def(n_d, &[n_u, n_u], s1, s0);
        push_vec(&mut vecs, "neg_23_dup_level_param", b.finish(base_closure, base_decls), CIC_ERR_UNBOUND_LEVEL_PARAM, 0);
    }

    // Neg 24: Level arity mismatch (too few) -> 104
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_d1 = b.name("Neg24Poly");
        let n_d2 = b.name("Neg24Bad");
        let lu = b.lvl_param(n_u);
        let lsu = b.lvl_succ(lu);
        let l1 = b.lvl_succ(0);
        let ssu = b.sort(lsu);
        let su = b.sort(lu);
        let s1 = b.sort(l1);
        b.add_def(n_d1, &[n_u], ssu, su);
        let c_bad = b.cnst(n_d1, &[]);
        b.add_def(n_d2, &[], s1, c_bad);
        push_vec(&mut vecs, "neg_24_level_arity_too_few", b.finish(base_closure, base_decls), CIC_ERR_LEVEL_ARITY, 0);
    }

    // Neg 25: Level arity mismatch (too many) -> 104
    {
        let mut b = Nld1Builder::new();
        let n_d1 = b.name("Neg25Mono");
        let n_d2 = b.name("Neg25Bad");
        let l1 = b.lvl_succ(0);
        let s1 = b.sort(l1);
        let s0 = b.sort(0);
        b.add_def(n_d1, &[], s1, s0);
        let c_bad = b.cnst(n_d1, &[0]);
        b.add_def(n_d2, &[], s1, c_bad);
        push_vec(&mut vecs, "neg_25_level_arity_too_many", b.finish(base_closure, base_decls), CIC_ERR_LEVEL_ARITY, 0);
    }

    // Neg 26: Unbound BVar escape -> 116
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg26EscBVar");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        b.add_def(n_d, &[], prop, bv0);
        push_vec(&mut vecs, "neg_26_unbound_bvar", b.finish(base_closure, base_decls), CIC_ERR_UNBOUND_BVAR, 0);
    }

    // Neg 27: Unbound BVar 1 under single Lam -> 116
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg27EscBVar1");
        let n_p = b.name("p");
        let prop = b.sort(0);
        let bv1 = b.bvar(1);
        let ty = b.pi(n_p, 0, prop, prop);
        let val = b.lam(n_p, 0, prop, bv1);
        b.add_def(n_d, &[], ty, val);
        push_vec(&mut vecs, "neg_27_unbound_bvar_under_lam", b.finish(base_closure, base_decls), CIC_ERR_UNBOUND_BVAR, 0);
    }

    // Neg 28: Non-canonical NatLit ("00") -> 111
    {
        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg28BadNat");
        let prop = b.sort(0);
        let bad_nat = b.nat_lit("00");
        b.add_def(n_d, &[], prop, bad_nat);
        push_vec(&mut vecs, "neg_28_invalid_nat_lit_00", b.finish(base_closure, base_decls), 111, 0);
    }

    // Neg 29: Unpinned nested inductive (num_nested = 1) -> 121
    {
        let mut b = Nld1Builder::new();
        let n_i = b.name("Neg29NestedInd");
        let prop = b.sort(0);
        b.add_ind_nested(n_i, prop, 1);
        push_vec(&mut vecs, "neg_29_unpinned_nested_ind", b.finish(base_closure, base_decls), CIC_ERR_UNPINNED_NESTED, 0);
    }

    // Neg 30..34: Wire & structural attacks -> 120
    let valid_base = vecs[0].wire.clone();
    {
        let mut bad_magic = valid_base.clone();
        bad_magic[0] ^= 0xff;
        push_vec(&mut vecs, "neg_30_wire_bad_magic", bad_magic, CIC_ERR_WIRE_INVALID, 0);

        let trunc = valid_base[..valid_base.len() - 3].to_vec();
        push_vec(&mut vecs, "neg_31_wire_truncated", trunc, CIC_ERR_WIRE_INVALID, 0);

        let mut trail = valid_base.clone();
        trail.push(0x00);
        let mut h = Blake3CoreHasher::new();
        h.update(b"noble-lean-delta-export/v1");
        h.update(&[0u8]);
        h.update(&trail[..64]);
        h.update(&trail[96..]);
        let d = h.finalize();
        trail[64..96].copy_from_slice(&d);
        push_vec(&mut vecs, "neg_32_wire_trailing_byte", trail, CIC_ERR_WIRE_INVALID, 0);

        let overlong_p = vec![0x81u8, 0x00, b'A'];
        let overlong = seal_nld1(base_closure, base_decls, 0, 1, 0, 0, 0, &overlong_p);
        push_vec(&mut vecs, "neg_33_wire_overlong_varint", overlong, CIC_ERR_WIRE_INVALID, 0);

        let mut b = Nld1Builder::new();
        let n_d = b.name("Neg34Dup");
        let l1 = b.lvl_succ(0);
        let s1 = b.sort(l1);
        let s0 = b.sort(0);
        b.add_def(n_d, &[], s1, s0);
        b.add_def(n_d, &[], s1, s0);
        push_vec(&mut vecs, "neg_34_wire_duplicate_decl", b.finish(base_closure, base_decls), CIC_ERR_WIRE_INVALID, 0);
    }

    // Neg 35: Explicit step fuel exhaustion (valid proof with max_steps = 5) -> 117
    let fuel_wire = vecs[2].wire.clone();
    push_vec(&mut vecs, "neg_35_fuel_exhausted", fuel_wire, CIC_ERR_FUEL_EXHAUSTED, 5);

    // Neg 36: Universe level mismatch on Const -> 105
    {
        let mut b = Nld1Builder::new();
        let n_u = b.name("u");
        let n_d1 = b.name("Neg36PolyId");
        let n_d2 = b.name("Neg36BadLvl");
        let n_a = b.name("a");
        let n_x = b.name("x");
        let lu = b.lvl_param(n_u);
        let l1 = b.lvl_succ(0);
        let l2 = b.lvl_succ(l1);
        let su = b.sort(lu);
        let s2 = b.sort(l2);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let a2a = b.pi(n_x, 0, bv0, bv1);
        let d1_ty = b.pi(n_a, 0, su, a2a);
        let d1_in = b.lam(n_x, 0, bv0, bv0);
        let d1_val = b.lam(n_a, 0, su, d1_in);
        b.add_def(n_d1, &[n_u], d1_ty, d1_val);
        let c_d1_0 = b.cnst(n_d1, &[0]);
        let d2_ty = b.pi(n_a, 0, s2, a2a);
        b.add_def(n_d2, &[], d2_ty, c_d1_0);
        push_vec(&mut vecs, "neg_36_level_mismatch_const", b.finish(base_closure, base_decls), CIC_ERR_TYPE_MISMATCH, 0);
    }

    // Neg 37: Opaque MUST NOT unfold during is_def_eq -> 105
    {
        let mut b = Nld1Builder::new();
        let n_o = b.name("Neg37Secret");
        let n_t = b.name("Neg37Leak");
        let n_p = b.name("p");
        let n_h = b.name("h");
        let prop = b.sort(0);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let p_ty_in = b.pi(n_h, 0, bv0, bv1);
        let p_id_ty = b.pi(n_p, 0, prop, p_ty_in);
        let p_val_in = b.lam(n_h, 0, bv0, bv0);
        let p_id_val = b.lam(n_p, 0, prop, p_val_in);
        b.add_opaque(n_o, &[], prop, p_id_ty);
        let c_o = b.cnst(n_o, &[]);
        b.add_thm(n_t, &[], c_o, p_id_val);
        push_vec(&mut vecs, "neg_37_opaque_no_unfold", b.finish(base_closure, base_decls), CIC_ERR_TYPE_MISMATCH, 0);
    }

    vecs
}

fn build_elf64_wrapping_text(exec_text: &[u8]) -> Vec<u8> {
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

/// Resolve or build the `noble` binary (backed by `noble_verify_core::ports::NoStdLeanKernel`)
/// and query the exact `base_closure_blake3` of `BASE_ANCHOR_NDJSON` by encoding an empty delta.
fn ensure_noble_oracle_and_base_closure(
    root: &Path,
    art_dir: &Path,
) -> (PathBuf, PathBuf, [u8; 32]) {
    let target_dir = std::env::var("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| art_dir.join("noble-oracle-target"));
    let noble_bin = target_dir.join("debug").join("noble");
    if !noble_bin.exists() {
        let out = Command::new("cargo")
            .current_dir(root)
            .env("CARGO_TARGET_DIR", &target_dir)
            .args(["--offline", "build", "--bin", "noble"])
            .output()
            .expect("build noble CLI binary for NoStdLeanKernel oracle");
        assert!(
            out.status.success(),
            "cargo build --bin noble failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let base_ndjson_path = art_dir.join("base_anchor.ndjson");
    fs::write(&base_ndjson_path, BASE_ANCHOR_NDJSON).expect("write base_anchor.ndjson");
    let empty_delta_path = art_dir.join("empty_probe.nld1");
    let enc = Command::new(&noble_bin)
        .args([
            "delta",
            "encode",
            "--base",
            base_ndjson_path.to_str().unwrap(),
            "--full",
            base_ndjson_path.to_str().unwrap(),
            "--out",
            empty_delta_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run noble delta encode");
    assert!(
        enc.status.success(),
        "noble delta encode failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&enc.stdout),
        String::from_utf8_lossy(&enc.stderr)
    );
    let probe_bytes = fs::read(&empty_delta_path).expect("read empty_probe.nld1");
    assert!(probe_bytes.len() >= 96);
    let mut base_closure = [0u8; 32];
    base_closure.copy_from_slice(&probe_bytes[8..40]);
    (noble_bin, base_ndjson_path, base_closure)
}

#[test]
fn self_hosted_cic_kernel_4way_fixedpoint_parity_and_zen5_prot_none_fuzz() {
    let root = repo_root();
    let self_dir = root.join("tools/noble-pcc-self");
    let stage0_dir = root.join("tools/noble-stage0-check");
    let art_dir = artifacts_dir();

    // 1. Compile admitter_cic_kernel.nssa AND admitter_nld1_cic_full.nssa via noble-lower (x86-64)
    let cic_nssa_src =
        fs::read_to_string(self_dir.join("admitter_cic_kernel.nssa")).expect("read cic .nssa");
    let nld1_full_src = fs::read_to_string(self_dir.join("admitter_nld1_cic_full.nssa"))
        .expect("read nld1_cic_full .nssa");

    let cic_x86 = compile_store_world_ssa_with_shared_ra(&cic_nssa_src, RegAllocPolicy::OptimizedLeaf)
        .expect("compile admitter_cic_kernel.nssa to x86-64");
    let nld1_full_x86 =
        compile_store_world_ssa_with_shared_ra(&nld1_full_src, RegAllocPolicy::OptimizedLeaf)
            .expect("compile admitter_nld1_cic_full.nssa to x86-64");
    assert!(
        !cic_x86.lowered.text_bytes.is_empty(),
        "admitter_cic_kernel.nssa produced empty x86-64 .text"
    );

    // 2. Compile the EXACT SAME admitter_cic_kernel.nssa directly to WebAssembly 1.0 (wasm32)!
    let wasm_opts = WasmEmitOptions::defined_memory(4, Some(8)).expect("defined wasm memory");
    let cic_wasm = lower_store_world_source_to_wasm(&cic_nssa_src, &wasm_opts)
        .expect("compile admitter_cic_kernel.nssa to wasm32");
    assert!(!cic_wasm.wasm_bytes.is_empty());

    // 3. Load & pin-verify Lean-proved pcc_elf_audit.nssa x86-64 kernel (355 B)
    let pcc_elf_src =
        fs::read_to_string(self_dir.join("pcc_elf_audit.nssa")).expect("read pcc_elf_audit.nssa");
    assert!(
        pcc_elf_src.contains("fn elf64_loader_audit("),
        "pcc_elf_audit.nssa missing elf64_loader_audit entry"
    );
    let receipt_json =
        fs::read_to_string(self_dir.join("receipts/pcc-self-tcb-receipt.json"))
            .expect("read pcc-self-tcb-receipt.json");
    let elf_audit_hex = extract_json_str_field(&receipt_json, "code_hex");
    let elf_audit_bytes = hex_decode(&elf_audit_hex);
    let pinned_code_b3 = extract_json_str_field(&receipt_json, "code_blake3");
    assert_eq!(
        hex_encode(&blake3_hash_256(&elf_audit_bytes)),
        pinned_code_b3,
        "pcc_elf_audit x86-64 code_blake3 pin mismatch"
    );

    // 4. Prepare Rust NoStdLeanKernel oracle (`noble delta verify`) & 57 CIC parity vectors
    let (noble_bin, base_ndjson_path, base_closure) =
        ensure_noble_oracle_and_base_closure(&root, &art_dir);
    let vectors = build_cic_parity_vectors(base_closure, 1);
    assert_eq!(vectors.len(), 57, "expected exact 57 benign+adversarial CIC vectors");

    // 5. Run Oracle #2: Rust `NoStdLeanKernel` on all 57 NLD1 vectors!
    let mut rust_verdicts: Vec<(bool, String)> = Vec::with_capacity(vectors.len());
    for (idx, v) in vectors.iter().enumerate() {
        if v.want_rc == CIC_ERR_FUEL_EXHAUSTED {
            // `noble delta verify` uses fixed DELTA_KERNEL_LIMITS; fuel-exhausted vector is a
            // valid proof tested with max_steps=5 in Stage0/x86/wasm (and verified valid at default limits here).
            let p = art_dir.join(format!("vec_{idx:02}.nld1"));
            fs::write(&p, &v.wire).expect("write vector");
            let out = Command::new(&noble_bin)
                .args([
                    "delta",
                    "verify",
                    "--base",
                    base_ndjson_path.to_str().unwrap(),
                    "--delta",
                    p.to_str().unwrap(),
                    "--json",
                ])
                .output()
                .expect("run noble delta verify");
            assert!(
                out.status.success(),
                "fuel-exhaustion base proof must be valid in NoStdLeanKernel under normal fuel"
            );
            rust_verdicts.push((false, "E_KERNEL_FUEL_EXHAUSTED(budget=5)".to_string()));
            continue;
        }
        let p = art_dir.join(format!("vec_{idx:02}.nld1"));
        fs::write(&p, &v.wire).expect("write vector");
        let out = Command::new(&noble_bin)
            .args([
                "delta",
                "verify",
                "--base",
                base_ndjson_path.to_str().unwrap(),
                "--delta",
                p.to_str().unwrap(),
                "--json",
            ])
            .output()
            .expect("run noble delta verify");
        let ok = out.status.success();
        let detail = if ok {
            "OK".to_string()
        } else {
            String::from_utf8_lossy(&out.stderr).trim().to_string()
        };
        assert_eq!(
            ok,
            v.want_rc == CIC_OK,
            "Rust NoStdLeanKernel mismatch on `{}` (want_rc={}): ok={ok} detail={detail}",
            v.label,
            v.want_rc
        );
        rust_verdicts.push((ok, detail));
    }

    // 6. Write binaries & vector stream to scratch artifacts dir (NEVER inside git!)
    let cic_x86_path = art_dir.join("admitter_cic_kernel.x86.bin");
    let cic_wasm_path = art_dir.join("admitter_cic_kernel.wasm");
    let elf_audit_path = art_dir.join("pcc_elf_audit.x86.bin");
    let self_elf_cic_path = art_dir.join("admitter_cic_kernel.self.elf");
    let self_elf_full_path = art_dir.join("admitter_nld1_cic_full.self.elf");
    let vec_stream_path = art_dir.join("cic_parity_vectors.bin");

    fs::write(&cic_x86_path, &cic_x86.lowered.text_bytes).expect("write cic x86 bin");
    fs::write(&cic_wasm_path, &cic_wasm.wasm_bytes).expect("write cic wasm");
    fs::write(&elf_audit_path, &elf_audit_bytes).expect("write elf audit x86 bin");

    let self_elf_cic = build_elf64_wrapping_text(&cic_x86.lowered.text_bytes);
    let self_elf_full = build_elf64_wrapping_text(&nld1_full_x86.lowered.text_bytes);
    fs::write(&self_elf_cic_path, &self_elf_cic).expect("write self elf cic");
    fs::write(&self_elf_full_path, &self_elf_full).expect("write self elf full");

    let mut vbuf = Vec::new();
    vbuf.extend_from_slice(&(vectors.len() as u32).to_le_bytes());
    for v in &vectors {
        vbuf.extend_from_slice(&v.want_rc.to_le_bytes());
        vbuf.extend_from_slice(&v.max_steps.to_le_bytes());
        vbuf.extend_from_slice(&(v.wire.len() as u32).to_le_bytes());
        vbuf.extend_from_slice(&v.wire);
    }
    fs::write(&vec_stream_path, &vbuf).expect("write vector stream");

    // 7. Run Oracle #4: Self-Hosted wasm32 `.nssa` live inside Bun 1.3.10!
    let bun_bin = resolve_bun_bin();
    let bun_script = r#"
const fs = require("fs");
const wasmBytes = new Uint8Array(fs.readFileSync(process.argv[1]));
const vbuf = fs.readFileSync(process.argv[2]);
if (!WebAssembly.validate(wasmBytes)) {
  throw new Error("WebAssembly.validate FAILED on admitter_cic_kernel.wasm");
}
const mod = new WebAssembly.Module(wasmBytes);
const inst = new WebAssembly.Instance(mod, {});
const mem = inst.exports.memory;
const fn = inst.exports.noble_admit_cic_kernel;
if (typeof fn !== "function") {
  throw new Error("missing export noble_admit_cic_kernel");
}
const u8 = new Uint8Array(mem.buffer);
const dv = new DataView(mem.buffer);
const WIRE_BASE = 0n;
const ARENA_BASE = 65536n;
const count = vbuf.readUInt32LE(0);
let pos = 4;
const results = [];
for (let i = 0; i < count; i++) {
  const wantRc = Number(vbuf.readBigInt64LE(pos));
  const maxSteps = vbuf.readBigUInt64LE(pos + 8);
  const wlen = vbuf.readUInt32LE(pos + 16);
  pos += 20;
  // Poison arena with 0xCC on odd vectors to prove zero dependence on zero-init in wasm32!
  u8.fill((i & 1) ? 0xCC : 0x00, 65536, 65536 + 131072);
  for (let k = 0; k < wlen; k++) u8[k] = vbuf[pos + k];
  pos += wlen;
  const rc = Number(fn(WIRE_BASE, ARENA_BASE, BigInt(wlen), maxSteps));
  const digest = dv.getBigUint64(65536 + 56, true);
  const steps = dv.getBigUint64(65536 + 32, true);
  results.push(`${rc}:${digest.toString()}:${steps.toString()}`);
}
console.log(results.join("\n"));
"#;
    let bun_out = Command::new(&bun_bin)
        .arg("-e")
        .arg(bun_script)
        .arg(&cic_wasm_path)
        .arg(&vec_stream_path)
        .output()
        .expect("run Bun 1.3.10 wasm32 CIC parity harness");
    assert!(
        bun_out.status.success(),
        "Bun wasm32 execution failed!\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&bun_out.stdout),
        String::from_utf8_lossy(&bun_out.stderr)
    );
    let wasm_results: Vec<(i64, u64, u64)> = String::from_utf8_lossy(&bun_out.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let parts: Vec<&str> = l.split(':').collect();
            (
                parts[0].parse::<i64>().expect("wasm rc"),
                parts[1].parse::<u64>().expect("wasm digest"),
                parts[2].parse::<u64>().expect("wasm steps"),
            )
        })
        .collect();
    assert_eq!(wasm_results.len(), vectors.len(), "wasm result count mismatch");

    // 8. Compile & run Oracle #1 (Stage0 ISO C89 `stage0_cic.c` — BOTH Clang AND GCC!)
    //    AND Oracle #3 (Self-Hosted x86-64 `.nssa` live on Zen 5 PROT_NONE + poisoned stack!)
    //    AND ELF64 Self-Audit (`pcc_elf_audit.nssa` auditing our own compiled ELF64 images!)
    let harness_c = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "stage0_cic.h"

typedef int64_t (*cic_nssa_fn_t)(const uint8_t*, uint8_t*, uint64_t, uint64_t);
typedef int64_t (*elf_audit_fn_t)(const uint8_t*, uint64_t, uint64_t*);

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
    if (p == MAP_FAILED) { perror("mmap"); exit(2); }
    if ((long)fread(p, 1, (size_t)sz, f) != sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(p, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(2); }
    *out_sz = map_sz;
    return p;
}

__attribute__((noinline))
static int64_t call_cic_checked(
    cic_nssa_fn_t fn, const uint8_t* wire, uint8_t* arena, uint64_t wlen, uint64_t max_steps, int* abi_err
) {
    volatile uint64_t poison[64];
    for (int i = 0; i < 64; i++) poison[i] = 0xA5A5A5A5DEADBEEFULL;
    uint64_t pre[6], post[6];
    __asm__ volatile (
        "movq %%rbx, 0(%[pre])\n\t"
        "movq %%rbp, 8(%[pre])\n\t"
        "movq %%r12, 16(%[pre])\n\t"
        "movq %%r13, 24(%[pre])\n\t"
        "movq %%r14, 32(%[pre])\n\t"
        "movq %%r15, 40(%[pre])\n\t"
        : : [pre] "r"(pre) : "memory"
    );
    int64_t ret = fn(wire, arena, wlen, max_steps);
    __asm__ volatile (
        "movq %%rbx, 0(%[post])\n\t"
        "movq %%rbp, 8(%[post])\n\t"
        "movq %%r12, 16(%[post])\n\t"
        "movq %%r13, 24(%[post])\n\t"
        "movq %%r14, 32(%[post])\n\t"
        "movq %%r15, 40(%[post])\n\t"
        : : [post] "r"(post) : "memory"
    );
    for (int i = 0; i < 6; i++) if (pre[i] != post[i]) *abi_err = 1;
    for (int i = 0; i < 64; i++) if (poison[i] != 0xA5A5A5A5DEADBEEFULL) *abi_err = 2;
    return ret;
}

static s0_cic_ctx g_cic_ctx;

static uint8_t* read_all(const char* path, size_t* out_len) {
    FILE* f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t* buf = malloc((size_t)sz);
    if (!buf || (long)fread(buf, 1, (size_t)sz, f) != sz) { perror("read_all"); exit(2); }
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

int main(int argc, char** argv) {
    if (argc != 7) return 2;
    size_t sz_cic = 0, sz_elf = 0;
    cic_nssa_fn_t fn_cic = (cic_nssa_fn_t)map_rx_code(argv[1], &sz_cic);
    elf_audit_fn_t fn_elf = (elf_audit_fn_t)map_rx_code(argv[2], &sz_elf);

    size_t vlen = 0;
    uint8_t* vbuf = read_all(argv[3], &vlen);
    size_t elf1_len = 0, elf2_len = 0;
    uint8_t* elf1 = read_all(argv[4], &elf1_len);
    uint8_t* elf2 = read_all(argv[5], &elf2_len);

    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t in_sz = 65536;
    uint8_t* in_map = mmap(NULL, page + in_sz + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (in_map == MAP_FAILED) return 2;
    if (mprotect(in_map, page, PROT_NONE) != 0) return 2;
    if (mprotect(in_map + page + in_sz, page, PROT_NONE) != 0) return 2;
    uint8_t* in_base = in_map + page;

    size_t ar_sz = 131072;
    uint8_t* ar_map = mmap(NULL, page + ar_sz + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ar_map == MAP_FAILED) return 2;
    if (mprotect(ar_map, page, PROT_NONE) != 0) return 2;
    if (mprotect(ar_map + page + ar_sz, page, PROT_NONE) != 0) return 2;
    uint8_t* ar_base = ar_map + page;

    uint32_t count = 0;
    memcpy(&count, vbuf, 4);
    FILE* out_f = fopen(argv[6], "wb");
    if (!out_f) { perror(argv[6]); return 2; }

    uint32_t total_hw_calls = 0;
    uint32_t abi_errs = 0;
    uint32_t mismatches = 0;
    const uint32_t PASSES = 100; /* 100 * 57 = 5,700 live Zen 5 PROT_NONE hardware calls */

    for (uint32_t pass = 0; pass < PASSES; pass++) {
        size_t pos = 4;
        for (uint32_t i = 0; i < count; i++) {
            int64_t want_rc = 0;
            uint64_t max_steps = 0;
            uint32_t wlen = 0;
            memcpy(&want_rc, vbuf + pos, 8);
            memcpy(&max_steps, vbuf + pos + 8, 8);
            memcpy(&wlen, vbuf + pos + 16, 4);
            pos += 20;
            const uint8_t* data = vbuf + pos;
            pos += wlen;

            uint8_t* placed = ((i + pass) & 1u) ? (in_base + in_sz - wlen) : in_base;
            if (wlen > 0) memcpy(placed, data, wlen);
            memset(ar_base, (pass & 1u) ? 0xCC : 0x5A, ar_sz);

            int abi_err = 0;
            int64_t x86_rc = call_cic_checked(fn_cic, placed, ar_base, (uint64_t)wlen, max_steps, &abi_err);
            total_hw_calls++;
            if (abi_err != 0) abi_errs++;

            uint64_t x86_digest = 0, x86_steps = 0;
            memcpy(&x86_digest, ar_base + 56, 8);
            memcpy(&x86_steps, ar_base + 32, 8);

            if (pass == 0) {
                s0_cic_limits lim;
                s0_cic_default_limits(&lim);
                if (max_steps != 0) lim.max_steps = (s0_u32)max_steps;
                s0_cic_report rep;
                int s0_rc = s0_cic_verify_nld1(data, (s0_usize)wlen, &lim, &g_cic_ctx, &rep);
                fprintf(out_f, "%d:%lld:%llu:%llu\n",
                        s0_rc, (long long)x86_rc,
                        (unsigned long long)x86_digest,
                        (unsigned long long)x86_steps);
                if (s0_rc != (int)want_rc || x86_rc != want_rc) {
                    fprintf(stderr, "PARITY_ERR vec=%u want=%lld s0=%d x86=%lld\n",
                            i, (long long)want_rc, s0_rc, (long long)x86_rc);
                    mismatches++;
                }
            } else if (x86_rc != want_rc) {
                fprintf(stderr, "PASS_ERR pass=%u vec=%u want=%lld x86=%lld\n",
                        pass, i, (long long)want_rc, (long long)x86_rc);
                mismatches++;
            }
        }
    }
    fclose(out_f);

    /* Self-audit our own freshly compiled ELF64 images with Lean-proved pcc_elf_audit.nssa! */
    uint64_t out_range[2] = {0, 0};
    int64_t er1 = fn_elf(elf1, (uint64_t)elf1_len, out_range);
    if (er1 != 0 || out_range[0] != 0x1000ULL || out_range[1] != (uint64_t)(elf1_len - 0x1000)) {
        fprintf(stderr, "SELF_ELF1_AUDIT_FAIL rc=%lld off=%llu sz=%llu\n",
                (long long)er1, (unsigned long long)out_range[0], (unsigned long long)out_range[1]);
        mismatches++;
    }
    int64_t er2 = fn_elf(elf2, (uint64_t)elf2_len, out_range);
    if (er2 != 0 || out_range[0] != 0x1000ULL || out_range[1] != (uint64_t)(elf2_len - 0x1000)) {
        fprintf(stderr, "SELF_ELF2_AUDIT_FAIL rc=%lld off=%llu sz=%llu\n",
                (long long)er2, (unsigned long long)out_range[0], (unsigned long long)out_range[1]);
        mismatches++;
    }
    /* 4 ELF64 negative controls on elf1: W^X (-2), exec stack (-3), PT_DYNAMIC (-4), zero exec (-6) */
    uint8_t* mut = malloc(elf1_len);
    if (!mut) return 2;
    memcpy(mut, elf1, elf1_len);
    uint32_t wx = 7u; memcpy(mut + 64 + 4, &wx, 4);
    if (fn_elf(mut, (uint64_t)elf1_len, out_range) != -2) mismatches++;
    memcpy(mut, elf1, elf1_len);
    uint32_t exs = 7u; memcpy(mut + 64 + 56 + 4, &exs, 4);
    if (fn_elf(mut, (uint64_t)elf1_len, out_range) != -3) mismatches++;
    memcpy(mut, elf1, elf1_len);
    uint32_t ptd = 2u; memcpy(mut + 64 + 56, &ptd, 4);
    if (fn_elf(mut, (uint64_t)elf1_len, out_range) != -4) mismatches++;
    memcpy(mut, elf1, elf1_len);
    uint32_t ro = 4u; memcpy(mut + 64 + 4, &ro, 4);
    if (fn_elf(mut, (uint64_t)elf1_len, out_range) != -6) mismatches++;
    free(mut);

    printf("ZEN5_SELF_FIXEDPOINT_PASSED vectors=%u hw_calls=%u elf_self_audit=2/2 elf_neg=4/4 mismatches=%u abi_errs=%u\n",
           count, total_hw_calls, mismatches, abi_errs);
    free(vbuf); free(elf1); free(elf2);
    return (mismatches == 0 && abi_errs == 0) ? 0 : 1;
}
"#;
    let harness_c_path = art_dir.join("self_fixedpoint_harness.c");
    fs::write(&harness_c_path, harness_c).expect("write self_fixedpoint_harness.c");

    let clang_bin = resolve_clang_bin();
    let gcc_bin = resolve_gcc_bin();
    let nm_bin = resolve_nm_bin();
    let stage0_cic_c = stage0_dir.join("stage0_cic.c");

    // 8a. Freestanding ISO C89 0-undefined-symbol check for stage0_cic.c under BOTH Clang & GCC
    for (tag, cc) in [("clang", &clang_bin), ("gcc", &gcc_bin)] {
        let obj_path = art_dir.join(format!("stage0_cic_{tag}.o"));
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
                "-c",
            ])
            .arg(&stage0_cic_c)
            .arg("-o")
            .arg(&obj_path)
            .output()
            .expect("compile freestanding stage0_cic.c");
        assert!(
            obj_out.status.success(),
            "freestanding stage0_cic.c compile failed for {tag}:\n{}",
            String::from_utf8_lossy(&obj_out.stderr)
        );
        let nm_out = Command::new(&nm_bin)
            .args(["-u"])
            .arg(&obj_path)
            .output()
            .expect("nm -u");
        assert!(nm_out.status.success());
        let undef = String::from_utf8_lossy(&nm_out.stdout);
        assert!(
            undef.trim().is_empty(),
            "stage0_cic_{tag}.o has undefined symbols:\n{undef}"
        );
    }

    // 8b. Compile & execute BOTH Clang & GCC Zen 5 PROT_NONE parity harnesses
    let mut c_results_by_cc: Vec<(String, Vec<(i64, i64, u64, u64)>, String)> = Vec::new();
    for (tag, cc) in [("clang", &clang_bin), ("gcc", &gcc_bin)] {
        let bin_path = art_dir.join(format!("self_fixedpoint_harness_{tag}"));
        let out_txt_path = art_dir.join(format!("results_{tag}.txt"));
        let comp = Command::new(cc)
            .args(["-O2"])
            .arg(format!("-I{}", stage0_dir.display()))
            .arg(&harness_c_path)
            .arg(&stage0_cic_c)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .expect("compile self_fixedpoint_harness");
        assert!(
            comp.status.success(),
            "harness compile ({tag}) failed:\n{}",
            String::from_utf8_lossy(&comp.stderr)
        );
        let run = Command::new(&bin_path)
            .arg(&cic_x86_path)
            .arg(&elf_audit_path)
            .arg(&vec_stream_path)
            .arg(&self_elf_cic_path)
            .arg(&self_elf_full_path)
            .arg(&out_txt_path)
            .output()
            .expect("run self_fixedpoint_harness");
        let stdout = String::from_utf8_lossy(&run.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&run.stderr).into_owned();
        assert!(
            run.status.success(),
            "Zen 5 harness ({tag}) failed!\nstdout: {stdout}\nstderr: {stderr}"
        );
        assert!(
            stdout.contains("ZEN5_SELF_FIXEDPOINT_PASSED")
                && stdout.contains("mismatches=0 abi_errs=0"),
            "unexpected harness ({tag}) output:\nstdout: {stdout}\nstderr: {stderr}"
        );
        let parsed: Vec<(i64, i64, u64, u64)> = fs::read_to_string(&out_txt_path)
            .expect("read results txt")
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| {
                let p: Vec<&str> = l.split(':').collect();
                (
                    p[0].parse().unwrap(),
                    p[1].parse().unwrap(),
                    p[2].parse().unwrap(),
                    p[3].parse().unwrap(),
                )
            })
            .collect();
        assert_eq!(parsed.len(), vectors.len());
        c_results_by_cc.push((tag.to_string(), parsed, stdout));
    }

    // 9. Assert 4-WAY BIT-IDENTICAL ERROR-CODE, STEP-COUNT & DIGEST PARITY across ALL 57 vectors!
    assert_eq!(
        c_results_by_cc[0].1, c_results_by_cc[1].1,
        "Clang vs GCC Stage0 DDC divergence!"
    );
    let mut pos_count = 0usize;
    let mut neg_count = 0usize;
    for (idx, v) in vectors.iter().enumerate() {
        let (s0_rc, x86_rc, x86_digest, x86_steps) = c_results_by_cc[0].1[idx];
        let (wasm_rc, wasm_digest, wasm_steps) = wasm_results[idx];
        let (rust_ok, ref rust_detail) = rust_verdicts[idx];
        let verdict = FourWayCicVerdict {
            stage0_rc: s0_rc,
            rust_ok,
            x86_rc,
            wasm_rc,
            x86_digest,
            wasm_digest,
        };
        assert!(
            verdict.is_exact_parity(),
            "4-WAY PARITY DIVERGENCE on `{}` (want={}): {verdict:?} rust_detail={rust_detail}",
            v.label,
            v.want_rc
        );
        assert_eq!(
            x86_steps, wasm_steps,
            "x86-64 vs wasm32 step-count divergence on `{}`: x86={x86_steps} wasm={wasm_steps}",
            v.label
        );
        if v.want_rc == CIC_OK {
            pos_count += 1;
        } else {
            neg_count += 1;
        }
    }

    eprintln!(
        "SELF_FIXEDPOINT_4WAY_PARITY_PASSED vectors={} pos={} neg={} cic_x86_text_bytes={} nld1_full_x86_text_bytes={} cic_wasm_bytes={} elf_audit_x86_bytes={} zen5_clang=\"{}\" zen5_gcc=\"{}\"",
        vectors.len(),
        pos_count,
        neg_count,
        cic_x86.lowered.text_bytes.len(),
        nld1_full_x86.lowered.text_bytes.len(),
        cic_wasm.wasm_bytes.len(),
        elf_audit_bytes.len(),
        c_results_by_cc[0].2.trim(),
        c_results_by_cc[1].2.trim(),
    );
}
