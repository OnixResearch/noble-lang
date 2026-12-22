#![forbid(unsafe_code)]
//! Canonical Verus-Backed `#![no_std]` `.npkg` v3 Admission Core (`canonical_admit_core`).
//!
//! Unifies the Verus-verified `#![no_std]` admission pipeline across `noble-verify-core`,
//! `noble-witness-check`, `noble-verify-abi`, and bare-metal `noble-pcc-self` directly over
//! `noble-pcc-elf-core`'s Verus-verified primitives:
//! - `elf64_loader` + `nld1_nfat_core` + `npkg_header_core` (via [`verify_npkg_v3_structural_bytes`])
//! - `pqc_lms_core` + `DEV_CI_LMS_PUBKEY_BLAKE3` firewall (via [`verify_npkg_v3_auth`])
//! - `lean_kernel_ind_core::driver::{check_decl_fuel_driver, check_theorem_fuel_driver, verify_export_delta_driver}`
//!
//! Security & Gate 17 invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` wildcards.
//! - Never mints [`noble_verify_core::npkg_v3_core::NpkgV3Admitted`] or [`noble_verify_core::npkg_v3_core::SealPermit`]:
//!   after completing Verus-driver replay + statement binding, returns
//!   [`CanonicalAdmitCoreOutcome::ReplayedAwaitingCodeBinding`] (`E_NPKG_V3_BINDING_REQUIRED`)
//!   matching `noble-pcc-self::canonical_admit_core` 1-to-1; code-bound execution admission
//!   flows exclusively through [`noble_verify_core::npkg_v3_core::verify_npkg_v3_and_admit`].

use alloc::{
    borrow::ToOwned,
    collections::BTreeMap,
    format,
    string::String,
    vec,
    vec::Vec,
};

use noble_pcc_elf_core::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use noble_pcc_elf_core::lean_kernel_ind_core::driver::{
    check_decl_fuel_driver, check_theorem_fuel_driver, verify_export_delta_driver, CicDeclEntry,
    CicEnvConfig, CicExprKind, CicExprNode, DriverDeclKind, DriverLimits, TargetRootPolicy,
    VerifiedDeclSummary, VerifiedDeltaReceipt, AXIOM_BIT_CLASSICAL_CHOICE, AXIOM_BIT_PROPEXT,
    AXIOM_BIT_QUOT_SOUND,
};
use noble_pcc_elf_core::lean_kernel_level_core::{
    level_node_imax, level_node_max, level_node_param, level_node_succ, LevelNode, LevelNodeKind,
};
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;

use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, BinaryDeltaExport, DeltaDecl, DeltaExpr, DeltaLevel,
    MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::npkg_core::{NpkgAuthVerdict, NpkgCoreIsaProfile};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_auth, verify_npkg_v3_structural_bytes, NpkgV3Auth, NpkgV3Error,
    NpkgV3ErrorKind, NpkgV3StructuralView, E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_core::option_b_dag::ExportDeclKind;

const CANONICAL_LVL_DIGEST_DOMAIN: &[u8] = b"noble-pcc-self-lvl/v1\0";
const CANONICAL_STMT_DIGEST_DOMAIN: &[u8] = b"noble-pcc-self-stmt/v1";

/// Verus-driver base environment checkpoint for [`canonical_admit_core`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalVerusBaseCheckpoint<'a> {
    pub base_closure_blake3: [u8; 32],
    pub base_decl_count: u32,
    pub base_permitted_axiom_mask: u8,
    pub base_levels: &'a [LevelNode],
    pub base_exprs: &'a [CicExprNode],
    pub base_env: &'a [CicDeclEntry],
    pub base_decl_names: &'a BTreeMap<String, u32>,
    pub env_cfg: CicEnvConfig,
}

/// Policy for [`canonical_admit_core`] Verus-backed replay.
#[derive(Clone, Copy)]
pub struct CanonicalAdmitCorePolicy<'a> {
    pub base_checkpoint: &'a CanonicalVerusBaseCheckpoint<'a>,
    pub expected_statements: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    pub limits: DriverLimits,
    pub fuel: u32,
}

/// Per-symbol Verus-driver replay receipt produced by [`canonical_admit_core`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalSymbolReplayReceipt {
    symbol_name: String,
    isa_profile: NpkgCoreIsaProfile,
    target_root: String,
    spec_id: [u8; 32],
    artifact_blake3: [u8; 32],
    nld1_blake3: [u8; 32],
    canonical_stmt_blake3: [u8; 32],
    delta_receipt: VerifiedDeltaReceipt,
}

impl CanonicalSymbolReplayReceipt {
    pub fn symbol_name(&self) -> &str { &self.symbol_name }
    pub const fn isa_profile(&self) -> NpkgCoreIsaProfile { self.isa_profile }
    pub fn target_root(&self) -> &str { &self.target_root }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn nld1_blake3(&self) -> &[u8; 32] { &self.nld1_blake3 }
    pub const fn canonical_stmt_blake3(&self) -> &[u8; 32] { &self.canonical_stmt_blake3 }
    pub const fn delta_receipt(&self) -> &VerifiedDeltaReceipt { &self.delta_receipt }
}

/// Closed outcome of [`canonical_admit_core`] (honest: never escalates to admitted without C1/C2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonicalAdmitCoreOutcome<'a> {
    /// Every symbol replayed via Verus `check_decl_fuel_driver` + `check_theorem_fuel_driver`
    /// + `verify_export_delta_driver` and matched the consumer's canonical statement digest;
    /// code binding must be discharged through `verify_npkg_v3_and_admit` (`E_NPKG_V3_BINDING_REQUIRED`).
    ReplayedAwaitingCodeBinding {
        code: &'static str,
        structure: NpkgV3StructuralView<'a>,
        auth_verdict: NpkgAuthVerdict,
        replayed_symbols: Vec<CanonicalSymbolReplayReceipt>,
        is_independent_kernel_verified: bool,
    },
    /// Consumer `expected_statements` was missing or incomplete (`E_NPKG_V3_UNBOUND_STATEMENT`).
    UnboundStatementRejected {
        code: &'static str,
        reason: String,
        is_independent_kernel_verified: bool,
    },
}

fn is_forbidden_native_const(name: &str) -> bool {
    matches!(name, "sorryAx" | "Lean.ofReduceBool" | "Lean.ofReduceNat" | "Lean.trustCompiler")
}

fn is_reserved_axiom_carrier(name: &str) -> bool {
    matches!(name, "Quot" | "Quot.mk" | "Quot.lift" | "Quot.ind" | "Eq" | "Eq.refl" | "Iff" | "Nonempty")
}

fn map_decl_kind(kind: ExportDeclKind) -> DriverDeclKind {
    match kind {
        ExportDeclKind::Axiom => DriverDeclKind::Axiom,
        ExportDeclKind::Def => DriverDeclKind::Def,
        ExportDeclKind::Thm => DriverDeclKind::Thm,
        ExportDeclKind::Opaque => DriverDeclKind::Opaque,
        ExportDeclKind::Quot => DriverDeclKind::Quot,
        ExportDeclKind::Ind => DriverDeclKind::Ind,
        ExportDeclKind::Ctor => DriverDeclKind::Ctor,
        ExportDeclKind::Rec => DriverDeclKind::Rec,
    }
}

/// Compute the canonical domain-separated BLAKE3-256 digest of `expr_id` in `delta`,
/// bit-for-bit identical to `noble_pcc_self::nld1_cic::compute_canonical_expr_blake3`.
pub fn compute_canonical_delta_expr_blake3(delta: &BinaryDeltaExport, expr_id: u32) -> [u8; 32] {
    fn hash_str(h: &mut Blake3CoreHasher, s: &str) {
        h.update(&(s.len() as u32).to_le_bytes());
        h.update(s.as_bytes());
    }
    let exprs = delta.exprs();
    if (expr_id as usize) >= exprs.len() {
        return [0u8; 32];
    }
    let levels = delta.levels();
    let mut lm = Vec::with_capacity(levels.len() + 1);
    lm.push(blake3_hash_256(b"noble-pcc-self-lvl/v1\0\0"));
    for &lvl in levels {
        let mut h = Blake3CoreHasher::new();
        h.update(CANONICAL_LVL_DIGEST_DOMAIN);
        match lvl {
            DeltaLevel::Succ(a) => {
                h.update(&[LevelNodeKind::Succ as u8 + 1]);
                h.update(&lm[a as usize]);
            }
            DeltaLevel::Max(a, b) => {
                h.update(&[LevelNodeKind::Max as u8 + 1]);
                h.update(&lm[a as usize]);
                h.update(&lm[b as usize]);
            }
            DeltaLevel::IMax(a, b) => {
                h.update(&[LevelNodeKind::IMax as u8 + 1]);
                h.update(&lm[a as usize]);
                h.update(&lm[b as usize]);
            }
            DeltaLevel::Param(nm) => {
                h.update(&[LevelNodeKind::Param as u8 + 1]);
                hash_str(&mut h, &delta.display_name(nm));
            }
        }
        lm.push(h.finalize());
    }
    let strings = delta.strings();
    let mut em: Vec<[u8; 32]> = Vec::with_capacity(expr_id as usize + 1);
    for ex in &exprs[..=expr_id as usize] {
        let mut h = Blake3CoreHasher::new();
        h.update(CANONICAL_STMT_DIGEST_DOMAIN);
        h.update(&[0u8]);
        match ex {
            DeltaExpr::BVar(v) => {
                h.update(&[0]);
                h.update(&v.to_le_bytes());
            }
            DeltaExpr::Sort(l) => {
                h.update(&[1]);
                h.update(&lm[*l as usize]);
            }
            DeltaExpr::Const { name, us } => {
                h.update(&[2]);
                hash_str(&mut h, &delta.display_name(*name));
                h.update(&(us.len() as u32).to_le_bytes());
                for &u in us {
                    h.update(&lm[u as usize]);
                }
            }
            DeltaExpr::App { fn_expr, arg_expr } => {
                h.update(&[3]);
                h.update(&em[*fn_expr as usize]);
                h.update(&em[*arg_expr as usize]);
            }
            DeltaExpr::Lam {
                binder_name: _,
                binder_info,
                ty,
                body,
            } => {
                h.update(&[4, *binder_info]);
                h.update(&em[*ty as usize]);
                h.update(&em[*body as usize]);
            }
            DeltaExpr::ForallE {
                binder_name: _,
                binder_info,
                ty,
                body,
            } => {
                h.update(&[5, *binder_info]);
                h.update(&em[*ty as usize]);
                h.update(&em[*body as usize]);
            }
            DeltaExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep,
            } => {
                h.update(&[6, u8::from(*nondep)]);
                h.update(&em[*ty as usize]);
                h.update(&em[*val as usize]);
                h.update(&em[*body as usize]);
            }
            DeltaExpr::NatLit(si) => {
                h.update(&[7]);
                hash_str(&mut h, &strings[*si as usize]);
            }
            DeltaExpr::StrLit(si) => {
                h.update(&[8]);
                hash_str(&mut h, &strings[*si as usize]);
            }
            DeltaExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                h.update(&[9]);
                hash_str(&mut h, &delta.display_name(*type_name));
                h.update(&idx.to_le_bytes());
                h.update(&em[*struct_expr as usize]);
            }
        }
        em.push(h.finalize());
    }
    em[expr_id as usize]
}

fn check_delta_decls_acyclic(delta: &BinaryDeltaExport) -> Result<(), NpkgV3Error> {
    let decls = delta.decls();
    let exprs = delta.exprs();
    let n = decls.len();
    let mut name_map = BTreeMap::new();
    for (idx, d) in decls.iter().enumerate() {
        let rendered = delta.display_name(d.name);
        name_map.insert(blake3_hash_256(rendered.as_bytes()), idx);
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (d_idx, d) in decls.iter().enumerate() {
        if !matches!(
            d.kind,
            ExportDeclKind::Def | ExportDeclKind::Thm | ExportDeclKind::Opaque
        ) {
            continue;
        }
        let mut stack = vec![d.type_expr];
        if let Some(v) = d.value_expr {
            stack.push(v);
        }
        let mut seen = vec![false; exprs.len()];
        while let Some(e) = stack.pop() {
            if seen[e as usize] {
                continue;
            }
            seen[e as usize] = true;
            match &exprs[e as usize] {
                DeltaExpr::Const { name, us: _ } => {
                    let rendered = delta.display_name(*name);
                    if is_forbidden_native_const(&rendered) {
                        return Err(NpkgV3Error::new(
                            NpkgV3ErrorKind::ReplayFailed,
                            format!("forbidden native const `{rendered}`"),
                        ));
                    }
                    if let Some(&tgt) = name_map.get(&blake3_hash_256(rendered.as_bytes())) {
                        if matches!(
                            decls[tgt].kind,
                            ExportDeclKind::Def | ExportDeclKind::Thm | ExportDeclKind::Opaque
                        ) {
                            if tgt == d_idx {
                                return Err(NpkgV3Error::new(
                                    NpkgV3ErrorKind::ReplayFailed,
                                    "self-referential NLD1 cycle",
                                ));
                            }
                            adj[d_idx].push(tgt);
                        }
                    }
                }
                DeltaExpr::App { fn_expr, arg_expr } => {
                    stack.push(*fn_expr);
                    stack.push(*arg_expr);
                }
                DeltaExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                }
                | DeltaExpr::ForallE {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                } => {
                    stack.push(*ty);
                    stack.push(*body);
                }
                DeltaExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                } => {
                    stack.push(*ty);
                    stack.push(*val);
                    stack.push(*body);
                }
                DeltaExpr::Proj {
                    type_name: _,
                    idx: _,
                    struct_expr,
                } => stack.push(*struct_expr),
                DeltaExpr::BVar(_)
                | DeltaExpr::Sort(_)
                | DeltaExpr::NatLit(_)
                | DeltaExpr::StrLit(_) => {}
            }
        }
    }
    let mut color = vec![0u8; n];
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        let mut dfs = vec![(start, 0usize)];
        color[start] = 1;
        while let Some((u, ei)) = dfs.last_mut() {
            let uv = *u;
            if *ei < adj[uv].len() {
                let v = adj[uv][*ei];
                *ei += 1;
                if color[v] == 1 {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ReplayFailed,
                        "NLD1 decl cycle",
                    ));
                }
                if color[v] == 0 {
                    color[v] = 1;
                    dfs.push((v, 0));
                }
            } else {
                color[uv] = 2;
                dfs.pop();
            }
        }
    }
    Ok(())
}

fn verify_permitted_axiom_shape(
    delta: &BinaryDeltaExport,
    name_str: &str,
    decl: &DeltaDecl,
) -> Result<u8, NpkgV3Error> {
    let exprs = delta.exprs();
    let levels = delta.levels();
    let is_sort0 = |id: u32| matches!(exprs.get(id as usize), Some(DeltaExpr::Sort(0)));
    let is_bvar = |id: u32, want: u64| {
        matches!(exprs.get(id as usize), Some(&DeltaExpr::BVar(v)) if v == want)
    };
    let is_succ0 = |lid: u32| {
        lid > 0
            && matches!(
                levels.get((lid - 1) as usize),
                Some(DeltaLevel::Succ(0))
            )
    };
    let is_param = |lid: u32, lp: u32| {
        lid > 0
            && matches!(
                levels.get((lid - 1) as usize),
                Some(&DeltaLevel::Param(p)) if p == lp
            )
    };
    let is_const1 = |id: u32, want: &str, lp: u32| {
        matches!(
            exprs.get(id as usize),
            Some(DeltaExpr::Const { name, us }) if us.len() == 1 && is_param(us[0], lp) && delta.display_name(*name) == want
        )
    };
    let as_app = |id: u32| match exprs.get(id as usize) {
        Some(&DeltaExpr::App { fn_expr, arg_expr }) => Some((fn_expr, arg_expr)),
        _ => None,
    };
    let as_pi = |id: u32, want_bi: u8| match exprs.get(id as usize) {
        Some(&DeltaExpr::ForallE {
            binder_name: _,
            binder_info,
            ty,
            body,
        }) if binder_info == want_bi => Some((ty, body)),
        _ => None,
    };
    let is_quot_mk = |id: u32, lp: u32, arg_bv: u64| -> bool {
        let Some((f0, a0)) = as_app(id) else { return false };
        let Some((f1, a1)) = as_app(f0) else { return false };
        let Some((f2, a2)) = as_app(f1) else { return false };
        is_bvar(a0, arg_bv) && is_bvar(a1, 3) && is_bvar(a2, 4) && is_const1(f2, "Quot.mk", lp)
    };
    match name_str {
        "propext" if decl.level_params.is_empty() => {
            let Some((ta, tb, tiff, beq)) = as_pi(decl.type_expr, 1).and_then(|(ta, ba)| {
                as_pi(ba, 1).and_then(|(tb, bb)| as_pi(bb, 0).map(|(tiff, beq)| (ta, tb, tiff, beq)))
            }) else {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::ReplayFailed,
                    "forged propext axiom type",
                ));
            };
            let iff_ok = as_app(tiff)
                .and_then(|(f0, a0)| as_app(f0).map(|(f1, a1)| (f1, a1, a0)))
                .map(|(f1, a1, a0)| {
                    is_bvar(a0, 0)
                        && is_bvar(a1, 1)
                        && matches!(
                            exprs.get(f1 as usize),
                            Some(DeltaExpr::Const { name, us }) if us.is_empty() && delta.display_name(*name) == "Iff"
                        )
                })
                .unwrap_or(false);
            let eq_ok = as_app(beq)
                .and_then(|(f0, r)| {
                    as_app(f0).and_then(|(f1, l)| as_app(f1).map(|(f2, ty)| (f2, ty, l, r)))
                })
                .map(|(f2, ty, l, r)| {
                    is_bvar(r, 1)
                        && is_bvar(l, 2)
                        && is_sort0(ty)
                        && matches!(
                            exprs.get(f2 as usize),
                            Some(DeltaExpr::Const { name, us }) if us.len() == 1 && is_succ0(us[0]) && delta.display_name(*name) == "Eq"
                        )
                })
                .unwrap_or(false);
            if is_sort0(ta) && is_sort0(tb) && iff_ok && eq_ok {
                return Ok(AXIOM_BIT_PROPEXT);
            }
            Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ReplayFailed,
                "forged propext axiom type",
            ))
        }
        "Classical.choice" if decl.level_params.len() == 1 => {
            let lp = decl.level_params[0];
            let Some((ta, tne, bres)) =
                as_pi(decl.type_expr, 1).and_then(|(ta, ba)| as_pi(ba, 0).map(|(tne, bres)| (ta, tne, bres)))
            else {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::ReplayFailed,
                    "forged Classical.choice axiom type",
                ));
            };
            if matches!(exprs.get(ta as usize), Some(&DeltaExpr::Sort(l)) if is_param(l, lp))
                && matches!(as_app(tne), Some((f, a)) if is_bvar(a, 0) && is_const1(f, "Nonempty", lp))
                && is_bvar(bres, 1)
            {
                return Ok(AXIOM_BIT_CLASSICAL_CHOICE);
            }
            Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ReplayFailed,
                "forged Classical.choice axiom type",
            ))
        }
        "Quot.sound" if decl.level_params.len() == 1 => {
            let lp = decl.level_params[0];
            let Some((ta, tr, ta2, tb2, trab, beq)) = as_pi(decl.type_expr, 1).and_then(|(ta, ba)| {
                as_pi(ba, 1).and_then(|(tr, br)| {
                    as_pi(br, 1).and_then(|(ta2, ba2)| {
                        as_pi(ba2, 1).and_then(|(tb2, bb2)| {
                            as_pi(bb2, 0).map(|(trab, beq)| (ta, tr, ta2, tb2, trab, beq))
                        })
                    })
                })
            }) else {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::ReplayFailed,
                    "forged Quot.sound axiom type",
                ));
            };
            let r_ok = as_pi(tr, 0)
                .and_then(|(r0, rb0)| as_pi(rb0, 0).map(|(r1, rb1)| (r0, r1, rb1)))
                .map(|(r0, r1, rb1)| is_bvar(r0, 0) && is_bvar(r1, 1) && is_sort0(rb1))
                .unwrap_or(false);
            let rab_ok = as_app(trab)
                .and_then(|(f0, b0)| as_app(f0).map(|(f1, a0)| (f1, a0, b0)))
                .map(|(f1, a0, b0)| is_bvar(b0, 0) && is_bvar(a0, 1) && is_bvar(f1, 2))
                .unwrap_or(false);
            let eq_ok = as_app(beq)
                .and_then(|(f0, rhs)| {
                    as_app(f0).and_then(|(f1, lhs)| as_app(f1).map(|(f2, q)| (f2, q, lhs, rhs)))
                })
                .map(|(f2, q, lhs, rhs)| {
                    let q_ok = as_app(q)
                        .and_then(|(qf0, qr)| as_app(qf0).map(|(qf1, qa)| (qf1, qa, qr)))
                        .map(|(qf1, qa, qr)| {
                            is_bvar(qr, 3) && is_bvar(qa, 4) && is_const1(qf1, "Quot", lp)
                        })
                        .unwrap_or(false);
                    is_const1(f2, "Eq", lp)
                        && q_ok
                        && is_quot_mk(lhs, lp, 2)
                        && is_quot_mk(rhs, lp, 1)
                })
                .unwrap_or(false);
            if matches!(exprs.get(ta as usize), Some(&DeltaExpr::Sort(l)) if is_param(l, lp))
                && r_ok
                && is_bvar(ta2, 1)
                && is_bvar(tb2, 2)
                && rab_ok
                && eq_ok
            {
                return Ok(AXIOM_BIT_QUOT_SOUND);
            }
            Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ReplayFailed,
                "forged Quot.sound axiom type",
            ))
        }
        _ => Err(NpkgV3Error::new(
            NpkgV3ErrorKind::ReplayFailed,
            format!("unpermitted axiom `{name_str}`"),
        )),
    }
}

fn ensure_sort(
    lvl_id: u32,
    base_lvl_len: u32,
    sort_cache: &mut BTreeMap<u32, u32>,
    delta_lvls: &mut Vec<LevelNode>,
    exs: &mut Vec<CicExprNode>,
) -> u32 {
    if let Some(&id) = sort_cache.get(&lvl_id) {
        return id;
    }
    let succ_lvl_id = base_lvl_len + delta_lvls.len() as u32;
    delta_lvls.push(level_node_succ(lvl_id));
    let succ_expr_id = exs.len() as u32;
    exs.push(CicExprNode {
        kind: CicExprKind::Sort,
        a: succ_lvl_id,
        b: u32::MAX,
        c: 0,
    });
    let cur_expr_id = exs.len() as u32;
    exs.push(CicExprNode {
        kind: CicExprKind::Sort,
        a: lvl_id,
        b: succ_expr_id,
        c: 0,
    });
    sort_cache.insert(lvl_id, cur_expr_id);
    cur_expr_id
}

struct DriverLowerCtx<'a> {
    delta: &'a BinaryDeltaExport,
    base_lvl_len: u32,
    base_cfg: CicEnvConfig,
    name_to_id: &'a BTreeMap<String, u32>,
    decl_type_by_id: BTreeMap<u32, u32>,
    sort_cache: BTreeMap<u32, u32>,
    intern: BTreeMap<(u8, u32, u32, u32), u32>,
    delta_levels: Vec<LevelNode>,
    exprs: Vec<CicExprNode>,
    map_eid: Vec<Option<u32>>,
}

impl<'a> DriverLowerCtx<'a> {
    fn lower(&mut self, root: u32) -> Result<u32, NpkgV3Error> {
        let delta_exprs = self.delta.exprs();
        let mut stack = vec![(root, false)];
        while let Some((eid, ready)) = stack.pop() {
            if self.map_eid[eid as usize].is_some() {
                continue;
            }
            if !ready {
                stack.push((eid, true));
                match &delta_exprs[eid as usize] {
                    DeltaExpr::App { fn_expr, arg_expr } => {
                        stack.push((*arg_expr, false));
                        stack.push((*fn_expr, false));
                    }
                    DeltaExpr::Lam {
                        binder_name: _,
                        binder_info: _,
                        ty,
                        body,
                    }
                    | DeltaExpr::ForallE {
                        binder_name: _,
                        binder_info: _,
                        ty,
                        body,
                    } => {
                        stack.push((*body, false));
                        stack.push((*ty, false));
                    }
                    DeltaExpr::LetE {
                        decl_name: _,
                        ty,
                        val,
                        body,
                        nondep: _,
                    } => {
                        stack.push((*body, false));
                        stack.push((*val, false));
                        stack.push((*ty, false));
                    }
                    DeltaExpr::Proj {
                        type_name: _,
                        idx: _,
                        struct_expr,
                    } => stack.push((*struct_expr, false)),
                    DeltaExpr::BVar(_)
                    | DeltaExpr::Sort(_)
                    | DeltaExpr::Const { name: _, us: _ }
                    | DeltaExpr::NatLit(_)
                    | DeltaExpr::StrLit(_) => {}
                }
                continue;
            }
            let get = |m: &[Option<u32>], x: u32| {
                m[x as usize].ok_or_else(|| {
                    NpkgV3Error::new(NpkgV3ErrorKind::ReplayFailed, "unlowered child expr")
                })
            };
            let node = match &delta_exprs[eid as usize] {
                DeltaExpr::BVar(v) => {
                    let v32 = u32::try_from(*v).map_err(|_| {
                        NpkgV3Error::new(NpkgV3ErrorKind::ReplayFailed, "BVar u32 overflow")
                    })?;
                    CicExprNode {
                        kind: CicExprKind::BVar,
                        a: v32,
                        b: 0,
                        c: 0,
                    }
                }
                DeltaExpr::Sort(lid) => {
                    let mapped = if *lid == 0 { 0 } else { self.base_lvl_len + *lid - 1 };
                    let id = ensure_sort(
                        mapped,
                        self.base_lvl_len,
                        &mut self.sort_cache,
                        &mut self.delta_levels,
                        &mut self.exprs,
                    );
                    self.map_eid[eid as usize] = Some(id);
                    continue;
                }
                DeltaExpr::Const { name, us } => {
                    let rendered = self.delta.display_name(*name);
                    let cid = *self.name_to_id.get(&rendered).ok_or_else(|| {
                        NpkgV3Error::new(
                            NpkgV3ErrorKind::ReplayFailed,
                            format!("unknown const `{rendered}`"),
                        )
                    })?;
                    let cty = *self.decl_type_by_id.get(&cid).ok_or_else(|| {
                        NpkgV3Error::new(
                            NpkgV3ErrorKind::ReplayFailed,
                            format!("const `{rendered}` not declared"),
                        )
                    })?;
                    CicExprNode {
                        kind: CicExprKind::Const,
                        a: cid,
                        b: us.len() as u32,
                        c: cty,
                    }
                }
                DeltaExpr::App { fn_expr, arg_expr } => {
                    let (fi, ai) = (get(&self.map_eid, *fn_expr)?, get(&self.map_eid, *arg_expr)?);
                    let cod = match self.exprs[fi as usize] {
                        CicExprNode {
                            kind: CicExprKind::Const,
                            a: _,
                            b: _,
                            c,
                        }
                        | CicExprNode {
                            kind: CicExprKind::App,
                            a: _,
                            b: _,
                            c,
                        } => match self.exprs[c as usize] {
                            CicExprNode {
                                kind: CicExprKind::ForallE,
                                a: _,
                                b: body_ty,
                                c: _,
                            } => body_ty,
                            CicExprNode {
                                kind: _,
                                a: _,
                                b: _,
                                c: _,
                            } => 0,
                        },
                        CicExprNode {
                            kind: _,
                            a: _,
                            b: _,
                            c: _,
                        } => 0,
                    };
                    CicExprNode {
                        kind: CicExprKind::App,
                        a: fi,
                        b: ai,
                        c: cod,
                    }
                }
                DeltaExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                } => {
                    let (ti, bi) = (get(&self.map_eid, *ty)?, get(&self.map_eid, *body)?);
                    let prop = ensure_sort(
                        0,
                        self.base_lvl_len,
                        &mut self.sort_cache,
                        &mut self.delta_levels,
                        &mut self.exprs,
                    );
                    let pi = self.exprs.len() as u32;
                    self.exprs.push(CicExprNode {
                        kind: CicExprKind::ForallE,
                        a: ti,
                        b: bi,
                        c: prop,
                    });
                    CicExprNode {
                        kind: CicExprKind::Lam,
                        a: ti,
                        b: bi,
                        c: pi,
                    }
                }
                DeltaExpr::ForallE {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                } => {
                    let (ti, bi) = (get(&self.map_eid, *ty)?, get(&self.map_eid, *body)?);
                    let prop = ensure_sort(
                        0,
                        self.base_lvl_len,
                        &mut self.sort_cache,
                        &mut self.delta_levels,
                        &mut self.exprs,
                    );
                    CicExprNode {
                        kind: CicExprKind::ForallE,
                        a: ti,
                        b: bi,
                        c: prop,
                    }
                }
                DeltaExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                } => CicExprNode {
                    kind: CicExprKind::LetE,
                    a: get(&self.map_eid, *ty)?,
                    b: get(&self.map_eid, *val)?,
                    c: get(&self.map_eid, *body)?,
                },
                DeltaExpr::NatLit(si) => CicExprNode {
                    kind: CicExprKind::LitNat,
                    a: *si,
                    b: self.base_cfg.nat_const_expr,
                    c: 0,
                },
                DeltaExpr::StrLit(si) => CicExprNode {
                    kind: CicExprKind::LitStr,
                    a: *si,
                    b: self.base_cfg.string_const_expr,
                    c: 0,
                },
                DeltaExpr::Proj {
                    type_name,
                    idx: fi,
                    struct_expr,
                } => {
                    let rendered = self.delta.display_name(*type_name);
                    let tid = *self.name_to_id.get(&rendered).ok_or_else(|| {
                        NpkgV3Error::new(
                            NpkgV3ErrorKind::ReplayFailed,
                            format!("unknown proj `{rendered}`"),
                        )
                    })?;
                    let fi32 = u32::try_from(*fi).map_err(|_| {
                        NpkgV3Error::new(NpkgV3ErrorKind::ReplayFailed, "proj idx u32 overflow")
                    })?;
                    CicExprNode {
                        kind: CicExprKind::Proj,
                        a: tid,
                        b: fi32,
                        c: get(&self.map_eid, *struct_expr)?,
                    }
                }
            };
            let key = (node.kind as u8, node.a, node.b, node.c);
            let id = if let Some(&existing) = self.intern.get(&key) {
                existing
            } else {
                let new_id = self.exprs.len() as u32;
                self.exprs.push(node);
                self.intern.insert(key, new_id);
                new_id
            };
            self.map_eid[eid as usize] = Some(id);
        }
        self.map_eid[root as usize].ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::ReplayFailed, "failed to lower delta expr")
        })
    }
}

fn replay_nld1_with_verus_driver(
    base: &CanonicalVerusBaseCheckpoint<'_>,
    nld1_wire: &[u8],
    target_root: &str,
    expected_stmt_b3: &[u8; 32],
    limits: DriverLimits,
    fuel: u32,
) -> Result<(VerifiedDeltaReceipt, [u8; 32]), NpkgV3Error> {
    if base.base_decl_names.contains_key(target_root) {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::MissingEmbeddedNld1,
            "target_root already in base checkpoint",
        ));
    }
    let decoded = decode_binary_delta_export_with_limit(nld1_wire, MAX_DELTA_WIRE_BYTES)
        .map_err(|e| NpkgV3Error::new(NpkgV3ErrorKind::ProofTampered, format!("NLD1 decode: {e}")))?;
    check_delta_decls_acyclic(&decoded)?;

    let base_lvl_len = base.base_levels.len() as u32;
    let remap_lvl = |lid: u32| if lid == 0 { 0 } else { base_lvl_len + lid - 1 };
    let delta_levels: Vec<LevelNode> = decoded
        .levels()
        .iter()
        .map(|&lvl| match lvl {
            DeltaLevel::Succ(a) => level_node_succ(remap_lvl(a)),
            DeltaLevel::Max(a, b) => level_node_max(remap_lvl(a), remap_lvl(b)),
            DeltaLevel::IMax(a, b) => level_node_imax(remap_lvl(a), remap_lvl(b)),
            DeltaLevel::Param(p) => level_node_param(p),
        })
        .collect();

    let mut name_to_id = base.base_decl_names.clone();
    let mut next_id = base.base_decl_names.values().copied().max().unwrap_or(0) + 1;
    let mut delta_ids = Vec::with_capacity(decoded.decls().len());
    let mut decl_names = Vec::with_capacity(decoded.decls().len());
    for d in decoded.decls() {
        let name_str = decoded.display_name(d.name);
        if base.base_decl_names.contains_key(&name_str) {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ReplayFailed,
                format!("delta shadows base `{name_str}`"),
            ));
        }
        name_to_id.insert(name_str.clone(), next_id);
        decl_names.push(name_str);
        delta_ids.push(next_id);
        next_id += 1;
    }
    let target_id = *name_to_id.get(target_root).ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::ReplayFailed, "target_root missing in delta")
    })?;

    let base_expr_len = base.base_exprs.len() as u32;
    let (mut sort_cache, mut intern) = (BTreeMap::new(), BTreeMap::<(u8, u32, u32, u32), u32>::new());
    for (idx, e) in base.base_exprs.iter().enumerate() {
        intern.insert((e.kind as u8, e.a, e.b, e.c), idx as u32);
        if matches!(e.kind, CicExprKind::Sort)
            && (e.b as usize) < base.base_exprs.len()
            && e.b != idx as u32
        {
            sort_cache.insert(e.a, idx as u32);
        }
    }
    let mut decl_type_by_id = BTreeMap::new();
    for d in base.base_env {
        decl_type_by_id.insert(d.name, d.type_expr);
    }
    let mut ctx = DriverLowerCtx {
        delta: &decoded,
        base_lvl_len,
        base_cfg: base.env_cfg,
        name_to_id: &name_to_id,
        decl_type_by_id,
        sort_cache,
        intern,
        delta_levels,
        exprs: base.base_exprs.to_vec(),
        map_eid: vec![None; decoded.exprs().len()],
    };

    let n = decoded.decls().len();
    let mut env = Vec::with_capacity(n + base.base_env.len());
    env.resize(
        n,
        CicDeclEntry {
            name: 0,
            kind: DriverDeclKind::Axiom,
            level_params_len: 0,
            type_expr: 0,
            value_expr: None,
            axiom_permitted: false,
            quot_eq_single_ctor: false,
            ind_mutual_scc_valid: false,
            ind_ctors_strictly_positive: false,
            ctor_parent_ind: 0,
            is_struct_proj_target: false,
            rec_rules_valid: false,
        },
    );
    env.extend_from_slice(base.base_env);

    let req_base = |nm: &str, want: DriverDeclKind, eq_ctor: bool| -> Result<(), NpkgV3Error> {
        let id = base.base_decl_names.get(nm).copied().ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::ReplayFailed, format!("missing base `{nm}`"))
        })?;
        let ok = base
            .base_env
            .iter()
            .any(|e| e.name == id && e.kind == want && (!eq_ctor || e.quot_eq_single_ctor));
        if ok {
            Ok(())
        } else {
            Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ReplayFailed,
                format!("forged base carrier `{nm}`"),
            ))
        }
    };

    let (mut summaries, mut target_info) = (Vec::with_capacity(n), None);
    for (idx, ((d, name_str), &did)) in decoded
        .decls()
        .iter()
        .zip(decl_names.iter())
        .zip(delta_ids.iter())
        .enumerate()
    {
        let drv_kind = map_decl_kind(d.kind);
        if matches!(
            drv_kind,
            DriverDeclKind::Quot | DriverDeclKind::Ind | DriverDeclKind::Ctor | DriverDeclKind::Rec
        ) || is_reserved_axiom_carrier(name_str)
        {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::ReplayFailed,
                format!("unverified delta {:?} `{name_str}` forbidden", drv_kind),
            ));
        }
        let axiom_bit = if matches!(drv_kind, DriverDeclKind::Axiom) {
            let b = verify_permitted_axiom_shape(&decoded, name_str, d)?;
            match b {
                AXIOM_BIT_PROPEXT => {
                    req_base("Iff", DriverDeclKind::Ind, false)?;
                    req_base("Eq", DriverDeclKind::Ind, true)?;
                }
                AXIOM_BIT_CLASSICAL_CHOICE => {
                    req_base("Nonempty", DriverDeclKind::Ind, false)?;
                }
                AXIOM_BIT_QUOT_SOUND => {
                    req_base("Eq", DriverDeclKind::Ind, true)?;
                    req_base("Quot", DriverDeclKind::Quot, false)?;
                    req_base("Quot.mk", DriverDeclKind::Quot, false)?;
                }
                _ => {
                    return Err(NpkgV3Error::new(
                        NpkgV3ErrorKind::ReplayFailed,
                        "invalid axiom bit",
                    ));
                }
            }
            b
        } else {
            0u8
        };
        let type_id = ctx.lower(d.type_expr)?;
        let val_id = match d.value_expr {
            Some(v) => Some(ctx.lower(v)?),
            None => None,
        };
        let entry = CicDeclEntry {
            name: did,
            kind: drv_kind,
            level_params_len: d.level_params.len() as u32,
            type_expr: type_id,
            value_expr: val_id,
            axiom_permitted: axiom_bit != 0,
            quot_eq_single_ctor: false,
            ind_mutual_scc_valid: false,
            ind_ctors_strictly_positive: false,
            ctor_parent_ind: 0,
            is_struct_proj_target: false,
            rec_rules_valid: false,
        };
        check_decl_fuel_driver(
            base.base_levels,
            &ctx.delta_levels,
            &ctx.exprs,
            &env[n - idx..],
            base.env_cfg,
            entry,
            fuel,
        )
        .map_err(|e| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::ReplayFailed,
                format!("check_decl_fuel_driver `{name_str}`: {e:?}"),
            )
        })?;
        env[n - 1 - idx] = entry;
        ctx.decl_type_by_id.insert(did, type_id);
        if did == target_id {
            target_info = Some((
                matches!(drv_kind, DriverDeclKind::Thm),
                d.level_params.is_empty(),
                d.type_expr,
            ));
        }
        summaries.push(VerifiedDeclSummary {
            name: did,
            kind: drv_kind,
            permitted_axiom_bit: axiom_bit,
            is_monomorphic: d.level_params.is_empty(),
            type_is_strict_prop: matches!(drv_kind, DriverDeclKind::Thm),
            value_matches_type: val_id.is_some(),
            kind_obligations_verified: true,
        });
    }

    let _checked_ty = check_theorem_fuel_driver(
        base.base_levels,
        &ctx.delta_levels,
        &ctx.exprs,
        &env,
        base.env_cfg,
        target_id,
        fuel,
    )
    .map_err(|e| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::ReplayFailed,
            format!("check_theorem_fuel_driver: {e:?}"),
        )
    })?;
    let (is_thm, level_params_empty, raw_ty) = target_info.ok_or_else(|| {
        NpkgV3Error::new(NpkgV3ErrorKind::ReplayFailed, "target_root absent")
    })?;
    let stmt_b3 = compute_canonical_delta_expr_blake3(&decoded, raw_ty);
    let exact_ast_matched = ct_root_eq(&stmt_b3, expected_stmt_b3);

    let mut sorted_base_ids: Vec<u32> = base.base_decl_names.values().copied().collect();
    sorted_base_ids.sort_unstable();
    delta_ids.sort_unstable();
    let receipt = verify_export_delta_driver(
        &base.base_closure_blake3,
        &decoded.base_closure_blake3(),
        u64::from(base.base_decl_count),
        u64::from(decoded.base_decl_count()),
        &sorted_base_ids,
        &delta_ids,
        base.base_permitted_axiom_mask,
        &summaries,
        TargetRootPolicy::TargetWithStmt {
            present_in_env: true,
            is_thm,
            level_params_empty,
            exact_ast_matched,
        },
        limits,
        u64::from(fuel),
        base_expr_len as usize,
        decoded.exprs().len(),
    )
    .map_err(|e| {
        NpkgV3Error::new(
            NpkgV3ErrorKind::ReplayFailed,
            format!("verify_export_delta_driver: {e:?}"),
        )
    })?;
    Ok((receipt, stmt_b3))
}

/// Canonical Verus-backed `#![no_std]` `.npkg` v3 admission core entry point in `noble-verify-core`.
///
/// Shares the exact Verus-verified structural (`elf64_loader`, `nld1_nfat_core`, `npkg_header_core`),
/// PQC authentication (`pqc_lms_core` + `DEV_CI_LMS_PUBKEY_BLAKE3`), and Verus CIC driver
/// (`check_decl_fuel_driver`, `check_theorem_fuel_driver`, `verify_export_delta_driver`)
/// semantics with bare-metal `noble-pcc-self::canonical_admit_core`.
pub fn canonical_admit_core<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &CanonicalAdmitCorePolicy<'_>,
) -> Result<CanonicalAdmitCoreOutcome<'a>, NpkgV3Error> {
    let structure = verify_npkg_v3_structural_bytes(npkg_bytes)?;
    let auth_verdict = verify_npkg_v3_auth(&structure, auth)?;

    let Some(expected_stmts) = policy.expected_statements else {
        return Ok(CanonicalAdmitCoreOutcome::UnboundStatementRejected {
            code: E_NPKG_V3_UNBOUND_STATEMENT,
            reason: "consumer expected_statements missing; unbound replay cannot be admitted"
                .to_owned(),
            is_independent_kernel_verified: false,
        });
    };

    let mut replayed_symbols = Vec::with_capacity(structure.proof_entries().len());
    for entry in structure.proof_entries() {
        let key = (
            entry.isa_profile().as_str().to_owned(),
            entry.symbol_name().to_owned(),
        );
        if let Some(spec_map) = policy.expected_symbol_spec_ids {
            let Some(want_spec) = spec_map.get(&key) else {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::SpecIdMismatch,
                    format!("symbol `{}@{}` missing spec_id pin", key.1, key.0),
                ));
            };
            if !ct_root_eq(entry.spec_id(), want_spec) {
                return Err(NpkgV3Error::new(
                    NpkgV3ErrorKind::SpecIdMismatch,
                    format!("symbol `{}@{}` spec_id mismatch", key.1, key.0),
                ));
            }
        }
        let Some(expected_stmt_b3) = expected_stmts.get(&key) else {
            return Ok(CanonicalAdmitCoreOutcome::UnboundStatementRejected {
                code: E_NPKG_V3_UNBOUND_STATEMENT,
                reason: format!(
                    "symbol `{}@{}` missing from consumer expected_statements",
                    key.1, key.0
                ),
                is_independent_kernel_verified: false,
            });
        };
        let (delta_receipt, stmt_b3) = replay_nld1_with_verus_driver(
            policy.base_checkpoint,
            entry.nld1_slice(),
            entry.target_root(),
            expected_stmt_b3,
            policy.limits,
            policy.fuel,
        )?;
        if delta_receipt.delta_checked_theorems == 0 {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::MissingEmbeddedNld1,
                "embedded NLD1 proved zero delta theorems",
            ));
        }
        replayed_symbols.push(CanonicalSymbolReplayReceipt {
            symbol_name: entry.symbol_name().to_owned(),
            isa_profile: entry.isa_profile(),
            target_root: entry.target_root().to_owned(),
            spec_id: *entry.spec_id(),
            artifact_blake3: *entry.artifact_blake3(),
            nld1_blake3: *entry.nld1_blake3(),
            canonical_stmt_blake3: stmt_b3,
            delta_receipt,
        });
    }

    if replayed_symbols.is_empty() || replayed_symbols.len() != structure.proof_entries().len() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::MissingEmbeddedNld1,
            "incomplete symbol replay coverage",
        ));
    }

    Ok(CanonicalAdmitCoreOutcome::ReplayedAwaitingCodeBinding {
        code: E_NPKG_V3_BINDING_REQUIRED,
        structure,
        auth_verdict,
        replayed_symbols,
        is_independent_kernel_verified: false,
    })
}
