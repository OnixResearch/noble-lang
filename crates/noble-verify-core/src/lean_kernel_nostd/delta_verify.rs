//! Binary Merkle-delta (`NLD1`) overlay builder, Verus-backed inductive-block SCC validator,
//! topological ordering, exact statement AST check, and incremental `#![no_std]` kernel replay.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

use noble_pcc_elf_core::dag_scc_core::{
    is_valid_delta_str_segment, validate_ind_block_membership, IndBlockMemberDesc,
    IndBlockMemberKind,
};
use noble_pcc_elf_core::lean_kernel_ind_core::{
    classify_permitted_axiom_name,
    driver::{
        verify_export_delta_driver, DriverCoreError, DriverLimits, TargetRootPolicy,
        VerifiedDeclSummary, VerifiedDeltaReceipt, AXIOM_BIT_CLASSICAL_CHOICE, AXIOM_BIT_PROPEXT,
        AXIOM_BIT_QUOT_SOUND,
    },
    verify_nested_inductive_admission, verify_permitted_axiom_admission, IndCoreError,
};
use noble_pcc_elf_core::lean_kernel_level_core::{
    validate_delta_dag_acyclic_with_ranks, validate_delta_non_shadowing, LeanKernelLevelError,
};

use crate::binary_delta_export::{
    decode_binary_delta_export_with_limit, BinaryDeltaExport, DeltaDecl, DeltaDeclDetail,
    DeltaExpr, DeltaLevel, DeltaNameEntry, DeltaRecRule, E_DELTA_BASE_CLOSURE_MISMATCH,
    E_DELTA_DUPLICATE_DECL, E_DELTA_FORBIDDEN_AXIOM, E_DELTA_SHADOWS_BASE_DECL,
    E_DELTA_UNPINNED_NESTED_INDUCTIVE,
};
use crate::option_b_dag::{
    BinderInfo, ByteListLayout, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportExpr,
    ExportLevel, ExportLit, ExportRecRule, OptionBNoStdExprAst, OptionBNoStdLevelAst,
    E_NOSTD_OPTB_STMT_MISMATCH, MAX_NOSTD_EXPR_DEPTH, NOSTD_PERMITTED_AXIOMS,
};

use super::code_binding::{
    derive_meaning_closure, target_axiom_closure, verify_code_binding, DeltaCodeBinding,
    E_DELTA_CODE_BINDING_MISMATCH,
};
use super::{
    validate_limits, BaseEnvCheckpoint, BinaryDeltaKernelReport, DeltaEnvOverlay,
    DeltaVerifyPolicy, KernelCheckLimits, KernelChecker, KernelEnvSource, KernelEvalMode,
    NoOpUnfoldObserver, NoStdKernelError, UnfoldObserver, VisitState, DELTA_ID_BIT, DELTA_NAME_BIT,
    E_KERNEL_ALLOC_EXCEEDED, E_KERNEL_CYCLIC_DECL, E_KERNEL_DECL_LIMIT_EXCEEDED,
    E_KERNEL_DEPTH_EXCEEDED, E_KERNEL_FUEL_EXHAUSTED, E_KERNEL_ILLEGAL_PROP_ELIM,
    E_KERNEL_INVALID_CTOR, E_KERNEL_INVALID_IND, E_KERNEL_INVALID_NAT_LIT, E_KERNEL_INVALID_PROJ,
    E_KERNEL_INVALID_QUOT, E_KERNEL_INVALID_REC, E_KERNEL_NOT_A_FUNCTION, E_KERNEL_NOT_A_TYPE,
    E_KERNEL_THEOREM_NOT_PROP, E_KERNEL_TYPE_MISMATCH, E_KERNEL_UNBOUND_BVAR,
    E_KERNEL_UNBOUND_LEVEL_PARAM, E_KERNEL_UNIVERSE_ARITY_MISMATCH, E_KERNEL_UNKNOWN_CONST,
};

pub(super) fn decode_binder_info_byte(b: u8) -> BinderInfo {
    match b {
        1 => BinderInfo::Implicit,
        2 => BinderInfo::StrictImplicit,
        3 => BinderInfo::InstImplicit,
        _ => BinderInfo::Default,
    }
}

pub(super) fn build_delta_overlay(
    checkpoint: &BaseEnvCheckpoint,
    delta: &BinaryDeltaExport,
) -> Result<DeltaEnvOverlay, NoStdKernelError> {
    if delta.base_closure_blake3() != checkpoint.closure_blake3
        || (delta.base_decl_count() as usize) != checkpoint.base_decl_count()
    {
        return Err(NoStdKernelError::new(
            E_DELTA_BASE_CLOSURE_MISMATCH,
            format!(
                "delta base closure commitment disagrees with base checkpoint (delta base_decl_count={}, checkpoint base_decl_count={})",
                delta.base_decl_count(),
                checkpoint.base_decl_count()
            ),
        ));
    }

    // 1. Resolve every delta name index (1..=N) into either an existing base u32 ID (reusing
    //    exact base IDs so KExprArena hash-consing hits base nodes!) or a fresh DELTA_NAME_BIT ID.
    let strings_ref = delta.strings();
    for entry in delta.names() {
        if let DeltaNameEntry::Str { parent: _, str_idx } = *entry {
            let seg = strings_ref.get(str_idx as usize).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta name string index {str_idx} out of bounds"),
                )
            })?;
            if !is_valid_delta_str_segment(seg.as_bytes()) {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("illegal delta string name segment `{seg}` rejected by Verus dag_scc_core"),
                ));
            }
        }
    }
    let name_count = delta.names().len();
    let mut name_map: Vec<u32> = Vec::with_capacity(name_count.saturating_add(1));
    name_map.push(0); // index 0 = Name.anonymous
    let mut delta_names: Vec<String> = Vec::new();
    let mut delta_name_by_display: BTreeMap<String, u32> = BTreeMap::new();

    for idx_1based in 1..=name_count {
        let disp = delta.display_name(idx_1based as u32);
        let mapped = if let Some(base_id) = checkpoint.lookup_name_by_display(&disp) {
            base_id
        } else if let Some(&existing) = delta_name_by_display.get(&disp) {
            existing
        } else {
            let local = u32::try_from(delta_names.len()).map_err(|_| {
                NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "delta name ID overflow")
            })?;
            if (local & DELTA_NAME_BIT) != 0 {
                return Err(NoStdKernelError::new(
                    E_KERNEL_ALLOC_EXCEEDED,
                    "delta name ID collided with DELTA_NAME_BIT",
                ));
            }
            let id = DELTA_NAME_BIT | local;
            delta_names.push(disp.clone());
            delta_name_by_display.insert(disp, id);
            id
        };
        name_map.push(mapped);
    }

    // 2. Materialize delta level table (index 0 = Zero; 1..=L mapped with DELTA_ID_BIT).
    let mut levels: Vec<ExportLevel> = Vec::with_capacity(delta.levels().len().saturating_add(1));
    levels.push(ExportLevel::Zero);
    for &dl in delta.levels() {
        let el = match dl {
            DeltaLevel::Succ(a) => ExportLevel::Succ(DELTA_ID_BIT | u64::from(a)),
            DeltaLevel::Max(a, b) => {
                ExportLevel::Max(DELTA_ID_BIT | u64::from(a), DELTA_ID_BIT | u64::from(b))
            }
            DeltaLevel::IMax(a, b) => {
                ExportLevel::IMax(DELTA_ID_BIT | u64::from(a), DELTA_ID_BIT | u64::from(b))
            }
            DeltaLevel::Param(nm) => ExportLevel::Param(name_map[nm as usize]),
        };
        levels.push(el);
    }

    // 3. Materialize delta expression table (0..E mapped with DELTA_ID_BIT).
    let strings = delta.strings();
    let mut exprs: Vec<ExportExpr> = Vec::with_capacity(delta.exprs().len());
    for de in delta.exprs() {
        let ee = match *de {
            DeltaExpr::BVar(v) => ExportExpr::BVar(v),
            DeltaExpr::Sort(lid) => ExportExpr::Sort(DELTA_ID_BIT | u64::from(lid)),
            DeltaExpr::Const { name, ref us } => ExportExpr::Const {
                name: name_map[name as usize],
                us: us.iter().map(|&u| DELTA_ID_BIT | u64::from(u)).collect(),
            },
            DeltaExpr::App { fn_expr, arg_expr } => ExportExpr::App {
                fn_expr: DELTA_ID_BIT | u64::from(fn_expr),
                arg_expr: DELTA_ID_BIT | u64::from(arg_expr),
            },
            DeltaExpr::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => ExportExpr::Lam {
                binder_name: name_map[binder_name as usize],
                binder_info: decode_binder_info_byte(binder_info),
                ty: DELTA_ID_BIT | u64::from(ty),
                body: DELTA_ID_BIT | u64::from(body),
            },
            DeltaExpr::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => ExportExpr::ForallE {
                binder_name: name_map[binder_name as usize],
                binder_info: decode_binder_info_byte(binder_info),
                ty: DELTA_ID_BIT | u64::from(ty),
                body: DELTA_ID_BIT | u64::from(body),
            },
            DeltaExpr::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => ExportExpr::LetE {
                decl_name: name_map[decl_name as usize],
                ty: DELTA_ID_BIT | u64::from(ty),
                val: DELTA_ID_BIT | u64::from(val),
                body: DELTA_ID_BIT | u64::from(body),
                nondep,
            },
            DeltaExpr::NatLit(si) => ExportExpr::Lit(ExportLit::NatVal(strings[si as usize].clone())),
            DeltaExpr::StrLit(si) => ExportExpr::Lit(ExportLit::StrVal(strings[si as usize].clone())),
            DeltaExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => ExportExpr::Proj {
                type_name: name_map[type_name as usize],
                idx,
                struct_expr: DELTA_ID_BIT | u64::from(struct_expr),
            },
        };
        exprs.push(ee);
    }

    // 4. Materialize delta declarations with fail-closed security gates.
    let mut decls: BTreeMap<u32, ExportDecl> = BTreeMap::new();
    let mut decl_order: Vec<u32> = Vec::with_capacity(delta.decls().len());

    for d in delta.decls() {
        let DeltaDecl {
            name: d_name_idx,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            ref detail,
        } = *d;

        let disp = delta.display_name(d_name_idx);
        let mapped_name = name_map[d_name_idx as usize];

        if checkpoint.base_decl_names.contains(&disp)
            || checkpoint.verified_base_decl_ids.contains(&mapped_name)
        {
            return Err(NoStdKernelError::new(
                E_DELTA_SHADOWS_BASE_DECL,
                format!("delta declaration `{disp}` attempts to redefine/shadow base checkpoint declaration"),
            ));
        }

        if kind == ExportDeclKind::Axiom && classify_permitted_axiom_name(disp.as_bytes()).is_none()
        {
            return Err(NoStdKernelError::new(
                E_DELTA_FORBIDDEN_AXIOM,
                format!("delta declares forbidden axiom `{disp}`"),
            ));
        }

        let mapped_lps: Vec<u32> = level_params.iter().map(|&lp| name_map[lp as usize]).collect();
        let mapped_ty = DELTA_ID_BIT | u64::from(type_expr);
        let mapped_val = value_expr.map(|v| DELTA_ID_BIT | u64::from(v));

        let mapped_detail = match *detail {
            DeltaDeclDetail::Axiom => ExportDeclDetail::Axiom,
            DeltaDeclDetail::Def { hints } => ExportDeclDetail::Def { hints },
            DeltaDeclDetail::Thm => ExportDeclDetail::Thm,
            DeltaDeclDetail::Opaque => ExportDeclDetail::Opaque,
            DeltaDeclDetail::Quot { quot_kind } => ExportDeclDetail::Quot { quot_kind },
            DeltaDeclDetail::Ind {
                num_params,
                num_indices,
                ref all,
                ref ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                verify_nested_inductive_admission(num_nested, is_rec, true, false, false).map_err(
                    |_| {
                        NoStdKernelError::new(
                            E_DELTA_UNPINNED_NESTED_INDUCTIVE,
                            format!(
                                "delta inductive `{disp}` has forbidden unpinned num_nested={num_nested}"
                            ),
                        )
                    },
                )?;
                let mapped_all: Vec<u32> = all.iter().map(|&a| name_map[a as usize]).collect();
                let mapped_ctors: Vec<u32> = ctors.iter().map(|&c| name_map[c as usize]).collect();
                for &sib in &mapped_all {
                    if checkpoint.verified_base_decl_ids.contains(&sib) {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_IND,
                            format!("delta inductive `{disp}` cannot reference base declaration in `all`"),
                        ));
                    }
                }
                for &c in &mapped_ctors {
                    if checkpoint.verified_base_decl_ids.contains(&c) {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_IND,
                            format!("delta inductive `{disp}` cannot claim base declaration as constructor"),
                        ));
                    }
                }
                ExportDeclDetail::Ind {
                    num_params,
                    num_indices,
                    all: mapped_all,
                    ctors: mapped_ctors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                }
            }
            DeltaDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                let mapped_induct = name_map[induct as usize];
                if checkpoint.verified_base_decl_ids.contains(&mapped_induct) {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!("delta constructor `{disp}` cannot attach to base inductive"),
                    ));
                }
                ExportDeclDetail::Ctor {
                    induct: mapped_induct,
                    cidx,
                    num_params,
                    num_fields,
                }
            }
            DeltaDeclDetail::Rec {
                ref all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ref rules,
                k,
            } => {
                let mapped_all: Vec<u32> = all.iter().map(|&a| name_map[a as usize]).collect();
                for &a in &mapped_all {
                    if checkpoint.verified_base_decl_ids.contains(&a) {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_REC,
                            format!("delta recursor `{disp}` cannot attach to base inductive"),
                        ));
                    }
                }
                let mapped_rules: Vec<ExportRecRule> = rules
                    .iter()
                    .map(|&DeltaRecRule { ctor, nfields, rhs }| ExportRecRule {
                        ctor: name_map[ctor as usize],
                        nfields,
                        rhs: DELTA_ID_BIT | u64::from(rhs),
                    })
                    .collect();
                ExportDeclDetail::Rec {
                    all: mapped_all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: mapped_rules,
                    k,
                }
            }
        };

        let export_decl = ExportDecl {
            name: mapped_name,
            kind,
            level_params: mapped_lps,
            type_expr: mapped_ty,
            value_expr: mapped_val,
            detail: mapped_detail,
        };
        if decls.insert(mapped_name, export_decl).is_some() {
            return Err(NoStdKernelError::new(
                E_DELTA_DUPLICATE_DECL,
                format!("duplicate delta declaration `{disp}`"),
            ));
        }
        decl_order.push(mapped_name);
    }

    // 5. Reconstruct and Verus-validate delta inductive-block SCC siblings strictly from Ind/Ctor/Rec
    //    metadata via `noble_pcc_elf_core::dag_scc_core::validate_ind_block_membership`.
    let mut primary_by_ind: BTreeMap<u32, u32> = BTreeMap::new();
    let mut block_by_primary: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (&nm, decl) in &decls {
        if let ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            all,
            ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } = &decl.detail
        {
            let primary = all.first().copied().unwrap_or(nm);
            let entry = block_by_primary.entry(primary).or_default();
            for &a in all {
                primary_by_ind.insert(a, primary);
                if !entry.contains(&a) {
                    entry.push(a);
                }
            }
            primary_by_ind.insert(nm, primary);
            if !entry.contains(&nm) {
                entry.push(nm);
            }
            for &c in ctors {
                if !entry.contains(&c) {
                    entry.push(c);
                }
            }
        }
    }
    for (&nm, decl) in &decls {
        match &decl.detail {
            ExportDeclDetail::Ctor {
                induct,
                cidx: _,
                num_params: _,
                num_fields: _,
            } => {
                let primary = primary_by_ind.get(induct).copied().unwrap_or(*induct);
                let entry = block_by_primary.entry(primary).or_default();
                if !entry.contains(&nm) {
                    entry.push(nm);
                }
            }
            ExportDeclDetail::Rec {
                all,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules: _,
                k: _,
            } => {
                let primary = all
                    .first()
                    .and_then(|a| primary_by_ind.get(a).copied().or(Some(*a)))
                    .unwrap_or(nm);
                let entry = block_by_primary.entry(primary).or_default();
                if !entry.contains(&nm) {
                    entry.push(nm);
                }
            }
            ExportDeclDetail::Axiom
            | ExportDeclDetail::Def { hints: _ }
            | ExportDeclDetail::Thm
            | ExportDeclDetail::Opaque
            | ExportDeclDetail::Quot { quot_kind: _ }
            | ExportDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all: _,
                ctors: _,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } => {}
        }
    }
    let mut inductive_siblings: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (&primary, members) in &block_by_primary {
        let mut block_types: Vec<u32> = Vec::new();
        if let Some(pdecl) = decls.get(&primary) {
            if let ExportDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all,
                ctors: _,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } = &pdecl.detail
            {
                block_types.extend_from_slice(all);
            }
        }
        let mut all_pool: Vec<u32> = Vec::new();
        let mut member_descs: Vec<IndBlockMemberDesc> = Vec::with_capacity(members.len());
        for &m in members {
            let Some(mdecl) = decls.get(&m) else {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_IND,
                    format!("delta inductive block member id 0x{m:x} missing from delta declarations"),
                ));
            };
            match &mdecl.detail {
                ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => {
                    let all_start = all_pool.len();
                    all_pool.extend_from_slice(all);
                    member_descs.push(IndBlockMemberDesc {
                        kind: IndBlockMemberKind::Ind,
                        name: m,
                        induct: m,
                        all_start,
                        all_len: all.len(),
                        listed_in_parent_ctors: false,
                    });
                }
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => {
                    let listed = decls.get(induct).is_some_and(|p| match &p.detail {
                        ExportDeclDetail::Ind {
                            num_params: _,
                            num_indices: _,
                            all: _,
                            ctors,
                            is_rec: _,
                            is_reflexive: _,
                            num_nested: _,
                        } => ctors.contains(&m),
                        _ => false,
                    });
                    member_descs.push(IndBlockMemberDesc {
                        kind: IndBlockMemberKind::Ctor,
                        name: m,
                        induct: *induct,
                        all_start: 0,
                        all_len: 0,
                        listed_in_parent_ctors: listed,
                    });
                }
                ExportDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules: _,
                    k: _,
                } => {
                    let all_start = all_pool.len();
                    all_pool.extend_from_slice(all);
                    member_descs.push(IndBlockMemberDesc {
                        kind: IndBlockMemberKind::Rec,
                        name: m,
                        induct: 0,
                        all_start,
                        all_len: all.len(),
                        listed_in_parent_ctors: false,
                    });
                }
                ExportDeclDetail::Axiom
                | ExportDeclDetail::Def { hints: _ }
                | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque
                | ExportDeclDetail::Quot { quot_kind: _ } => {
                    member_descs.push(IndBlockMemberDesc {
                        kind: IndBlockMemberKind::NonInductive,
                        name: m,
                        induct: 0,
                        all_start: 0,
                        all_len: 0,
                        listed_in_parent_ctors: false,
                    });
                }
            }
        }
        validate_ind_block_membership(&block_types, &member_descs, &all_pool).map_err(|err| {
            NoStdKernelError::new(
                E_KERNEL_INVALID_IND,
                format!("delta inductive block failed Verus validate_ind_block_membership: {err:?}"),
            )
        })?;
        for &m in &block_types {
            inductive_siblings.insert(m, members.clone());
        }
    }

    // 6. Verus-verified NLD1 base-commitment equality, duplicate-freedom & non-shadowing gate.
    let sorted_delta_ids: Vec<u32> = decls.keys().copied().collect();
    let delta_base_hash = delta.base_closure_blake3();
    validate_delta_non_shadowing(
        &checkpoint.closure_blake3,
        &delta_base_hash,
        checkpoint.base_decl_count() as u64,
        u64::from(delta.base_decl_count()),
        &checkpoint.sorted_base_decl_ids,
        &sorted_delta_ids,
    )
    .map_err(|err| match err {
        LeanKernelLevelError::DeltaBaseHashMismatch
        | LeanKernelLevelError::DeltaBaseCountMismatch => NoStdKernelError::new(
            E_DELTA_BASE_CLOSURE_MISMATCH,
            format!("delta base commitment failed Verus validate_delta_non_shadowing: {err:?}"),
        ),
        LeanKernelLevelError::DeltaDuplicateDecl => NoStdKernelError::new(
            E_DELTA_DUPLICATE_DECL,
            "duplicate delta declaration rejected by Verus validate_delta_non_shadowing",
        ),
        _ => NoStdKernelError::new(
            E_DELTA_SHADOWS_BASE_DECL,
            format!("delta non-shadowing gate rejected overlay: {err:?}"),
        ),
    })?;

    Ok(DeltaEnvOverlay {
        delta_names,
        delta_name_by_display,
        levels,
        exprs,
        decls,
        decl_order,
        inductive_siblings,
    })
}

fn collect_env_expr_deps(
    env: KernelEnvSource<'_>,
    root_id: u64,
    deps: &mut BTreeSet<u32>,
) -> Result<(), NoStdKernelError> {
    let mut stack = vec![root_id];
    let mut seen = BTreeSet::new();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let expr = env.get_expr(id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("dangling delta expression reference id 0x{id:x}"),
            )
        })?;
        match expr {
            ExportExpr::Const { name, us: _ } => {
                deps.insert(*name);
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                stack.push(*fn_expr);
                stack.push(*arg_expr);
            }
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            }
            | ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                stack.push(*ty);
                stack.push(*body);
            }
            ExportExpr::LetE {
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
            ExportExpr::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                deps.insert(*type_name);
                stack.push(*struct_expr);
            }
            ExportExpr::MData { inner } => {
                stack.push(*inner);
            }
            ExportExpr::Lit(ExportLit::NatVal(_)) => {
                if let Some(nm) = env.names().lookup_dotted("Nat") {
                    deps.insert(nm);
                }
            }
            ExportExpr::Lit(ExportLit::StrVal(_)) => {
                if let Some(nm) = env.names().lookup_dotted("String") {
                    deps.insert(nm);
                }
            }
            ExportExpr::BVar(_) | ExportExpr::Sort(_) => {}
        }
    }
    Ok(())
}

pub(super) fn build_delta_topo_order(
    checkpoint: &BaseEnvCheckpoint,
    overlay: &DeltaEnvOverlay,
    limits: &KernelCheckLimits,
) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    if overlay.decl_order.len() > limits.max_decls {
        return Err(NoStdKernelError::new(
            E_KERNEL_DECL_LIMIT_EXCEEDED,
            format!(
                "delta declarations ({}) exceed limit ({})",
                overlay.decl_order.len(),
                limits.max_decls
            ),
        ));
    }

    let env = KernelEnvSource::DeltaOverlay {
        checkpoint,
        overlay,
    };

    let mut rep_of: BTreeMap<u32, u32> = BTreeMap::new();
    let mut block_members: BTreeMap<u32, Vec<u32>> = BTreeMap::new();

    let register_block = |rep: u32,
                          siblings: &[u32],
                          rep_of: &mut BTreeMap<u32, u32>,
                          block_members: &mut BTreeMap<u32, Vec<u32>>| {
        let mut members = Vec::with_capacity(siblings.len());
        for &sib in siblings {
            if !overlay.decls.contains_key(&sib) {
                continue;
            }
            if let alloc::collections::btree_map::Entry::Vacant(e) = rep_of.entry(sib) {
                e.insert(rep);
                members.push(sib);
            }
        }
        members.sort_by_key(|&m| match overlay.decls.get(&m).map(|d| d.kind) {
            Some(ExportDeclKind::Ind) => 0u8,
            Some(ExportDeclKind::Ctor) => 1u8,
            Some(ExportDeclKind::Rec) => 2u8,
            _ => 3u8,
        });
        block_members.insert(rep, members);
    };

    for &nm in &overlay.decl_order {
        if rep_of.contains_key(&nm) {
            continue;
        }
        if let Some(siblings) = overlay.inductive_siblings.get(&nm) {
            register_block(nm, siblings, &mut rep_of, &mut block_members);
        } else if let Some(decl) = overlay.decls.get(&nm) {
            match &decl.detail {
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => {
                    if let Some(siblings) = overlay.inductive_siblings.get(induct) {
                        register_block(*induct, siblings, &mut rep_of, &mut block_members);
                        continue;
                    }
                    rep_of.insert(nm, nm);
                    block_members.insert(nm, vec![nm]);
                }
                ExportDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules: _,
                    k: _,
                } => {
                    if let Some(&first_ind) = all.first() {
                        if let Some(siblings) = overlay.inductive_siblings.get(&first_ind) {
                            register_block(first_ind, siblings, &mut rep_of, &mut block_members);
                            continue;
                        }
                    }
                    rep_of.insert(nm, nm);
                    block_members.insert(nm, vec![nm]);
                }
                ExportDeclDetail::Axiom
                | ExportDeclDetail::Def { hints: _ }
                | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque
                | ExportDeclDetail::Quot { quot_kind: _ }
                | ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all: _,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => {
                    rep_of.insert(nm, nm);
                    block_members.insert(nm, vec![nm]);
                }
            }
        }
    }

    let collect_block_deps = |rep: u32| -> Result<Vec<u32>, NoStdKernelError> {
        let members = block_members.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
        let is_ind_block = !members.is_empty()
            && members.iter().all(|&m| {
                overlay.decls.get(&m).is_some_and(|d| {
                    matches!(
                        d.kind,
                        ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec
                    )
                })
            });
        let mut raw_deps: BTreeSet<u32> = BTreeSet::new();
        for &m in &members {
            let decl = overlay.decls.get(&m).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta declaration `{}` missing", env.names().display(m)),
                )
            })?;
            collect_env_expr_deps(env, decl.type_expr, &mut raw_deps)?;
            if let Some(v) = decl.value_expr {
                collect_env_expr_deps(env, v, &mut raw_deps)?;
            }
            match &decl.detail {
                ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all,
                    ctors,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => {
                    for &a in all {
                        raw_deps.insert(a);
                    }
                    for &c in ctors {
                        raw_deps.insert(c);
                    }
                }
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => {
                    raw_deps.insert(*induct);
                }
                ExportDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules,
                    k: _,
                } => {
                    for &a in all {
                        raw_deps.insert(a);
                    }
                    for r in rules {
                        raw_deps.insert(r.ctor);
                        collect_env_expr_deps(env, r.rhs, &mut raw_deps)?;
                    }
                }
                ExportDeclDetail::Axiom
                | ExportDeclDetail::Def { hints: _ }
                | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque
                | ExportDeclDetail::Quot { quot_kind: _ } => {}
            }
        }
        let mut dep_reps: Vec<u32> = Vec::with_capacity(raw_deps.len());
        let mut seen_reps: BTreeSet<u32> = BTreeSet::new();
        for dep in raw_deps {
            if checkpoint.verified_base_decl_ids.contains(&dep) {
                continue;
            }
            if !overlay.decls.contains_key(&dep) {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!(
                        "delta declaration `{}` references undeclared constant `{}`",
                        env.names().display(rep),
                        env.names().display(dep)
                    ),
                ));
            }
            let drep = *rep_of.get(&dep).unwrap_or(&dep);
            if drep == rep {
                if !is_ind_block {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_CYCLIC_DECL,
                        format!(
                            "self-cyclic delta declaration `{}` detected",
                            env.names().display(rep)
                        ),
                    ));
                }
                continue;
            }
            if seen_reps.insert(drep) {
                dep_reps.push(drep);
            }
        }
        Ok(dep_reps)
    };

    struct Frame {
        rep: u32,
        deps: Vec<u32>,
        next_idx: usize,
    }

    let mut state: BTreeMap<u32, VisitState> = BTreeMap::new();
    let mut topo_blocks: Vec<Vec<u32>> = Vec::new();
    let mut total_decls: usize = 0;

    for &nm in &overlay.decl_order {
        let root_rep = *rep_of.get(&nm).unwrap_or(&nm);
        if state.get(&root_rep).copied().unwrap_or(VisitState::Unvisited) == VisitState::Visited {
            continue;
        }
        let root_deps = collect_block_deps(root_rep)?;
        state.insert(root_rep, VisitState::Visiting);
        let mut stack: Vec<Frame> = vec![Frame {
            rep: root_rep,
            deps: root_deps,
            next_idx: 0,
        }];
        while let Some(frame) = stack.last_mut() {
            if frame.next_idx < frame.deps.len() {
                let next_rep = frame.deps[frame.next_idx];
                frame.next_idx = frame.next_idx.saturating_add(1);
                match state.get(&next_rep).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visited => continue,
                    VisitState::Visiting => {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_CYCLIC_DECL,
                            format!(
                                "cyclic delta declaration dependency involving `{}` detected",
                                env.names().display(next_rep)
                            ),
                        ));
                    }
                    VisitState::Unvisited => {
                        let ndeps = collect_block_deps(next_rep)?;
                        state.insert(next_rep, VisitState::Visiting);
                        stack.push(Frame {
                            rep: next_rep,
                            deps: ndeps,
                            next_idx: 0,
                        });
                    }
                }
            } else {
                let done_rep = frame.rep;
                stack.pop();
                state.insert(done_rep, VisitState::Visited);
                let members = block_members
                    .get(&done_rep)
                    .cloned()
                    .unwrap_or_else(|| vec![done_rep]);
                total_decls = total_decls.saturating_add(members.len());
                if total_decls > limits.max_decls {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_DECL_LIMIT_EXCEEDED,
                        format!(
                            "delta declarations ({total_decls}) exceed limit ({})",
                            limits.max_decls
                        ),
                    ));
                }
                topo_blocks.push(members);
            }
        }
    }

    let mut rep_to_topo_idx: BTreeMap<u32, usize> = BTreeMap::new();
    let mut ranks: Vec<usize> = Vec::with_capacity(topo_blocks.len());
    for (idx, members) in topo_blocks.iter().enumerate() {
        ranks.push(idx);
        for &m in members {
            let r = *rep_of.get(&m).unwrap_or(&m);
            rep_to_topo_idx.insert(r, idx);
        }
    }
    let mut edge_src: Vec<usize> = Vec::new();
    let mut edge_dst: Vec<usize> = Vec::new();
    for (dst_idx, members) in topo_blocks.iter().enumerate() {
        if let Some(&first_m) = members.first() {
            let rep = *rep_of.get(&first_m).unwrap_or(&first_m);
            let deps = collect_block_deps(rep)?;
            for dep_rep in deps {
                let src_idx = rep_to_topo_idx.get(&dep_rep).copied().ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_CYCLIC_DECL,
                        "delta topological rank missing dependency block",
                    )
                })?;
                edge_src.push(src_idx);
                edge_dst.push(dst_idx);
            }
        }
    }
    validate_delta_dag_acyclic_with_ranks(topo_blocks.len(), &edge_src, &edge_dst, &ranks)
        .map_err(|err| {
            NoStdKernelError::new(
                E_KERNEL_CYCLIC_DECL,
                format!("delta dependency DAG failed Verus acyclicity rank check: {err:?}"),
            )
        })?;

    Ok(topo_blocks)
}

fn env_level_matches_nat(env: KernelEnvSource<'_>, mut id: u64, expected: u64) -> bool {
    let mut rem = expected;
    for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
        match env.get_level(id) {
            Some(ExportLevel::Zero) => return rem == 0,
            Some(ExportLevel::Succ(inner)) => {
                if rem == 0 {
                    return false;
                }
                rem = rem.saturating_sub(1);
                id = inner;
            }
            _ => return false,
        }
    }
    false
}

fn env_level_matches_ast(
    env: KernelEnvSource<'_>,
    id: u64,
    expected: &OptionBNoStdLevelAst,
    depth: usize,
) -> bool {
    if depth > MAX_NOSTD_EXPR_DEPTH {
        return false;
    }
    match (env.get_level(id), expected) {
        (Some(ExportLevel::Zero), OptionBNoStdLevelAst::Zero) => true,
        (Some(ExportLevel::Succ(a)), OptionBNoStdLevelAst::Succ(e)) => {
            env_level_matches_ast(env, a, e, depth.saturating_add(1))
        }
        (Some(ExportLevel::Max(a1, a2)), OptionBNoStdLevelAst::Max(e1, e2))
        | (Some(ExportLevel::IMax(a1, a2)), OptionBNoStdLevelAst::IMax(e1, e2)) => {
            env_level_matches_ast(env, a1, e1, depth.saturating_add(1))
                && env_level_matches_ast(env, a2, e2, depth.saturating_add(1))
        }
        (Some(ExportLevel::Param(nm)), OptionBNoStdLevelAst::Param(exp_nm)) => {
            env.names().matches_dotted_str(nm, exp_nm)
        }
        _ => false,
    }
}

fn verify_env_exact_ast(
    env: KernelEnvSource<'_>,
    mut expr_id: u64,
    expected: &OptionBNoStdExprAst,
    depth: usize,
) -> Result<(), NoStdKernelError> {
    let mis = |msg: String| NoStdKernelError::new(E_NOSTD_OPTB_STMT_MISMATCH, msg);
    if depth > MAX_NOSTD_EXPR_DEPTH {
        return Err(mis(
            "expression depth limit exceeded during statement AST check".to_string(),
        ));
    }
    for _ in 0..64 {
        if let Some(ExportExpr::MData { inner }) = env.get_expr(expr_id) {
            expr_id = *inner;
        } else {
            break;
        }
    }
    let actual = env
        .get_expr(expr_id)
        .ok_or_else(|| mis(format!("dangling expression id 0x{expr_id:x}")))?;
    match (actual, expected) {
        (ExportExpr::BVar(a), OptionBNoStdExprAst::BVar(e)) if a == e => Ok(()),
        (ExportExpr::Sort(lid), OptionBNoStdExprAst::Sort(exp_lvl))
            if env_level_matches_nat(env, *lid, *exp_lvl) =>
        {
            Ok(())
        }
        (ExportExpr::Const { name, us: _ }, OptionBNoStdExprAst::Const(exp_name)) => {
            if env.names().matches_dotted_str(*name, exp_name) {
                Ok(())
            } else {
                Err(mis(format!(
                    "constant mismatch: expected `{exp_name}`, found `{}`",
                    env.names().display(*name)
                )))
            }
        }
        (
            ExportExpr::Const { name, us },
            OptionBNoStdExprAst::ConstLevels(exp_name, exp_us),
        ) => {
            if !env.names().matches_dotted_str(*name, exp_name) {
                return Err(mis(format!(
                    "constant mismatch: expected `{exp_name}`, found `{}`",
                    env.names().display(*name)
                )));
            }
            if us.len() != exp_us.len() {
                return Err(mis(format!(
                    "constant `{exp_name}` universe arity mismatch: expected {}, found {}",
                    exp_us.len(),
                    us.len()
                )));
            }
            for (&actual_lvl, exp_lvl) in us.iter().zip(exp_us.iter()) {
                if !env_level_matches_ast(env, actual_lvl, exp_lvl, 0) {
                    return Err(mis(format!(
                        "constant `{exp_name}` universe level mismatch: expected `{exp_lvl:?}`"
                    )));
                }
            }
            Ok(())
        }
        (ExportExpr::App { fn_expr, arg_expr }, OptionBNoStdExprAst::App(exp_fn, exp_arg)) => {
            verify_env_exact_ast(env, *fn_expr, exp_fn, depth.saturating_add(1))?;
            verify_env_exact_ast(env, *arg_expr, exp_arg, depth.saturating_add(1))
        }
        (
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            },
            OptionBNoStdExprAst::Lam {
                ty: exp_ty,
                body: exp_body,
            },
        )
        | (
            ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            },
            OptionBNoStdExprAst::ForallE {
                ty: exp_ty,
                body: exp_body,
            },
        ) => {
            verify_env_exact_ast(env, *ty, exp_ty, depth.saturating_add(1))?;
            verify_env_exact_ast(env, *body, exp_body, depth.saturating_add(1))
        }
        (
            ExportExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            },
            OptionBNoStdExprAst::LetE {
                ty: exp_ty,
                val: exp_val,
                body: exp_body,
            },
        ) => {
            verify_env_exact_ast(env, *ty, exp_ty, depth.saturating_add(1))?;
            verify_env_exact_ast(env, *val, exp_val, depth.saturating_add(1))?;
            verify_env_exact_ast(env, *body, exp_body, depth.saturating_add(1))
        }
        (
            ExportExpr::Proj {
                type_name,
                idx,
                struct_expr,
            },
            OptionBNoStdExprAst::Proj {
                type_name: exp_tn,
                idx: exp_idx,
                struct_expr: exp_struct,
            },
        ) => {
            if !env.names().matches_dotted_str(*type_name, exp_tn) || idx != exp_idx {
                return Err(mis(format!(
                    "proj mismatch: expected `{exp_tn}.{exp_idx}`, found `{}.{idx}`",
                    env.names().display(*type_name)
                )));
            }
            verify_env_exact_ast(env, *struct_expr, exp_struct, depth.saturating_add(1))
        }
        (ExportExpr::Lit(ExportLit::NatVal(a)), OptionBNoStdExprAst::NatVal(e)) if a == e => Ok(()),
        (ExportExpr::Lit(ExportLit::StrVal(a)), OptionBNoStdExprAst::StrVal(e)) if a == e => Ok(()),
        _ => Err(mis(format!(
            "statement AST mismatch at depth {depth}: actual `{actual:?}` != expected `{expected:?}`"
        ))),
    }
}

/// Strictly decode an `NLD1` binary Merkle-delta wire payload and independently typecheck ONLY
/// the delta declarations directly on top of a pre-verified [`BaseEnvCheckpoint`].
pub fn verify_binary_delta_export(
    base_checkpoint: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export_with_mode(
        base_checkpoint,
        delta_bytes,
        policy,
        KernelEvalMode::Standard,
    )
}

/// Strictly decode an `NLD1` binary Merkle-delta wire payload and independently typecheck ONLY
/// the delta declarations under an explicit [`KernelEvalMode`] (`Standard` vs `PlainWayNoMemo`).
pub fn verify_binary_delta_export_with_mode(
    base_checkpoint: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
    eval_mode: KernelEvalMode,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    let mut noop = NoOpUnfoldObserver;
    verify_binary_delta_export_with_observer(
        base_checkpoint,
        delta_bytes,
        policy,
        eval_mode,
        &mut noop,
    )
}

/// Strictly decode an `NLD1` binary Merkle-delta wire payload and independently typecheck ONLY
/// the delta declarations under an explicit [`KernelEvalMode`] and parameterized [`UnfoldObserver`].
pub fn verify_binary_delta_export_with_observer<O: UnfoldObserver>(
    base_checkpoint: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
    eval_mode: KernelEvalMode,
    observer: &mut O,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_delta_inner(
        base_checkpoint,
        delta_bytes,
        policy,
        eval_mode,
        observer,
        TargetBindingRequest::None,
    )
}

/// Replay an `NLD1` delta AND bind its target theorem to the symbol's exact code bytes and the
/// consumer's pinned meaning closure ([`DeltaCodeBinding`], audit findings C1/C2).
///
/// `policy` must name `target_root` and carry the consumer's `expected_statement`. The report's
/// [`BinaryDeltaKernelReport::meaning_closure_blake3`] is `Some` only on this path.
pub fn verify_binary_delta_export_with_code_binding(
    base_checkpoint: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
    eval_mode: KernelEvalMode,
    binding: &DeltaCodeBinding,
    exact_code: &[u8],
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    let mut noop = NoOpUnfoldObserver;
    verify_delta_inner(
        base_checkpoint,
        delta_bytes,
        policy,
        eval_mode,
        &mut noop,
        TargetBindingRequest::Verify {
            binding,
            exact_code,
        },
    )
}

/// Kernel-check a TRUSTED build of the consumer's specification and compute the
/// [`DeltaCodeBinding::meaning_closure_blake3`] for `expected_statement`, with `code_def` as
/// the hole.
///
/// The spec build defines the semantics the statement mentions and a placeholder code def (any
/// value of the right type); it needs no theorem. Run this only on the consumer's own spec
/// build: deriving a pin from the package being admitted would pin whatever that package says
/// and bind nothing.
pub fn derive_delta_meaning_closure_blake3(
    base_checkpoint: &BaseEnvCheckpoint,
    spec_delta_bytes: &[u8],
    expected_statement: &OptionBNoStdExprAst,
    code_def: &str,
    code_layout: ByteListLayout,
    limits: KernelCheckLimits,
) -> Result<[u8; 32], NoStdKernelError> {
    let policy = DeltaVerifyPolicy {
        target_root: None,
        expected_statement: None,
        max_wire_bytes: crate::binary_delta_export::MAX_DELTA_WIRE_BYTES,
        limits,
    };
    let mut noop = NoOpUnfoldObserver;
    let report = verify_delta_inner(
        base_checkpoint,
        spec_delta_bytes,
        &policy,
        KernelEvalMode::Standard,
        &mut noop,
        TargetBindingRequest::Derive {
            expected_statement,
            code_def,
            code_layout,
        },
    )?;
    report.meaning_closure_blake3().ok_or_else(|| {
        NoStdKernelError::new(
            E_DELTA_CODE_BINDING_MISMATCH,
            "meaning closure derivation produced no digest",
        )
    })
}

/// Extra target-theorem binding requested from [`verify_delta_inner`].
enum TargetBindingRequest<'b> {
    None,
    Verify {
        binding: &'b DeltaCodeBinding,
        exact_code: &'b [u8],
    },
    Derive {
        expected_statement: &'b OptionBNoStdExprAst,
        code_def: &'b str,
        code_layout: ByteListLayout,
    },
}

fn verify_delta_inner<O: UnfoldObserver>(
    base_checkpoint: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
    eval_mode: KernelEvalMode,
    observer: &mut O,
    request: TargetBindingRequest<'_>,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    let DeltaVerifyPolicy {
        ref target_root,
        ref expected_statement,
        max_wire_bytes,
        limits,
    } = *policy;

    validate_limits(&limits)?;

    let delta = decode_binary_delta_export_with_limit(delta_bytes, max_wire_bytes)
        .map_err(|e| NoStdKernelError::new(e.code, e.message))?;

    let overlay = build_delta_overlay(base_checkpoint, &delta)?;
    let pre_env = KernelEnvSource::DeltaOverlay {
        checkpoint: base_checkpoint,
        overlay: &overlay,
    };
    for (&nm, decl) in &overlay.decls {
        if decl.kind == ExportDeclKind::Axiom {
            let ax_name = pre_env.names().display(nm);
            let actual_digest = pre_env
                .compute_transitive_decl_digest_by_id(nm)
                .map_err(|e| NoStdKernelError::new(E_DELTA_FORBIDDEN_AXIOM, e.message))?;
            verify_permitted_axiom_admission(ax_name.as_bytes(), &actual_digest).map_err(
                |err| match err {
                    IndCoreError::ForgedAxiomDigest => NoStdKernelError::new(
                        E_DELTA_FORBIDDEN_AXIOM,
                        format!(
                            "forged delta axiom `{ax_name}`: transitive Merkle digest disagrees with pinned Lean 4.35 axiom"
                        ),
                    ),
                    _ => NoStdKernelError::new(
                        E_DELTA_FORBIDDEN_AXIOM,
                        format!("delta declares forbidden axiom `{ax_name}`"),
                    ),
                },
            )?;
        }
    }
    let topo_blocks = build_delta_topo_order(base_checkpoint, &overlay, &limits)?;

    let mut checker = KernelChecker::new_with_delta_mode_and_observer(
        base_checkpoint,
        &overlay,
        limits,
        eval_mode,
        observer,
    );
    let mut delta_summaries: Vec<VerifiedDeclSummary> =
        Vec::with_capacity(overlay.decl_order.len());

    for block in &topo_blocks {
        for &nm in block {
            let decl = overlay.decls.get(&nm).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta declaration `{}` missing", checker.dag.names().display(nm)),
                )
            })?;
            let summary = checker.check_decl(decl).map_err(|mut err| {
                err.message = format!(
                    "in delta decl `{}` ({}): {}",
                    checker.dag.names().display(nm),
                    decl.kind.as_str(),
                    err.message
                );
                err
            })?;
            delta_summaries.push(summary);
        }
    }

    let env = KernelEnvSource::DeltaOverlay {
        checkpoint: base_checkpoint,
        overlay: &overlay,
    };

    let mut target_decl: Option<(u32, &ExportDecl)> = None;
    let driver_target_policy = if let Some(ref root_str) = *target_root {
        let root_id = env.names().lookup_dotted(root_str).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("target root `{root_str}` absent from post-delta environment"),
            )
        })?;
        let root_decl = env.get_decl(root_id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("target root `{root_str}` has no verified declaration"),
            )
        })?;
        // Unconditionally require a monomorphic theorem for ANY policy targeting a root:
        // never allow a Def, Axiom, Inductive, or universe-polymorphic root to pass.
        if root_decl.kind != ExportDeclKind::Thm || !root_decl.level_params.is_empty() {
            return Err(NoStdKernelError::new(
                E_NOSTD_OPTB_STMT_MISMATCH,
                format!(
                    "target root `{root_str}` must be a monomorphic theorem (got kind={}, level_params={})",
                    root_decl.kind.as_str(),
                    root_decl.level_params.len(),
                ),
            ));
        }
        target_decl = Some((root_id, root_decl));
        if let Some(ref exp_ast) = *expected_statement {
            verify_env_exact_ast(env, root_decl.type_expr, exp_ast, 0)?;
            TargetRootPolicy::TargetWithStmt {
                present_in_env: true,
                is_thm: true,
                level_params_empty: true,
                exact_ast_matched: true,
            }
        } else {
            TargetRootPolicy::TargetNoStmt {
                present_in_env: true,
            }
        }
    } else if expected_statement.is_some() {
        return Err(NoStdKernelError::new(
            E_NOSTD_OPTB_STMT_MISMATCH,
            "DeltaVerifyPolicy.expected_statement requires target_root to be set",
        ));
    } else {
        TargetRootPolicy::NoTargetNoStmt
    };

    let sorted_delta_ids: Vec<u32> = overlay.decls.keys().copied().collect();
    let delta_base_hash = delta.base_closure_blake3();
    let KernelCheckLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = limits;
    let receipt = verify_export_delta_driver(
        &base_checkpoint.closure_blake3,
        &delta_base_hash,
        base_checkpoint.base_decl_count() as u64,
        u64::from(delta.base_decl_count()),
        &base_checkpoint.sorted_base_decl_ids,
        &sorted_delta_ids,
        base_checkpoint.base_permitted_axiom_mask,
        &delta_summaries,
        driver_target_policy,
        DriverLimits {
            max_steps,
            max_depth,
            max_expr_nodes,
            max_decls,
        },
        checker.steps,
        checker.exprs.base_len(),
        checker.exprs.delta_len(),
    )
    .map_err(delta_driver_error)?;

    let VerifiedDeltaReceipt {
        base_decl_count,
        delta_checked_decls,
        delta_checked_theorems,
        delta_checked_defs,
        permitted_axiom_mask,
        steps_used,
        delta_expr_nodes,
        total_expr_nodes,
    } = receipt;

    let meaning_closure_blake3 = match request {
        TargetBindingRequest::None => None,
        TargetBindingRequest::Verify {
            binding,
            exact_code,
        } => {
            let (Some((_, root_decl)), Some(_)) = (target_decl, expected_statement.as_ref()) else {
                return Err(NoStdKernelError::new(
                    E_DELTA_CODE_BINDING_MISMATCH,
                    "code binding requires target_root and a consumer-owned expected_statement",
                ));
            };
            Some(verify_code_binding(
                env,
                &overlay,
                root_decl.type_expr,
                binding,
                exact_code,
            )?)
        }
        TargetBindingRequest::Derive {
            expected_statement: spec_statement,
            code_def,
            code_layout,
        } => Some(derive_meaning_closure(
            env,
            &overlay,
            spec_statement,
            code_def,
            code_layout,
        )?),
    };
    let target_axioms_used = match target_decl {
        Some((root_id, _)) => Some(target_axiom_closure(env, base_checkpoint, &overlay, root_id)?),
        None => None,
    };

    // Environment-wide: permitted axioms present anywhere in base or delta. This is NOT the set
    // the target theorem depends on; see `target_axioms_used` for that.
    let axioms_used: Vec<String> = NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| match a {
            "propext" => (permitted_axiom_mask & AXIOM_BIT_PROPEXT) != 0,
            "Classical.choice" => (permitted_axiom_mask & AXIOM_BIT_CLASSICAL_CHOICE) != 0,
            "Quot.sound" => (permitted_axiom_mask & AXIOM_BIT_QUOT_SOUND) != 0,
            _ => false,
        })
        .map(|&a| a.to_string())
        .collect();

    Ok(BinaryDeltaKernelReport {
        base_closure_blake3: delta_base_hash,
        delta_payload_blake3: delta.delta_payload_blake3(),
        target_root: target_root.clone(),
        base_decl_count: base_decl_count as usize,
        delta_checked_decls,
        delta_checked_theorems,
        delta_checked_defs,
        axioms_used,
        target_axioms_used,
        meaning_closure_blake3,
        steps_used,
        delta_expr_nodes_allocated: delta_expr_nodes,
        total_expr_nodes_in_env: total_expr_nodes,
        delta_wire_bytes: delta.wire_bytes_len(),
    })
}

/// Map a delta-driver rejection to the kernel denial code that names what actually failed
/// (audit finding N1: these used to collapse into `E_KERNEL_FUEL_EXHAUSTED`).
fn delta_driver_error(err: DriverCoreError) -> NoStdKernelError {
    let (code, what): (&'static str, &str) = match err {
        DriverCoreError::DeltaBaseHashMismatch | DriverCoreError::DeltaBaseCountMismatch => {
            (E_DELTA_BASE_CLOSURE_MISMATCH, "base commitment")
        }
        DriverCoreError::DeltaDuplicateDecl => (E_DELTA_DUPLICATE_DECL, "duplicate delta declaration"),
        DriverCoreError::DeltaShadowsBaseDecl => {
            (E_DELTA_SHADOWS_BASE_DECL, "base-shadowing declaration")
        }
        DriverCoreError::ForbiddenAxiom | DriverCoreError::ForgedAxiomDigest => {
            (E_DELTA_FORBIDDEN_AXIOM, "axiom closure")
        }
        DriverCoreError::DeclLimitExceeded => {
            (E_KERNEL_DECL_LIMIT_EXCEEDED, "declaration limit overflow")
        }
        DriverCoreError::ArenaCapacityExceeded => (E_KERNEL_ALLOC_EXCEEDED, "arena capacity overflow"),
        DriverCoreError::UnknownConst => (E_KERNEL_UNKNOWN_CONST, "missing target root"),
        DriverCoreError::StatementBindingInvalid => {
            (E_NOSTD_OPTB_STMT_MISMATCH, "statement binding mismatch")
        }
        DriverCoreError::DeltaDagCycle => (E_KERNEL_CYCLIC_DECL, "cyclic delta declaration DAG"),
        DriverCoreError::InvalidLimits | DriverCoreError::FuelExhausted => {
            (E_KERNEL_FUEL_EXHAUSTED, "step fuel or limits")
        }
        DriverCoreError::DepthExceeded => (E_KERNEL_DEPTH_EXCEEDED, "logical depth"),
        DriverCoreError::UnboundBVar => (E_KERNEL_UNBOUND_BVAR, "unbound de Bruijn variable"),
        DriverCoreError::UniverseArityMismatch => {
            (E_KERNEL_UNIVERSE_ARITY_MISMATCH, "universe parameter arity")
        }
        DriverCoreError::NotAType => (E_KERNEL_NOT_A_TYPE, "non-type in type position"),
        DriverCoreError::NotAFunction => (E_KERNEL_NOT_A_FUNCTION, "application of a non-function"),
        DriverCoreError::TypeMismatch => (E_KERNEL_TYPE_MISMATCH, "type mismatch"),
        DriverCoreError::InvalidNatLit | DriverCoreError::UnpinnedLiteralType => {
            (E_KERNEL_INVALID_NAT_LIT, "literal or literal type")
        }
        DriverCoreError::InvalidProj => (E_KERNEL_INVALID_PROJ, "structure projection"),
        DriverCoreError::IllegalPropElim => (E_KERNEL_ILLEGAL_PROP_ELIM, "Prop elimination"),
        DriverCoreError::TheoremNotProp => (E_KERNEL_THEOREM_NOT_PROP, "theorem type outside Prop"),
        DriverCoreError::DuplicateLevelParam => {
            (E_KERNEL_UNBOUND_LEVEL_PARAM, "duplicate universe parameter")
        }
        DriverCoreError::UnpinnedNestedInductive => {
            (E_DELTA_UNPINNED_NESTED_INDUCTIVE, "unpinned nested inductive")
        }
        DriverCoreError::NonStrictlyPositive | DriverCoreError::InvalidCtor => {
            (E_KERNEL_INVALID_CTOR, "constructor")
        }
        DriverCoreError::InvalidInd => (E_KERNEL_INVALID_IND, "inductive declaration"),
        DriverCoreError::InvalidRec => (E_KERNEL_INVALID_REC, "recursor declaration"),
        DriverCoreError::InvalidQuot => (E_KERNEL_INVALID_QUOT, "quotient declaration"),
        DriverCoreError::InvalidDecl => (E_KERNEL_TYPE_MISMATCH, "malformed declaration"),
    };
    NoStdKernelError::new(code, format!("delta driver rejected {what}: {err:?}"))
}

/// Alias for [`verify_binary_delta_export`] for ergonomic call-site readability.
pub fn verify_delta_against_base_checkpoint(
    base_checkpoint: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export(base_checkpoint, delta_bytes, policy)
}

#[cfg(test)]
mod target_root_monomorphic_thm_tests {
    use super::*;
    use crate::binary_delta_export::encode_delta_from_text_export;
    use crate::lean_kernel_nostd::{checkpoint_base_env, BaseCheckpointRoots};
    use alloc::collections::BTreeSet;

    #[test]
    fn target_root_unconditionally_rejects_def_and_polymorphic_thm_even_without_expected_stmt() {
        let base_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BasePropDef\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"bvar\":1}\n",
            "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
            "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n"
        );
        let ckpt = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &KernelCheckLimits::default_nostd(),
        )
        .expect("checkpoint base");
        let base_names: BTreeSet<String> = ["BasePropDef".to_string()].into_iter().collect();

        // 1. Delta adds a `Def` (`DeltaDefRoot`) — MUST fail closed when targeted with `expected_statement: None`.
        let def_delta_ndjson = alloc::format!(
            "{base_ndjson}\
             {{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"DeltaDefRoot\"}}}}\n\
             {{\"ie\":5,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":10,\"safety\":\"safe\",\"type\":0,\"value\":5}}}}\n"
        );
        let def_nld1 = encode_delta_from_text_export(
            &def_delta_ndjson,
            &base_names,
            ckpt.closure_blake3(),
        )
        .expect("encode def delta");
        let def_err = verify_binary_delta_export(
            &ckpt,
            &def_nld1,
            &DeltaVerifyPolicy::for_target_root("DeltaDefRoot"),
        )
        .expect_err("Def target root must fail closed even when expected_statement is None");
        assert_eq!(def_err.code, E_NOSTD_OPTB_STMT_MISMATCH);

        // 2. Delta adds a universe-polymorphic `Thm` (`DeltaPolyThm`) — MUST fail closed when targeted.
        let poly_delta_ndjson = alloc::format!(
            "{base_ndjson}\
             {{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"DeltaPolyThm\"}}}}\n\
             {{\"in\":11,\"str\":{{\"pre\":0,\"str\":\"u\"}}}}\n\
             {{\"ie\":5,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"ie\":6,\"lam\":{{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}}}\n\
             {{\"ie\":7,\"lam\":{{\"binderInfo\":\"default\",\"body\":6,\"name\":2,\"type\":0}}}}\n\
             {{\"thm\":{{\"levelParams\":[11],\"name\":10,\"type\":5,\"value\":7}}}}\n"
        );
        let poly_nld1 = encode_delta_from_text_export(
            &poly_delta_ndjson,
            &base_names,
            ckpt.closure_blake3(),
        )
        .expect("encode poly thm delta");
        let poly_err = verify_binary_delta_export(
            &ckpt,
            &poly_nld1,
            &DeltaVerifyPolicy::for_target_root("DeltaPolyThm"),
        )
        .expect_err("universe-polymorphic Thm target root must fail closed");
        assert_eq!(poly_err.code, E_NOSTD_OPTB_STMT_MISMATCH);

        // 3. Base `Def` targeted directly also fails closed.
        let base_def_err = verify_binary_delta_export(
            &ckpt,
            &def_nld1,
            &DeltaVerifyPolicy::for_target_root("BasePropDef"),
        )
        .expect_err("base Def target root must fail closed");
        assert_eq!(base_def_err.code, E_NOSTD_OPTB_STMT_MISMATCH);
    }

    #[test]
    fn medium2_const_levels_pins_universes_and_rejects_substitution() {
        // Base defines universe-polymorphic `PolyProp.{u} : Prop := ∀ (P : Prop), P → P`.
        let base_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"PolyProp\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"il\":1,\"param\":2}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"bvar\":1}\n",
            "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":4,\"type\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":3,\"type\":0}}\n",
            "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[2],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n"
        );
        let ckpt = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &KernelCheckLimits::default_nostd(),
        )
        .expect("checkpoint base");
        let base_names: BTreeSet<String> = ["PolyProp".to_string()].into_iter().collect();

        // Delta proves `ThmU0 : PolyProp.{0}` and `ThmU1 : PolyProp.{1}`.
        let full_ndjson = alloc::format!(
            "{base_ndjson}\
             {{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"ThmU0\"}}}}\n\
             {{\"in\":11,\"str\":{{\"pre\":0,\"str\":\"ThmU1\"}}}}\n\
             {{\"il\":2,\"succ\":0}}\n\
             {{\"ie\":5,\"const\":{{\"name\":1,\"us\":[0]}}}}\n\
             {{\"ie\":6,\"const\":{{\"name\":1,\"us\":[2]}}}}\n\
             {{\"ie\":7,\"lam\":{{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}}}\n\
             {{\"ie\":8,\"lam\":{{\"binderInfo\":\"default\",\"body\":7,\"name\":3,\"type\":0}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":5,\"value\":8}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":11,\"type\":6,\"value\":8}}}}\n"
        );
        let nld1 = encode_delta_from_text_export(&full_ndjson, &base_names, ckpt.closure_blake3())
            .expect("encode delta");

        // Pinned `PolyProp.{0}` accepts `ThmU0` and REJECTS `ThmU1` (universe substitution)!
        let mut pol_u0 = DeltaVerifyPolicy::for_target_root("ThmU0");
        pol_u0.expected_statement = Some(OptionBNoStdExprAst::const_levels(
            "PolyProp",
            alloc::vec![OptionBNoStdLevelAst::from_nat(0)],
        ));
        verify_binary_delta_export(&ckpt, &nld1, &pol_u0)
            .expect("pinned PolyProp.{0} matches ThmU0");

        let mut pol_u1_expect_u0 = DeltaVerifyPolicy::for_target_root("ThmU1");
        pol_u1_expect_u0.expected_statement = Some(OptionBNoStdExprAst::const_levels(
            "PolyProp",
            alloc::vec![OptionBNoStdLevelAst::from_nat(0)],
        ));
        let err = verify_binary_delta_export(&ckpt, &nld1, &pol_u1_expect_u0)
            .expect_err("pinned PolyProp.{0} MUST reject ThmU1 (universe substitution)");
        assert_eq!(err.code, E_NOSTD_OPTB_STMT_MISMATCH);

        // Wrong arity (`PolyProp.{}`) also rejected!
        let mut pol_wrong_arity = DeltaVerifyPolicy::for_target_root("ThmU0");
        pol_wrong_arity.expected_statement =
            Some(OptionBNoStdExprAst::const_levels("PolyProp", alloc::vec![]));
        let err_arity = verify_binary_delta_export(&ckpt, &nld1, &pol_wrong_arity)
            .expect_err("wrong universe arity MUST be rejected");
        assert_eq!(err_arity.code, E_NOSTD_OPTB_STMT_MISMATCH);

        // Pinned `PolyProp.{1}` accepts `ThmU1`!
        let mut pol_u1 = DeltaVerifyPolicy::for_target_root("ThmU1");
        pol_u1.expected_statement = Some(OptionBNoStdExprAst::const_levels(
            "PolyProp",
            alloc::vec![OptionBNoStdLevelAst::from_nat(1)],
        ));
        verify_binary_delta_export(&ckpt, &nld1, &pol_u1)
            .expect("pinned PolyProp.{1} matches ThmU1");
    }

    #[test]
    fn medium1_proj_type_name_and_decl_detail_edges_covered_in_closure_and_axioms() {
        // Build a minimal base checkpoint containing `AxAnchor : Prop` (a valid theorem), then
        // simulate `AxAnchor` having `AXIOM_BIT_PROPEXT` in `base_axiom_masks` so we can test
        // `target_axiom_closure` reaching it strictly via (a) `Proj.type_name` and (b)
        // `ExportDeclDetail::Ind.ctors -> Ctor.type_expr`, PLUS verify exact root parity between
        // `statement_ast_roots` and `env.collect_expr_const_deps` on `Proj`!
        let base_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"AxAnchor\"}}\n",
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
        );
        let mut ckpt = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &KernelCheckLimits::default_nostd(),
        )
        .expect("checkpoint base");
        let base_names: BTreeSet<String> = ["AxAnchor".to_string()].into_iter().collect();

        // Mark `AxAnchor` in `ckpt.base_axiom_masks` as carrying `propext` (for axiom-walker unit test).
        let ax_anchor_id = ckpt
            .base_dag
            .names()
            .lookup_dotted("AxAnchor")
            .expect("AxAnchor id");
        ckpt.base_axiom_masks
            .insert(ax_anchor_id, AXIOM_BIT_PROPEXT);

        // Delta defines:
        // - `inductive PBox : Type | mk : Prop → PBox`
        // - `inductive AxWrap : Prop | mk : ((∀ P : Prop, P → P) → AxWrap)` — wait: reference `AxAnchor`
        //   inside `AxWrap.mk`'s type via `let _ := AxAnchor; ...` or a `PBox` whose ctor mentions `AxAnchor`!
        //   Let's make `PBox.mk : (let _ := AxAnchor; Prop) → PBox` so `PBox` reaches `AxAnchor`
        //   ONLY through `Proj.type_name = PBox` -> `Ind(PBox).ctors = [PBox.mk]` -> `AxAnchor`!
        let full_ndjson = alloc::format!(
            "{base_ndjson}\
             {{\"in\":20,\"str\":{{\"pre\":0,\"str\":\"PBox\"}}}}\n\
             {{\"in\":21,\"str\":{{\"pre\":20,\"str\":\"mk\"}}}}\n\
             {{\"in\":22,\"str\":{{\"pre\":0,\"str\":\"pboxVal\"}}}}\n\
             {{\"in\":23,\"str\":{{\"pre\":0,\"str\":\"projThm\"}}}}\n\
             {{\"il\":1,\"succ\":0}}\n\
             {{\"ie\":10,\"sort\":1}}\n\
             {{\"ie\":11,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"ie\":12,\"letE\":{{\"body\":0,\"name\":3,\"nonDep\":false,\"type\":4,\"value\":11}}}}\n\
             {{\"ie\":13,\"const\":{{\"name\":20,\"us\":[]}}}}\n\
             {{\"ie\":14,\"forallE\":{{\"binderInfo\":\"default\",\"body\":13,\"name\":2,\"type\":12}}}}\n\
             {{\"inductive\":{{\"ctors\":[{{\"cidx\":0,\"induct\":20,\"isUnsafe\":false,\"levelParams\":[],\"name\":21,\"numFields\":1,\"numParams\":0,\"type\":14}}],\"recs\":[],\"types\":[{{\"all\":[20],\"ctors\":[21],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":20,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":10}}]}}}}\n\
             {{\"ie\":15,\"const\":{{\"name\":21,\"us\":[]}}}}\n\
             {{\"ie\":16,\"app\":{{\"arg\":4,\"fn\":15}}}}\n\
             {{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":22,\"safety\":\"safe\",\"type\":13,\"value\":16}}}}\n\
             {{\"ie\":17,\"const\":{{\"name\":22,\"us\":[]}}}}\n\
             {{\"ie\":18,\"proj\":{{\"idx\":0,\"struct\":17,\"typeName\":20}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":23,\"type\":18,\"value\":6}}}}\n"
        );
        let nld1 = encode_delta_from_text_export(&full_ndjson, &base_names, ckpt.closure_blake3())
            .expect("encode proj delta");
        let expected_stmt = OptionBNoStdExprAst::Proj {
            type_name: "PBox".to_string(),
            idx: 0,
            struct_expr: alloc::boxed::Box::new(OptionBNoStdExprAst::Const("pboxVal".to_string())),
        };
        let mut pol = DeltaVerifyPolicy::for_target_root("projThm");
        pol.expected_statement = Some(expected_stmt.clone());
        let report = verify_binary_delta_export(&ckpt, &nld1, &pol).expect("projThm must verify");
        // Axiom closure MUST report `propext` reached via `Proj(PBox, 0, pboxVal)` -> `Ind(PBox).ctors` -> `PBox.mk` -> `AxAnchor`!
        assert_eq!(
            report.target_axioms_used(),
            Some(&["propext".to_string()][..]),
            "target_axioms_used must follow Proj.type_name and Ind.ctors detail edges"
        );

        // Also verify `statement_ast_roots` matches `env.collect_expr_const_deps` identically for `Proj`!
        let delta =
            crate::binary_delta_export::decode_binary_delta_export(&nld1).expect("decode nld1");
        let overlay = build_delta_overlay(&ckpt, &delta).expect("overlay");
        let env = KernelEnvSource::DeltaOverlay {
            checkpoint: &ckpt,
            overlay: &overlay,
        };
        let thm_id = env.names().lookup_dotted("projThm").expect("projThm");
        let thm_type = overlay.decls.get(&thm_id).expect("projThm decl").type_expr;
        let mut expr_roots = BTreeSet::new();
        env.collect_expr_const_deps(thm_type, &mut expr_roots)
            .expect("collect_expr_const_deps");
        let ast_roots: BTreeSet<u32> =
            crate::lean_kernel_nostd::code_binding::statement_ast_roots(env, &expected_stmt)
                .expect("statement_ast_roots")
                .into_iter()
                .collect();
        assert_eq!(
            ast_roots, expr_roots,
            "statement_ast_roots and collect_expr_const_deps must produce identical roots for Proj"
        );
        let pbox_id = env.names().lookup_dotted("PBox").expect("PBox");
        assert!(
            ast_roots.contains(&pbox_id),
            "Proj.type_name `PBox` must be in statement_ast_roots"
        );
    }
}
