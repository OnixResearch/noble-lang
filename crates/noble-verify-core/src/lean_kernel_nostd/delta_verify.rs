//! Binary Merkle-delta (`NLD1`) overlay builder, Verus-backed inductive-block SCC validator,
//! topological ordering, exact statement AST check, and incremental `#![no_std]` kernel replay.

use alloc::{collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec, vec::Vec};
use noble_pcc_elf_core::{
    dag_scc_core::is_valid_delta_str_segment,
    lean_kernel_ind_core::{
        classify_permitted_axiom_name,
        driver::{verify_export_delta_driver, DriverLimits, TargetRootPolicy, VerifiedDeclSummary, VerifiedDeltaReceipt},
        verify_nested_inductive_admission, verify_permitted_axiom_admission, IndCoreError,
    },
    lean_kernel_level_core::{check_delta_decl_no_shadowing_and_budget, validate_delta_dag_acyclic_with_ranks, validate_delta_non_shadowing, LeanKernelLevelError},
    tcb_parsers::export_dag_parse_core::check_export_dag_decl_kind_and_binding,
};
use crate::{
    binary_delta_export::{
        decode_binary_delta_export_with_limit, BinaryDeltaExport, DeltaDecl, DeltaDeclDetail, DeltaExpr, DeltaLevel,
        DeltaNameEntry, DeltaRecRule, E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL, E_DELTA_FORBIDDEN_AXIOM,
        E_DELTA_SHADOWS_BASE_DECL, E_DELTA_UNPINNED_NESTED_INDUCTIVE,
    },
    option_b_dag::{
        validate_ind_block_decls, verify_exact_ast_in_env, BinderInfo, ByteListLayout, ExportDecl, ExportDeclDetail,
        ExportDeclKind, ExportExpr, ExportLevel, ExportLit, ExportRecRule, OptionBNoStdExprAst, E_NOSTD_OPTB_STMT_MISMATCH,
        NOSTD_PERMITTED_AXIOMS,
    },
    recipe::ensure,
};
use super::{
    code_binding::{derive_meaning_closure, target_axiom_closure, verify_code_binding, DeltaCodeBinding, E_DELTA_CODE_BINDING_MISMATCH},
    collect_decl_detail_deps, map_driver_core_err, permitted_axiom_bit, push_unique, run_topo_dfs, scc_kind_rank,
    validate_limits, BaseEnvCheckpoint, BinaryDeltaKernelReport, DeltaEnvOverlay, DeltaVerifyPolicy, KernelCheckLimits,
    KernelChecker, KernelEnvSource, KernelEvalMode, NoOpUnfoldObserver, NoStdKernelError, UnfoldObserver, DELTA_ID_BIT,
    DELTA_NAME_BIT, E_KERNEL_ALLOC_EXCEEDED, E_KERNEL_CYCLIC_DECL, E_KERNEL_DECL_LIMIT_EXCEEDED, E_KERNEL_INVALID_CTOR,
    E_KERNEL_INVALID_IND, E_KERNEL_INVALID_REC, E_KERNEL_UNKNOWN_CONST,
};

#[inline] fn kerr(code: &'static str, msg: impl Into<String>) -> NoStdKernelError { NoStdKernelError::new(code, msg) }
#[inline] fn decode_binder_info_byte(b: u8) -> BinderInfo { match b { 1 => BinderInfo::Implicit, 2 => BinderInfo::StrictImplicit, 3 => BinderInfo::InstImplicit, _ => BinderInfo::Default } }
#[inline] fn d_id(x: u32) -> u64 { DELTA_ID_BIT | u64::from(x) }

pub(super) fn build_delta_overlay(checkpoint: &BaseEnvCheckpoint, delta: &BinaryDeltaExport, max_decls: usize) -> Result<DeltaEnvOverlay, NoStdKernelError> {
    ensure!(delta.base_closure_blake3() == checkpoint.closure_blake3 && (delta.base_decl_count() as usize) == checkpoint.base_decl_count(),
        kerr(E_DELTA_BASE_CLOSURE_MISMATCH, format!("delta base closure disagrees with checkpoint (delta={}, base={})", delta.base_decl_count(), checkpoint.base_decl_count())));
    let strings = delta.strings();
    for entry in delta.names() {
        if let DeltaNameEntry::Str { parent: _, str_idx } = *entry {
            let seg = strings.get(str_idx as usize).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("delta string idx {str_idx} OOB")))?;
            ensure!(is_valid_delta_str_segment(seg.as_bytes()), kerr(E_KERNEL_UNKNOWN_CONST, format!("illegal delta segment `{seg}`")));
        }
    }
    let name_count = delta.names().len();
    let (mut name_map, mut delta_names, mut delta_name_by_display) = (Vec::with_capacity(name_count.saturating_add(1)), Vec::new(), BTreeMap::new());
    name_map.push(0);
    for idx_1based in 1..=name_count {
        let disp = delta.display_name(idx_1based as u32);
        let mapped = if let Some(bid) = checkpoint.lookup_name_by_display(&disp) { bid }
        else if let Some(&ex) = delta_name_by_display.get(&disp) { ex }
        else {
            let local = u32::try_from(delta_names.len()).map_err(|_| kerr(E_KERNEL_ALLOC_EXCEEDED, "delta name ID overflow"))?;
            ensure!((local & DELTA_NAME_BIT) == 0, kerr(E_KERNEL_ALLOC_EXCEEDED, "delta name ID collided with DELTA_NAME_BIT"));
            let id = DELTA_NAME_BIT | local; delta_names.push(disp.clone()); delta_name_by_display.insert(disp, id); id
        };
        name_map.push(mapped);
    }
    let mut levels = Vec::with_capacity(delta.levels().len().saturating_add(1));
    levels.push(ExportLevel::Zero);
    for &dl in delta.levels() {
        levels.push(match dl {
            DeltaLevel::Succ(a) => ExportLevel::Succ(d_id(a)), DeltaLevel::Max(a, b) => ExportLevel::Max(d_id(a), d_id(b)),
            DeltaLevel::IMax(a, b) => ExportLevel::IMax(d_id(a), d_id(b)), DeltaLevel::Param(nm) => ExportLevel::Param(name_map[nm as usize]),
        });
    }
    let exprs: Vec<ExportExpr> = delta.exprs().iter().map(|de| match *de {
        DeltaExpr::BVar(v) => ExportExpr::BVar(v), DeltaExpr::Sort(lid) => ExportExpr::Sort(d_id(lid)),
        DeltaExpr::Const { name, ref us } => ExportExpr::Const { name: name_map[name as usize], us: us.iter().map(|&u| d_id(u)).collect() },
        DeltaExpr::App { fn_expr, arg_expr } => ExportExpr::App { fn_expr: d_id(fn_expr), arg_expr: d_id(arg_expr) },
        DeltaExpr::Lam { binder_name, binder_info, ty, body } => ExportExpr::Lam { binder_name: name_map[binder_name as usize], binder_info: decode_binder_info_byte(binder_info), ty: d_id(ty), body: d_id(body) },
        DeltaExpr::ForallE { binder_name, binder_info, ty, body } => ExportExpr::ForallE { binder_name: name_map[binder_name as usize], binder_info: decode_binder_info_byte(binder_info), ty: d_id(ty), body: d_id(body) },
        DeltaExpr::LetE { decl_name, ty, val, body, nondep } => ExportExpr::LetE { decl_name: name_map[decl_name as usize], ty: d_id(ty), val: d_id(val), body: d_id(body), nondep },
        DeltaExpr::NatLit(si) => ExportExpr::Lit(ExportLit::NatVal(strings[si as usize].clone())),
        DeltaExpr::StrLit(si) => ExportExpr::Lit(ExportLit::StrVal(strings[si as usize].clone())),
        DeltaExpr::Proj { type_name, idx, struct_expr } => ExportExpr::Proj { type_name: name_map[type_name as usize], idx, struct_expr: d_id(struct_expr) },
    }).collect();

    let (mut decls, mut decl_order) = (BTreeMap::new(), Vec::with_capacity(delta.decls().len()));
    let reject_base = |ids: &[u32], code: &'static str, msg: &str| -> Result<(), NoStdKernelError> {
        for &id in ids { ensure!(!checkpoint.verified_base_decl_ids.contains(&id), kerr(code, msg)); } Ok(())
    };
    for d in delta.decls() {
        let DeltaDecl { name: d_idx, kind, ref level_params, type_expr, value_expr, ref detail } = *d;
        let (disp, mapped_name) = (delta.display_name(d_idx), name_map[d_idx as usize]);
        let expected_len = check_delta_decl_no_shadowing_and_budget(
            checkpoint.base_decl_names.contains(&disp), checkpoint.verified_base_decl_ids.contains(&mapped_name),
            decls.contains_key(&mapped_name), decl_order.len(), max_decls,
        ).map_err(|err| match err {
            LeanKernelLevelError::DeltaShadowsBaseDecl => kerr(E_DELTA_SHADOWS_BASE_DECL, format!("delta `{disp}` shadows base decl")),
            LeanKernelLevelError::DeltaDuplicateDecl => kerr(E_DELTA_DUPLICATE_DECL, format!("duplicate delta decl `{disp}`")),
            _ => kerr(E_KERNEL_DECL_LIMIT_EXCEEDED, format!("delta decls exceed limit ({max_decls})")),
        })?;
        ensure!(kind != ExportDeclKind::Axiom || classify_permitted_axiom_name(disp.as_bytes()).is_some(), kerr(E_DELTA_FORBIDDEN_AXIOM, format!("delta declares forbidden axiom `{disp}`")));
        let mapped_detail = match *detail {
            DeltaDeclDetail::Axiom => ExportDeclDetail::Axiom, DeltaDeclDetail::Def { hints } => ExportDeclDetail::Def { hints },
            DeltaDeclDetail::Thm => ExportDeclDetail::Thm, DeltaDeclDetail::Opaque => ExportDeclDetail::Opaque,
            DeltaDeclDetail::Quot { quot_kind } => ExportDeclDetail::Quot { quot_kind },
            DeltaDeclDetail::Ind { num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive, num_nested } => {
                verify_nested_inductive_admission(num_nested, is_rec, true, false, false).map_err(|_| kerr(E_DELTA_UNPINNED_NESTED_INDUCTIVE, format!("delta ind `{disp}` unpinned num_nested={num_nested}")))?;
                let (mall, mctors): (Vec<u32>, Vec<u32>) = (all.iter().map(|&a| name_map[a as usize]).collect(), ctors.iter().map(|&c| name_map[c as usize]).collect());
                reject_base(&mall, E_KERNEL_INVALID_IND, "delta ind cannot reference base in `all`")?;
                reject_base(&mctors, E_KERNEL_INVALID_IND, "delta ind cannot claim base as ctor")?;
                ExportDeclDetail::Ind { num_params, num_indices, all: mall, ctors: mctors, is_rec, is_reflexive, num_nested }
            }
            DeltaDeclDetail::Ctor { induct, cidx, num_params, num_fields } => {
                let mind = name_map[induct as usize];
                reject_base(&[mind], E_KERNEL_INVALID_CTOR, "delta ctor cannot attach to base ind")?;
                ExportDeclDetail::Ctor { induct: mind, cidx, num_params, num_fields }
            }
            DeltaDeclDetail::Rec { ref all, num_params, num_indices, num_motives, num_minors, ref rules, k } => {
                let mall: Vec<u32> = all.iter().map(|&a| name_map[a as usize]).collect();
                reject_base(&mall, E_KERNEL_INVALID_REC, "delta rec cannot attach to base ind")?;
                let mrules = rules.iter().map(|&DeltaRecRule { ctor, nfields, rhs }| ExportRecRule { ctor: name_map[ctor as usize], nfields, rhs: d_id(rhs) }).collect();
                ExportDeclDetail::Rec { all: mall, num_params, num_indices, num_motives, num_minors, rules: mrules, k }
            }
        };
        let ed = ExportDecl { name: mapped_name, kind, level_params: level_params.iter().map(|&lp| name_map[lp as usize]).collect(), type_expr: d_id(type_expr), value_expr: value_expr.map(d_id), detail: mapped_detail };
        ensure!(decls.insert(mapped_name, ed).is_none(), kerr(E_DELTA_DUPLICATE_DECL, format!("duplicate delta decl `{disp}`")));
        decl_order.push(mapped_name);
        ensure!(decl_order.len() == expected_len, kerr(E_KERNEL_DECL_LIMIT_EXCEEDED, "delta decl count diverged from Verus budget"));
    }

    let (mut primary_by_ind, mut block_by_primary): (BTreeMap<u32, u32>, BTreeMap<u32, Vec<u32>>) = (BTreeMap::new(), BTreeMap::new());
    for (&nm, decl) in &decls {
        if let ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested: _ } = &decl.detail {
            let primary = all.first().copied().unwrap_or(nm);
            let entry = block_by_primary.entry(primary).or_default();
            for &a in all { primary_by_ind.insert(a, primary); push_unique(entry, a); }
            primary_by_ind.insert(nm, primary); push_unique(entry, nm);
            for &c in ctors { push_unique(entry, c); }
        }
    }
    for (&nm, decl) in &decls {
        let primary = match &decl.detail {
            ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => Some(primary_by_ind.get(induct).copied().unwrap_or(*induct)),
            ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => Some(all.first().and_then(|a| primary_by_ind.get(a).copied().or(Some(*a))).unwrap_or(nm)),
            ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ }
            | ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } => None,
        };
        if let Some(p) = primary { push_unique(block_by_primary.entry(p).or_default(), nm); }
    }
    let mut inductive_siblings: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (&primary, members) in &block_by_primary {
        let block_types: Vec<u32> = decls.get(&primary).and_then(|d| match &d.detail {
            ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } => Some(all.clone()), _ => None,
        }).unwrap_or_default();
        validate_ind_block_decls(&decls, &block_types, members).map_err(|m| kerr(E_KERNEL_INVALID_IND, format!("delta {m}")))?;
        for &m in &block_types { inductive_siblings.insert(m, members.clone()); }
    }

    let sorted_delta_ids: Vec<u32> = decls.keys().copied().collect();
    let delta_base_hash = delta.base_closure_blake3();
    validate_delta_non_shadowing(&checkpoint.closure_blake3, &delta_base_hash, checkpoint.base_decl_count() as u64, u64::from(delta.base_decl_count()), &checkpoint.sorted_base_decl_ids, &sorted_delta_ids)
        .map_err(|err| match err {
            LeanKernelLevelError::DeltaBaseHashMismatch | LeanKernelLevelError::DeltaBaseCountMismatch => kerr(E_DELTA_BASE_CLOSURE_MISMATCH, format!("Verus validate_delta_non_shadowing failed: {err:?}")),
            LeanKernelLevelError::DeltaDuplicateDecl => kerr(E_DELTA_DUPLICATE_DECL, "duplicate delta decl rejected by Verus"),
            _ => kerr(E_DELTA_SHADOWS_BASE_DECL, format!("delta non-shadowing gate rejected overlay: {err:?}")),
        })?;
    Ok(DeltaEnvOverlay { delta_names, delta_name_by_display, levels, exprs, decls, decl_order, inductive_siblings })
}

pub(super) fn build_delta_topo_order(checkpoint: &BaseEnvCheckpoint, overlay: &DeltaEnvOverlay, limits: &KernelCheckLimits) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    ensure!(overlay.decl_order.len() <= limits.max_decls, kerr(E_KERNEL_DECL_LIMIT_EXCEEDED, format!("delta decls ({}) > limit ({})", overlay.decl_order.len(), limits.max_decls)));
    let env = KernelEnvSource::DeltaOverlay { checkpoint, overlay };
    let (mut rep_of, mut block_members): (BTreeMap<u32, u32>, BTreeMap<u32, Vec<u32>>) = (BTreeMap::new(), BTreeMap::new());
    let register = |rep: u32, siblings: &[u32], rep_of: &mut BTreeMap<u32, u32>, bm: &mut BTreeMap<u32, Vec<u32>>| {
        let mut members = Vec::with_capacity(siblings.len());
        for &sib in siblings {
            if overlay.decls.contains_key(&sib) && !rep_of.contains_key(&sib) { rep_of.insert(sib, rep); members.push(sib); }
        }
        members.sort_by_key(|&m| scc_kind_rank(overlay.decls.get(&m).map(|d| d.kind)));
        bm.insert(rep, members);
    };
    for &nm in &overlay.decl_order {
        if rep_of.contains_key(&nm) { continue; }
        if let Some(sibs) = overlay.inductive_siblings.get(&nm) { register(nm, sibs, &mut rep_of, &mut block_members); }
        else if let Some(decl) = overlay.decls.get(&nm) {
            let pind = match &decl.detail {
                ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => Some(*induct),
                ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => all.first().copied(),
                ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ }
                | ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } => None,
            };
            if let Some(sibs) = pind.and_then(|p| overlay.inductive_siblings.get(&p)) { register(pind.unwrap_or(nm), sibs, &mut rep_of, &mut block_members); continue; }
            rep_of.insert(nm, nm); block_members.insert(nm, vec![nm]);
        }
    }
    let collect_block_deps = |rep: u32| -> Result<Vec<u32>, NoStdKernelError> {
        let members = block_members.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
        let is_ind = !members.is_empty() && members.iter().all(|&m| overlay.decls.get(&m).is_some_and(|d| matches!(d.kind, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec)));
        let mut raw_deps = BTreeSet::new();
        for &m in &members { collect_decl_detail_deps(&env, overlay.decls.get(&m).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("delta decl `{}` missing", env.names().display(m))))?, &mut raw_deps)?; }
        let (mut dep_reps, mut seen) = (Vec::with_capacity(raw_deps.len()), BTreeSet::new());
        for dep in raw_deps {
            if checkpoint.verified_base_decl_ids.contains(&dep) { continue; }
            ensure!(overlay.decls.contains_key(&dep), kerr(E_KERNEL_UNKNOWN_CONST, format!("delta `{}` refs undeclared `{}`", env.names().display(rep), env.names().display(dep))));
            let drep = *rep_of.get(&dep).unwrap_or(&dep);
            if drep == rep { ensure!(is_ind, kerr(E_KERNEL_CYCLIC_DECL, format!("self-cyclic delta `{}`", env.names().display(rep)))); continue; }
            if seen.insert(drep) { dep_reps.push(drep); }
        }
        Ok(dep_reps)
    };
    let topo_blocks = run_topo_dfs(&overlay.decl_order, &rep_of, &block_members, limits.max_decls, collect_block_deps, |id| env.names().display(id))?;
    let (mut rep_to_idx, mut ranks, mut edge_src, mut edge_dst) = (BTreeMap::new(), Vec::with_capacity(topo_blocks.len()), Vec::new(), Vec::new());
    for (idx, members) in topo_blocks.iter().enumerate() { ranks.push(idx); for &m in members { rep_to_idx.insert(*rep_of.get(&m).unwrap_or(&m), idx); } }
    for (dst, members) in topo_blocks.iter().enumerate() {
        if let Some(&first_m) = members.first() {
            for dep_rep in collect_block_deps(*rep_of.get(&first_m).unwrap_or(&first_m))? {
                edge_src.push(rep_to_idx.get(&dep_rep).copied().ok_or_else(|| kerr(E_KERNEL_CYCLIC_DECL, "delta topo rank missing dep"))?);
                edge_dst.push(dst);
            }
        }
    }
    validate_delta_dag_acyclic_with_ranks(topo_blocks.len(), &edge_src, &edge_dst, &ranks).map_err(|err| kerr(E_KERNEL_CYCLIC_DECL, format!("delta DAG rank check failed: {err:?}")))?;
    Ok(topo_blocks)
}

pub fn verify_binary_delta_export(base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export_with_mode(base_checkpoint, delta_bytes, policy, KernelEvalMode::Standard)
}
pub fn verify_binary_delta_export_with_mode(base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy, eval_mode: KernelEvalMode) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export_with_observer(base_checkpoint, delta_bytes, policy, eval_mode, &mut NoOpUnfoldObserver)
}
pub fn verify_binary_delta_export_with_observer<O: UnfoldObserver>(base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy, eval_mode: KernelEvalMode, observer: &mut O) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_delta_inner(base_checkpoint, delta_bytes, policy, eval_mode, observer, TargetBindingRequest::None)
}
pub fn verify_binary_delta_export_with_code_binding(base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy, eval_mode: KernelEvalMode, binding: &DeltaCodeBinding, exact_code: &[u8]) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_delta_inner(base_checkpoint, delta_bytes, policy, eval_mode, &mut NoOpUnfoldObserver, TargetBindingRequest::Verify { binding, exact_code })
}
pub fn derive_delta_meaning_closure_blake3(base_checkpoint: &BaseEnvCheckpoint, spec_delta_bytes: &[u8], expected_statement: &OptionBNoStdExprAst, code_def: &str, code_layout: ByteListLayout, limits: KernelCheckLimits) -> Result<[u8; 32], NoStdKernelError> {
    let policy = DeltaVerifyPolicy { target_root: None, expected_statement: None, max_wire_bytes: crate::binary_delta_export::MAX_DELTA_WIRE_BYTES, limits };
    let report = verify_delta_inner(base_checkpoint, spec_delta_bytes, &policy, KernelEvalMode::Standard, &mut NoOpUnfoldObserver, TargetBindingRequest::Derive { expected_statement, code_def, code_layout })?;
    report.meaning_closure_blake3().ok_or_else(|| kerr(E_DELTA_CODE_BINDING_MISMATCH, "meaning closure derivation produced no digest"))
}
pub fn verify_delta_against_base_checkpoint(base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export(base_checkpoint, delta_bytes, policy)
}

enum TargetBindingRequest<'b> {
    None,
    Verify { binding: &'b DeltaCodeBinding, exact_code: &'b [u8] },
    Derive { expected_statement: &'b OptionBNoStdExprAst, code_def: &'b str, code_layout: ByteListLayout },
}

fn verify_delta_inner<O: UnfoldObserver>(base_checkpoint: &BaseEnvCheckpoint, delta_bytes: &[u8], policy: &DeltaVerifyPolicy, eval_mode: KernelEvalMode, observer: &mut O, request: TargetBindingRequest<'_>) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    let DeltaVerifyPolicy { ref target_root, ref expected_statement, max_wire_bytes, limits } = *policy;
    validate_limits(&limits)?;
    let delta = decode_binary_delta_export_with_limit(delta_bytes, max_wire_bytes).map_err(|e| kerr(e.code, e.message))?;
    let overlay = build_delta_overlay(base_checkpoint, &delta, limits.max_decls)?;
    let env = KernelEnvSource::DeltaOverlay { checkpoint: base_checkpoint, overlay: &overlay };
    for (&nm, decl) in &overlay.decls {
        if decl.kind == ExportDeclKind::Axiom {
            let ax_name = env.names().display(nm);
            let actual = env.compute_transitive_decl_digest_by_id(nm).map_err(|e| kerr(E_DELTA_FORBIDDEN_AXIOM, e.message))?;
            verify_permitted_axiom_admission(ax_name.as_bytes(), &actual).map_err(|err| match err {
                IndCoreError::ForgedAxiomDigest => kerr(E_DELTA_FORBIDDEN_AXIOM, format!("forged delta axiom `{ax_name}`")),
                _ => kerr(E_DELTA_FORBIDDEN_AXIOM, format!("delta declares forbidden axiom `{ax_name}`")),
            })?;
        }
    }
    let topo_blocks = build_delta_topo_order(base_checkpoint, &overlay, &limits)?;
    let mut checker = KernelChecker::new_with_delta_mode_and_observer(base_checkpoint, &overlay, limits, eval_mode, observer);
    let mut delta_summaries: Vec<VerifiedDeclSummary> = Vec::with_capacity(overlay.decl_order.len());
    for &nm in topo_blocks.iter().flatten() {
        let decl = overlay.decls.get(&nm).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("delta decl `{}` missing", env.names().display(nm))))?;
        delta_summaries.push(checker.check_decl_with_ctx(decl, "delta decl")?);
    }

    let mut target_decl: Option<(u32, &ExportDecl)> = None;
    let driver_target_policy = if let Some(ref root_str) = *target_root {
        let root_id = env.names().lookup_dotted(root_str).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("target root `{root_str}` absent")))?;
        let root_decl = env.get_decl(root_id).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("target root `{root_str}` unverified")))?;
        ensure!(root_decl.kind == ExportDeclKind::Thm && check_export_dag_decl_kind_and_binding(root_decl.kind.tag(), false, true, root_decl.value_expr.is_some(), root_decl.level_params.len(), true).is_ok(),
            kerr(E_NOSTD_OPTB_STMT_MISMATCH, format!("target root `{root_str}` must be a monomorphic theorem")));
        target_decl = Some((root_id, root_decl));
        if let Some(ref exp_ast) = *expected_statement {
            verify_exact_ast_in_env(&env, root_decl.type_expr, exp_ast, E_NOSTD_OPTB_STMT_MISMATCH, 0).map_err(|e| kerr(e.code, e.message))?;
            TargetRootPolicy::TargetWithStmt { present_in_env: true, is_thm: true, level_params_empty: true, exact_ast_matched: true }
        } else { TargetRootPolicy::TargetNoStmt { present_in_env: true } }
    } else {
        ensure!(expected_statement.is_none(), kerr(E_NOSTD_OPTB_STMT_MISMATCH, "expected_statement requires target_root"));
        TargetRootPolicy::NoTargetNoStmt
    };

    let (sorted_delta_ids, delta_base_hash): (Vec<u32>, [u8; 32]) = (overlay.decls.keys().copied().collect(), delta.base_closure_blake3());
    let KernelCheckLimits { max_steps, max_depth, max_expr_nodes, max_decls } = limits;
    let VerifiedDeltaReceipt { base_decl_count, delta_checked_decls, delta_checked_theorems, delta_checked_defs, permitted_axiom_mask, steps_used, delta_expr_nodes, total_expr_nodes } =
        verify_export_delta_driver(
            &base_checkpoint.closure_blake3, &delta_base_hash, base_checkpoint.base_decl_count() as u64, u64::from(delta.base_decl_count()),
            &base_checkpoint.sorted_base_decl_ids, &sorted_delta_ids, base_checkpoint.base_permitted_axiom_mask, &delta_summaries,
            driver_target_policy, DriverLimits { max_steps, max_depth, max_expr_nodes, max_decls },
            checker.steps, checker.exprs.base_len(), checker.exprs.delta_len(),
        ).map_err(|err| map_driver_core_err(err, &limits, E_DELTA_FORBIDDEN_AXIOM, true))?;

    let meaning_closure_blake3 = match request {
        TargetBindingRequest::None => None,
        TargetBindingRequest::Verify { binding, exact_code } => {
            let (Some((_, rd)), Some(_)) = (target_decl, expected_statement.as_ref()) else { return Err(kerr(E_DELTA_CODE_BINDING_MISMATCH, "code binding requires target_root and expected_statement")); };
            Some(verify_code_binding(env, &overlay, rd.type_expr, binding, exact_code)?)
        }
        TargetBindingRequest::Derive { expected_statement: s, code_def, code_layout } => Some(derive_meaning_closure(env, &overlay, s, code_def, code_layout)?),
    };
    let target_axioms_used = match target_decl { Some((rid, _)) => Some(target_axiom_closure(env, base_checkpoint, &overlay, rid)?), None => None };
    let axioms_used = NOSTD_PERMITTED_AXIOMS.iter().filter(|&&a| permitted_axiom_bit(a).is_some_and(|b| (permitted_axiom_mask & b) != 0)).map(|&a| a.to_string()).collect();

    Ok(BinaryDeltaKernelReport {
        base_closure_blake3: delta_base_hash, delta_payload_blake3: delta.delta_payload_blake3(), target_root: target_root.clone(),
        base_decl_count: base_decl_count as usize, delta_checked_decls, delta_checked_theorems, delta_checked_defs,
        axioms_used, target_axioms_used, meaning_closure_blake3, steps_used,
        delta_expr_nodes_allocated: delta_expr_nodes, total_expr_nodes_in_env: total_expr_nodes, delta_wire_bytes: delta.wire_bytes_len(),
    })
}
