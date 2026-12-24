#![forbid(unsafe_code)]
//! Consumer-Owned Option B Statement AST & Value-Binding Builder (closes Soundness Audit C2).

use noble_pcc_elf_core::optb_stmt_core::{validate_consumer_statement_binding, validate_option_b_theorem_shape, CoreOptionBTheoremShape, CoreProgBindingMode, CoreStatementBindingInput, OptBStmtCoreError};
use noble_ssa_ast::{LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent};
use noble_verify_core::linked_admission::{BuiltinCalleeKind, ResolvedLinkedCallee, ValidatedLinkedGraph};

use super::check::decode_hex_32;
use super::custody::ReleaseDenial;
use super::option_b_sandbox::{encode_hex32, OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBStatementAuthority, OptionBTargetBinding};
use super::receipt::VerificationDepth;

#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum ArtifactByteListLayout { FlatListUInt8, ChunkedListOfLists }
impl ArtifactByteListLayout { pub const fn is_chunked(self) -> bool { matches!(self, Self::ChunkedListOfLists) } }
#[derive(Clone, Debug, PartialEq, Eq)] pub enum OptionBProgBindingMode { DirectExactDef, CompanionProgEq { theorem_name: String } }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct BehavioralSpecPin { pub expected_ast_blake3: [u8; 32] }
impl BehavioralSpecPin { pub fn definition_name(&self) -> String { format!("NobleSpec.h{}", encode_hex32(&self.expected_ast_blake3)) } }

pub const E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED: &str = "E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED";
pub const E_OPTB_UNSUPPORTED_CALLEE_KIND: &str = "E_OPTB_UNSUPPORTED_CALLEE_KIND";
pub const E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED: &str = "E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED";

#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum OptionBTheoremShape { StoreWorldLinked { max_stack_bytes: u64 }, RegAllocLinked }
#[derive(Clone, Debug)]
pub struct ConsumerStoreWorldSpec<'a> {
    pub parsed_ssa: &'a StoreWorldSsaProgram, pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32], pub artifact_len: usize, pub artifact_layout: ArtifactByteListLayout, pub theorem_name: &'a str,
    pub artifact_def_name: &'a str, pub prog_def_name: &'a str, pub entry_pre_def_name: &'a str, pub max_stack_bytes: u64,
    pub prog_binding_mode: OptionBProgBindingMode, pub nonvacuous_theorem_name: &'a str, pub behavioral_spec: Option<&'a BehavioralSpecPin>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerBuiltObligation { binding: OptionBTargetBinding, expected_theorem_ast: OptionBExprAst, depth: VerificationDepth, pub(super) max_stack_bytes: u64 }
impl ConsumerBuiltObligation {
    pub fn binding(&self) -> &OptionBTargetBinding { &self.binding }
    pub fn expected_theorem_ast(&self) -> &OptionBExprAst { &self.expected_theorem_ast }
    pub const fn authority(&self) -> OptionBStatementAuthority { OptionBStatementAuthority::ConsumerGenerated }
    pub(super) const fn depth(&self) -> VerificationDepth { self.depth }
}

fn c(name: &str) -> OptionBExprAst { OptionBExprAst::Const(name.into()) }
fn bv(idx: u64) -> OptionBExprAst { OptionBExprAst::BVar(idx) }
fn app(head: OptionBExprAst, args: Vec<OptionBExprAst>) -> OptionBExprAst { OptionBExprAst::app_chain(head, args) }
fn nat_lit(d: &str) -> OptionBExprAst { app(c("OfNat.ofNat"), vec![c("Nat"), OptionBExprAst::NatVal(d.into()), app(c("instOfNatNat"), vec![OptionBExprAst::NatVal(d.into())])]) }
fn nat_usize(v: usize) -> OptionBExprAst { nat_lit(&v.to_string()) }
fn nat_u64(v: u64) -> OptionBExprAst { nat_lit(&v.to_string()) }
fn list_ast(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst { elems.into_iter().rev().fold(app(c("List.nil"), vec![elem_ty.clone()]), |acc, e| app(c("List.cons"), vec![elem_ty.clone(), e, acc])) }
fn forall_e(ty: OptionBExprAst, body: OptionBExprAst) -> OptionBExprAst { OptionBExprAst::ForallE { ty: Box::new(ty), body: Box::new(body) } }
fn exists_e(ty: OptionBExprAst, body: OptionBExprAst) -> OptionBExprAst { app(c("Exists"), vec![ty.clone(), OptionBExprAst::Lam { ty: Box::new(ty), body: Box::new(body) }]) }
fn eq_ast(ty: OptionBExprAst, lhs: OptionBExprAst, rhs: OptionBExprAst) -> OptionBExprAst { app(c("Eq"), vec![ty, lhs, rhs]) }
fn le_nat(lhs: OptionBExprAst, rhs: OptionBExprAst) -> OptionBExprAst { app(c("LE.le"), vec![c("Nat"), c("instLENat"), lhs, rhs]) }
fn and_chain(items: Vec<OptionBExprAst>) -> OptionBExprAst { let mut it = items.into_iter().rev(); it.next().map_or_else(|| c("True"), |f| it.fold(f, |acc, i| app(c("And"), vec![i, acc]))) }
fn bv64_ty() -> OptionBExprAst { app(c("BitVec"), vec![nat_lit("64")]) }
fn proj_field(prefix: &str, f: &str, d: u64) -> OptionBExprAst { app(c(&format!("{prefix}.{f}")), vec![bv(d)]) }
fn rsp_mod16_eq_8(rsp: OptionBExprAst) -> OptionBExprAst { eq_ast(c("Nat"), app(c("HMod.hMod"), vec![c("Nat"), c("Nat"), c("Nat"), app(c("instHMod"), vec![c("Nat"), c("Nat.instMod")]), app(c("BitVec.toNat"), vec![nat_lit("64"), rsp]), nat_lit("16")]), nat_lit("8")) }

pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> Result<OptionBExprAst, ReleaseDenial> {
    let sw = |ctor: &str, args: Vec<OptionBExprAst>| app(c(&format!("X86_64StoreWorldSem.StoreWorldStmt.{ctor}")), args);
    let rc_ast = |rc: MemRegionClass| c(match rc { MemRegionClass::Ram => "X86_64StoreWorldSem.MemRegionClass.ram", MemRegionClass::MmioVolatile => "X86_64StoreWorldSem.MemRegionClass.mmioVolatile" });
    let lw_ast = |w: LoadWidth| c(match w { LoadWidth::U8 => "X86_64CallLinkSem.LoadWidth.u8", LoadWidth::U16 => "X86_64CallLinkSem.LoadWidth.u16", LoadWidth::U32 => "X86_64CallLinkSem.LoadWidth.u32", LoadWidth::U64 => "X86_64CallLinkSem.LoadWidth.u64" });
    let sw_w_ast = |w: StoreWidth| c(match w { StoreWidth::U8 => "X86_64StoreWorldSem.StoreWidth.u8", StoreWidth::U16 => "X86_64StoreWorldSem.StoreWidth.u16", StoreWidth::U32 => "X86_64StoreWorldSem.StoreWidth.u32", StoreWidth::U64 => "X86_64StoreWorldSem.StoreWidth.u64" });
    let call_a = |dst, idx, h: &str, args: &[usize]| vec![nat_usize(dst), nat_usize(idx), OptionBExprAst::StrVal(h.into()), list_ast(&c("Nat"), args.iter().copied().map(nat_usize).collect())];
    Ok(match stmt {
        StoreWorldStmt::Nop => c("X86_64StoreWorldSem.StoreWorldStmt.nop"),
        StoreWorldStmt::SetConst { dst, imm } => sw("setConst", vec![nat_usize(*dst), app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_u64(*imm)])]),
        StoreWorldStmt::Copy { dst, src } => sw("copy", vec![nat_usize(*dst), nat_usize(*src)]),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => sw("binOp", vec![c(match op {
            ScalarBinOp::Add => "X86_64CallLinkSem.ScalarBinOp.add", ScalarBinOp::Sub => "X86_64CallLinkSem.ScalarBinOp.sub", ScalarBinOp::Mul => "X86_64CallLinkSem.ScalarBinOp.mul", ScalarBinOp::Band => "X86_64CallLinkSem.ScalarBinOp.band",
            ScalarBinOp::Bor => "X86_64CallLinkSem.ScalarBinOp.bor", ScalarBinOp::Bxor => "X86_64CallLinkSem.ScalarBinOp.bxor", ScalarBinOp::Shl => "X86_64CallLinkSem.ScalarBinOp.shl", ScalarBinOp::Shr => "X86_64CallLinkSem.ScalarBinOp.shr",
            ScalarBinOp::Eq => "X86_64CallLinkSem.ScalarBinOp.eq", ScalarBinOp::Ne => "X86_64CallLinkSem.ScalarBinOp.ne", ScalarBinOp::Ult => "X86_64CallLinkSem.ScalarBinOp.ult", ScalarBinOp::Ule => "X86_64CallLinkSem.ScalarBinOp.ule",
            ScalarBinOp::Slt => "X86_64CallLinkSem.ScalarBinOp.slt", ScalarBinOp::Sle => "X86_64CallLinkSem.ScalarBinOp.sle",
        }), nat_usize(*dst), nat_usize(*lhs), nat_usize(*rhs)]),
        StoreWorldStmt::Load { rc, width, dst, base, idx } => sw("load", vec![rc_ast(*rc), lw_ast(*width), nat_usize(*dst), nat_usize(*base), nat_usize(*idx)]),
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => sw("loadBE", vec![rc_ast(*rc), lw_ast(*width), nat_usize(*dst), nat_usize(*base), nat_usize(*idx)]),
        StoreWorldStmt::Store { rc, width, base, idx, val } => sw("store", vec![rc_ast(*rc), sw_w_ast(*width), nat_usize(*base), nat_usize(*idx), nat_usize(*val)]),
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => sw("storeBE", vec![rc_ast(*rc), sw_w_ast(*width), nat_usize(*base), nat_usize(*idx), nat_usize(*val)]),
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => sw("call", call_a(*dst, *callee_idx, callee_hash.as_str(), args)),
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => sw("callSW", call_a(*dst, *callee_idx, callee_hash.as_str(), args)),
        StoreWorldStmt::IfNz { cond, then_body, else_body } => sw("ifNz", vec![nat_usize(*cond), store_world_stmt_to_optb_ast(then_body)?, store_world_stmt_to_optb_ast(else_body)?]),
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => sw("forLoop", vec![nat_usize(*count_slot), nat_usize(*iter_slot), store_world_stmt_to_optb_ast(body)?]),
        StoreWorldStmt::Pair(s1, s2) => sw("pair", vec![store_world_stmt_to_optb_ast(s1)?, store_world_stmt_to_optb_ast(s2)?]),
        StoreWorldStmt::BreakIf { cond_slot } => return Err(ReleaseDenial::new("E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW", format!("BreakIf (cond_slot={cond_slot}) requires NobleBoundedBreakSem.SWBreakStmt"))),
    })
}

pub fn store_world_prog_to_optb_ast(prog: &StoreWorldSsaProgram) -> Result<OptionBExprAst, ReleaseDenial> {
    Ok(app(c("X86_64StoreWorldSem.StoreWorldProg.mk"), vec![nat_usize(prog.num_slots()), nat_usize(prog.frame_bytes()), store_world_stmt_to_optb_ast(prog.body())?, nat_usize(prog.ret_slot()), c(if prog.entry_pre().has_world_token { "Bool.true" } else { "Bool.false" })]))
}

pub fn store_world_entry_pre_to_optb_ast(pre: &StoreWorldEntryPre) -> Result<OptionBExprAst, ReleaseDenial> {
    let StoreWorldEntryPre { readable_const, writable_const, readable_slices, writable_tables, arg_bounds, has_world_token } = pre;
    let pair_ty = app(c("Prod"), vec![c("Nat"), c("Nat")]); let triple_ty = app(c("Prod"), vec![c("Nat"), pair_ty.clone()]);
    let mk_pair = |a, b| app(c("Prod.mk"), vec![c("Nat"), c("Nat"), a, b]);
    let mk_triple = |a, b, d| app(c("Prod.mk"), vec![c("Nat"), pair_ty.clone(), a, mk_pair(b, d)]);
    let opt_none = app(c("Option.none"), vec![c("Nat")]);
    let wt_elems = writable_tables.iter().map(|t| {
        let WritableTableExtent { ptr_arg, cap_arg, elem_stride: _, max_cap } = *t;
        let shift = t.stride_shift().map_err(|e| ReleaseDenial::new("E_OPTB_INVALID_ENTRY_PRE", format!("bad writable table stride: {e}")))?;
        Ok(app(c("X86_64CallLinkSem.TableExtentSpec.mk"), vec![nat_usize(ptr_arg), nat_usize(cap_arg), nat_usize(shift), nat_u64(max_cap), opt_none.clone(), opt_none.clone()]))
    }).collect::<Result<Vec<_>, ReleaseDenial>>()?;
    Ok(app(c("X86_64StoreWorldSem.StoreWorldEntryPre.mk"), vec![
        list_ast(&pair_ty, readable_const.iter().map(|&(a, b)| mk_pair(nat_usize(a), nat_u64(b))).collect()),
        list_ast(&pair_ty, writable_const.iter().map(|&(a, b)| mk_pair(nat_usize(a), nat_u64(b))).collect()),
        list_ast(&triple_ty, readable_slices.iter().map(|&(a, b, d)| mk_triple(nat_usize(a), nat_usize(b), nat_u64(d))).collect()),
        list_ast(&c("X86_64CallLinkSem.TableExtentSpec"), wt_elems),
        list_ast(&triple_ty, arg_bounds.iter().map(|&(a, lo, hi)| mk_triple(nat_usize(a), nat_u64(lo), nat_u64(hi))).collect()),
        c(if *has_world_token { "Bool.true" } else { "Bool.false" }),
    ]))
}

pub fn build_store_world_pcc_sound_stmt_ast(prog_def: &str, entry_pre_def: &str, artifact_def: &str, layout: ArtifactByteListLayout, max_stack_bytes: u64) -> OptionBExprAst { build_sw_stmt_ast_inner(prog_def, entry_pre_def, artifact_def, artifact_def, layout, max_stack_bytes, None) }
pub fn build_store_world_linked_pcc_sound_stmt_ast(prog_def: &str, entry_pre_def: &str, caller_def: &str, artifact_def: &str, layout: ArtifactByteListLayout, max_stack_bytes: u64, linked_graph: &ValidatedLinkedGraph) -> OptionBExprAst { build_sw_stmt_ast_inner(prog_def, entry_pre_def, caller_def, artifact_def, layout, max_stack_bytes, Some(linked_graph)) }

fn linked_table_asts(linked_graph: Option<&ValidatedLinkedGraph>) -> (OptionBExprAst, OptionBExprAst, bool) {
    let direct = linked_graph.map_or(&[][..], ValidatedLinkedGraph::direct_callees);
    (list_ast(&c("X86_64CallLinkSem.LinkedCallee"), direct.iter().map(|lc| c(lc.lean_linked_callee_ident())).collect()), list_ast(&c("X86_64CallLinkSem.LinkEntry"), direct.iter().map(|lc| app(c("X86_64CallLinkSem.LinkedCallee.toLinkEntry"), vec![c(lc.lean_linked_callee_ident())])).collect()), !direct.is_empty())
}

fn build_sw_stmt_ast_inner(prog_def: &str, entry_pre_def: &str, caller_def: &str, artifact_def: &str, layout: ArtifactByteListLayout, max_stack_bytes: u64, linked_graph: Option<&ValidatedLinkedGraph>) -> OptionBExprAst {
    let (callees, links, is_linked) = linked_table_asts(linked_graph);
    let (d, init_d) = (u64::from(is_linked), 11u64.saturating_add(u64::from(is_linked)));
    let (init_f, post_f) = (|f, k| proj_field("X86_64MemSem.MemAbiInitState", f, k), |f, k| proj_field("X86_64CallLinkSem.CallLinkState", f, k));
    let chunks_of = |def: &str| if layout.is_chunked() { c(def) } else { list_ast(&app(c("List"), vec![c("UInt8")]), vec![c(def)]) };
    let art_expr = if layout.is_chunked() { app(c("List.flatten"), vec![c("UInt8"), c(artifact_def)]) } else { c(artifact_def) };
    let validator_conj = eq_ast(c("Bool"), app(c("X86_64StoreWorldSem.validateStoreWorldLinked"), vec![c(prog_def), callees.clone(), chunks_of(caller_def), chunks_of(artifact_def)]), c("Bool.true"));
    let init_state = app(c("X86_64CallLinkSem.initCallLinkState"), vec![bv(init_d), bv(10u64.saturating_add(d)), bv(9u64.saturating_add(d)), bv(8u64.saturating_add(d))]);
    let mut exec_args = vec![art_expr, callees, bv(2u64.saturating_add(d)), bv(1u64.saturating_add(d))];
    if is_linked { exec_args.push(bv(1)); } exec_args.extend([init_state, bv(0)]);
    let mut body = vec![app(c(if is_linked { "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes" } else { "X86_64StoreWorldSem.ExecStoreWorldLinked" }), exec_args), le_nat(bv(1u64.saturating_add(d)), app(c("X86_64StoreWorldSem.swStepBound"), vec![c(prog_def), links.clone(), bv(init_d)]))];
    if is_linked { body.push(le_nat(bv(1), app(c("X86_64StoreWorldSem.swInclusiveStepBound"), vec![c(prog_def), links.clone(), bv(init_d)]))); }
    body.extend([
        eq_ast(c("Bool"), post_f("halted", 0), c("Bool.true")), eq_ast(bv64_ty(), post_f("rax", 0), app(c("Prod.fst"), vec![bv64_ty(), c("NobleMemSem.Mem"), bv(3u64.saturating_add(d))])),
        forall_e(bv64_ty(), eq_ast(c("UInt8"), app(post_f("mem", 1), vec![bv(0)]), app(app(c("Prod.snd"), vec![bv64_ty(), c("NobleMemSem.Mem"), bv(4u64.saturating_add(d))]), vec![bv(0)]))),
        app(c("NobleMemSem.memFramePreserved"), vec![init_f("mem0", init_d), post_f("mem", 0), bv(10u64.saturating_add(d))]),
    ]);
    for (pr, ir) in [("rbx", "rbx0"), ("rbp", "rbp0"), ("r12", "r12_0"), ("r13", "r13_0"), ("r14", "r14_0"), ("r15", "r15_0")] { body.push(eq_ast(bv64_ty(), post_f(pr, 0), init_f(ir, init_d))); }
    body.extend([
        eq_ast(bv64_ty(), post_f("rsp", 0), app(c("HAdd.hAdd"), vec![bv64_ty(), bv64_ty(), bv64_ty(), app(c("instHAdd"), vec![bv64_ty(), app(c("BitVec.instAdd"), vec![nat_lit("64")])]), init_f("rsp0", init_d), app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_lit("8")])])),
        eq_ast(bv64_ty(), post_f("retPc", 0), init_f("retAddr", init_d)), le_nat(post_f("maxStackUsed", 0), nat_u64(max_stack_bytes)),
    ]);
    let exists_post = exists_e(c("X86_64CallLinkSem.CallLinkState"), and_chain(body));
    let forall_havoc = forall_e(forall_e(c("Nat"), c("X86_64CallLinkSem.CallerSavedHavoc")), exists_e(c("Nat"), if is_linked { exists_e(c("Nat"), exists_post) } else { exists_post }));
    let eval_spec = app(c("X86_64StoreWorldSem.evalStoreWorldProg"), vec![c(prog_def), links, init_f("rdi", 7), init_f("rsi", 7), init_f("rdx", 7), init_f("rcx", 7), init_f("mem0", 7)]);
    let let_spec = OptionBExprAst::LetE { ty: Box::new(app(c("Prod"), vec![bv64_ty(), c("NobleMemSem.Mem")])), val: Box::new(eval_spec), body: Box::new(forall_havoc) };
    app(c("And"), vec![validator_conj, forall_e(c("X86_64MemSem.MemAbiInitState"), forall_e(app(c("List"), vec![c("NobleMemSem.MemRange")]),
        forall_e(c("Nat"), forall_e(c("NobleMemSem.Mem"), forall_e(rsp_mod16_eq_8(init_f("rsp0", 3)),
            forall_e(le_nat(nat_u64(max_stack_bytes), bv(2)), forall_e(app(c("X86_64CallLinkSem.StackMemDisjoint"), vec![init_f("rsp0", 5), bv(3), init_f("readable", 5), bv(4)]),
                forall_e(app(c("X86_64StoreWorldSem.SWEntryPreSat"), vec![c(entry_pre_def), bv(6), bv(5)]), let_spec))))))))])
}

pub fn build_regalloc_linked_stmt_ast(_p: &str, _pl: &str, _a: &str, _l: ArtifactByteListLayout) -> Result<OptionBExprAst, ReleaseDenial> {
    Err(map_stmt_core_err(validate_option_b_theorem_shape(CoreOptionBTheoremShape::RegAllocLinked).unwrap_err()))
}
fn map_stmt_core_err(err: OptBStmtCoreError) -> ReleaseDenial {
    let (code, msg) = match err {
        OptBStmtCoreError::InvalidIdentifier => ("E_OPTB_INVALID_IDENTIFIER", "consumer Option B builder requires valid non-empty identifiers"),
        OptBStmtCoreError::LinkedCompanionForbidden => ("E_OPTB_LINKED_COMPANION_FORBIDDEN", "linked obligations forbid CompanionProgEq"),
        OptBStmtCoreError::LinkedContractMismatch => ("E_LINKED_CONTRACT_MISMATCH", "ValidatedLinkedGraph caller_ssa_blake3 disagrees with .nssa"),
        OptBStmtCoreError::LinkedCalleeSubstitution => ("E_LINKED_CALLEE_SUBSTITUTION", "ValidatedLinkedGraph linked image disagrees with artifact"),
        OptBStmtCoreError::LinkedStackBudgetExceeded => ("E_LINKED_STACK_BUDGET_EXCEEDED", "ValidatedLinkedGraph composed stack exceeds max_stack_bytes"),
        OptBStmtCoreError::RegAllocLinkedQuarantined => (E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED, "Option B RegAllocLinked builder is quarantined"),
        OptBStmtCoreError::MissingArtifactByteDef | OptBStmtCoreError::ForbiddenAxiom | OptBStmtCoreError::MissingAxiomPin | OptBStmtCoreError::MissingRequiredBaseDecl | OptBStmtCoreError::PinnedDigestMismatch | OptBStmtCoreError::UnpinnedProtectedNamespaceDecl | OptBStmtCoreError::DagEdgeSliceMismatch | OptBStmtCoreError::DagRankBufTooShort | OptBStmtCoreError::DagNodeOutOfBounds | OptBStmtCoreError::DagCycleDetected | OptBStmtCoreError::DagDepthExceeded | OptBStmtCoreError::AxiomSliceMismatch | OptBStmtCoreError::ResidualAssumptionsEmpty | OptBStmtCoreError::ResidualAssumptionUnknown => return ReleaseDenial::new("E_OPTB_INVALID_IDENTIFIER", format!("unexpected optb_stmt_core error: {err:?}")),
    };
    ReleaseDenial::new(code, msg)
}

fn evaluator(prog: OptionBExprAst, links: OptionBExprAst) -> OptionBExprAst { app(c("X86_64StoreWorldSem.evalStoreWorldProg"), vec![prog, links]) }
fn universal_result_eq(prog: &str, rhs: OptionBExprAst, links: OptionBExprAst) -> OptionBExprAst {
    let apply = |f| app(f, (0..5).rev().map(bv).collect());
    (0..4).fold(forall_e(c("NobleMemSem.Mem"), eq_ast(app(c("Prod"), vec![bv64_ty(), c("NobleMemSem.Mem")]), apply(evaluator(c(prog), links)), apply(rhs))), |b, _| forall_e(bv64_ty(), b))
}
pub fn build_store_world_prog_eq_companion_ast(prog_def: &str, parsed: &StoreWorldSsaProgram) -> Result<OptionBExprAst, ReleaseDenial> {
    let (parsed_ast, nil) = (store_world_prog_to_optb_ast(parsed)?, app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]));
    Ok(app(c("And"), vec![universal_result_eq(prog_def, evaluator(parsed_ast.clone(), nil.clone()), nil.clone()), forall_e(c("X86_64MemSem.MemAbiInitState"), eq_ast(c("Nat"), app(c("X86_64StoreWorldSem.swStepBound"), vec![c(prog_def), nil.clone(), bv(0)]), app(c("X86_64StoreWorldSem.swStepBound"), vec![parsed_ast, nil, bv(0)])))]))
}
pub fn build_store_world_nonvacuous_companion_ast(entry_pre_def: &str, max_stack_bytes: u64) -> OptionBExprAst {
    let init_f = |f, k| proj_field("X86_64MemSem.MemAbiInitState", f, k);
    exists_e(c("X86_64MemSem.MemAbiInitState"), exists_e(app(c("List"), vec![c("NobleMemSem.MemRange")]), and_chain(vec![
        rsp_mod16_eq_8(init_f("rsp0", 1)), app(c("X86_64CallLinkSem.StackMemDisjoint"), vec![init_f("rsp0", 1), nat_u64(max_stack_bytes), init_f("readable", 1), bv(0)]), app(c("X86_64StoreWorldSem.SWEntryPreSat"), vec![c(entry_pre_def), bv(1), bv(0)]),
    ])))
}
pub fn build_consumer_store_world_obligation(spec: &ConsumerStoreWorldSpec<'_>) -> Result<ConsumerBuiltObligation, ReleaseDenial> { build_consumer_obligation_inner(spec, None) }
pub fn build_consumer_linked_store_world_obligation(spec: &ConsumerStoreWorldSpec<'_>, caller_def: &str, linked_graph: &ValidatedLinkedGraph) -> Result<ConsumerBuiltObligation, ReleaseDenial> { build_consumer_obligation_inner(spec, Some((caller_def, linked_graph))) }

fn builtin_linked_callee_ast(lc: &ResolvedLinkedCallee, bytes_def: &str) -> Result<(OptionBExprAst, Option<(String, OptionBExprAst)>), ReleaseDenial> {
    let h = OptionBExprAst::StrVal(encode_hex32(&lc.placed_bytes_blake3()));
    let (contract, exec, peak, sound, companion) = match lc.kind() {
        BuiltinCalleeKind::Fnv1aHashU8 => ("X86_64CallLinkSem.fnv1aHashU8Contract", "X86_64CallLinkSem.execFnv1aCallee", "X86_64CallLinkSem.execFnv1aPeakStack", app(c("X86_64CallLinkSem.fnv1a_hash_u8_callee_sound"), vec![h.clone()]), None),
        BuiltinCalleeKind::Rfc1071CksumU8 => ("X86_64CallLinkSem.rfc1071CksumU8Contract", "X86_64CallLinkSem.execCksumCallee", "X86_64CallLinkSem.execCksumPeakStack", app(c("X86_64CallLinkSem.rfc1071_cksum_u8_callee_sound"), vec![h.clone()]), None),
        BuiltinCalleeKind::BytesEqAvx512 => ("X86_64CallLinkSem.bytesEqAvx512Contract", "X86_64CallLinkSem.execBytesEqCallee", "X86_64CallLinkSem.execBytesEqPeakStack", app(c("X86_64CallLinkSem.bytes_eq_avx512_callee_sound"), vec![h.clone()]), None),
        BuiltinCalleeKind::RespIndexLfAvx512 => ("X86_64CallLinkSem.respIndexLfAvx512Contract", "X86_64CallLinkSem.execRespIndexCallee", "X86_64CallLinkSem.execRespIndexPeakStack", app(c("X86_64CallLinkSem.resp_index_lf_avx512_callee_sound"), vec![h.clone()]), None),
        BuiltinCalleeKind::RespCtrlScanAvx2 => {
            let sd = format!("{}.sound", lc.lean_linked_callee_ident());
            let sty = app(c("X86_64CallLinkSem.CalleeSound"), vec![c("X86_64ContractSwapSem.execK1Avx2Callee"), c(bytes_def), app(c("X86_64ContractSwapSem.byteClassScannerContract"), vec![h.clone()])]);
            ("X86_64ContractSwapSem.byteClassScannerContract", "X86_64ContractSwapSem.execK1Avx2Callee", "X86_64ContractSwapSem.execK1Avx2PeakStack", c(&sd), Some((sd, sty)))
        }
        BuiltinCalleeKind::MemEqU8 => return Err(ReleaseDenial::new(E_OPTB_UNSUPPORTED_CALLEE_KIND, "MemEqU8 unsupported in Option B")),
        BuiltinCalleeKind::StoreWorldCallee => return Err(ReleaseDenial::new(E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED, format!("StoreWorldCallee `{}` requires child AST", lc.lean_linked_callee_ident()))),
    };
    Ok((app(c("X86_64CallLinkSem.LinkedCallee.mk"), vec![nat_u64(lc.target_offset()), app(c(contract), vec![h]), c(bytes_def), c(exec), c(peak), sound]), companion))
}

fn build_consumer_obligation_inner(spec: &ConsumerStoreWorldSpec<'_>, linked: Option<(&str, &ValidatedLinkedGraph)>) -> Result<ConsumerBuiltObligation, ReleaseDenial> {
    let ConsumerStoreWorldSpec { parsed_ssa, spec_id, contract_id, abi_id, artifact_blake3, artifact_len, artifact_layout, theorem_name, artifact_def_name, prog_def_name, entry_pre_def_name, max_stack_bytes, ref prog_binding_mode, nonvacuous_theorem_name, behavioral_spec } = *spec;
    let candidate_ssa_blake3 = decode_hex_32(parsed_ssa.ssa_blake3(), "candidate_ssa_blake3")?;
    let (core_mode, comp_ne) = match prog_binding_mode { OptionBProgBindingMode::DirectExactDef => (CoreProgBindingMode::DirectExactDef, false), OptionBProgBindingMode::CompanionProgEq { theorem_name: t } => (CoreProgBindingMode::CompanionProgEq, !t.trim().is_empty()) };
    let verdict = validate_consumer_statement_binding(&CoreStatementBindingInput {
        theorem_name_nonempty: !theorem_name.trim().is_empty(), artifact_def_name_nonempty: !artifact_def_name.trim().is_empty(), prog_def_name_nonempty: !prog_def_name.trim().is_empty(), entry_pre_def_name_nonempty: !entry_pre_def_name.trim().is_empty(),
        nonvacuous_theorem_name_nonempty: !nonvacuous_theorem_name.trim().is_empty(), prog_binding_mode: core_mode, companion_theorem_name_nonempty: comp_ne, is_linked: linked.is_some(),
        caller_def_name_nonempty: linked.is_some_and(|(cd, _)| !cd.trim().is_empty()), caller_equals_artifact_def: linked.is_some_and(|(cd, _)| cd == artifact_def_name), direct_callees_empty: linked.is_none_or(|(_, g)| g.direct_callees().is_empty()),
        caller_ssa_matches: linked.is_none_or(|(_, g)| g.caller_ssa_blake3() == candidate_ssa_blake3), linked_image_matches: linked.is_none_or(|(_, g)| g.linked_image_blake3() == artifact_blake3 && g.linked_image_len() == artifact_len),
        caller_code_matches_artifact: linked.is_none_or(|(_, g)| g.caller_code_blake3() == artifact_blake3 && g.caller_code_len() == artifact_len), composed_stack_bytes: linked.map_or(0, |(_, g)| g.composed_stack_bytes()), max_stack_bytes, has_behavioral_spec: behavioral_spec.is_some(),
    }).map_err(map_stmt_core_err)?;
    let mut defs = vec![
        OptionBExpectedDef { name: artifact_def_name.into(), expected: OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list: artifact_layout.is_chunked(), expected_blake3: artifact_blake3, expected_len: artifact_len } },
        OptionBExpectedDef { name: entry_pre_def_name.into(), expected: OptionBExpectedDefValue::ExactDefValueAst(store_world_entry_pre_to_optb_ast(parsed_ssa.entry_pre())?) },
    ];
    match prog_binding_mode {
        OptionBProgBindingMode::DirectExactDef => defs.push(OptionBExpectedDef { name: prog_def_name.into(), expected: OptionBExpectedDefValue::ExactDefValueAst(store_world_prog_to_optb_ast(parsed_ssa)?) }),
        OptionBProgBindingMode::CompanionProgEq { theorem_name: eq_thm } => defs.push(OptionBExpectedDef { name: eq_thm.clone(), expected: OptionBExpectedDefValue::CompanionTheoremAst(build_store_world_prog_eq_companion_ast(prog_def_name, parsed_ssa)?) }),
    }
    defs.push(OptionBExpectedDef { name: nonvacuous_theorem_name.into(), expected: OptionBExpectedDefValue::CompanionTheoremAst(build_store_world_nonvacuous_companion_ast(entry_pre_def_name, max_stack_bytes)) });
    let translation = if let Some((caller_def, graph)) = linked {
        if verdict.requires_caller_def { defs.push(OptionBExpectedDef { name: caller_def.into(), expected: OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list: artifact_layout.is_chunked(), expected_blake3: graph.caller_code_blake3(), expected_len: graph.caller_code_len() } }); }
        for lc in graph.direct_callees() {
            let bdef = format!("{}.bytes", lc.lean_linked_callee_ident());
            defs.push(OptionBExpectedDef { name: bdef.clone(), expected: OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list: false, expected_blake3: lc.placed_bytes_blake3(), expected_len: lc.placed_bytes().len() } });
            let (callee_ast, companion) = builtin_linked_callee_ast(lc, &bdef)?;
            if let Some((sn, sty)) = companion { defs.push(OptionBExpectedDef { name: sn, expected: OptionBExpectedDefValue::CompanionTheoremAst(sty) }); }
            defs.push(OptionBExpectedDef { name: lc.lean_linked_callee_ident().into(), expected: OptionBExpectedDefValue::ExactDefValueAst(callee_ast) });
        }
        build_store_world_linked_pcc_sound_stmt_ast(prog_def_name, entry_pre_def_name, caller_def, artifact_def_name, artifact_layout, max_stack_bytes, graph)
    } else { build_store_world_pcc_sound_stmt_ast(prog_def_name, entry_pre_def_name, artifact_def_name, artifact_layout, max_stack_bytes) };
    let (expected_theorem_ast, depth) = match behavioral_spec {
        None => (translation, VerificationDepth::CompilationVerified),
        Some(pin) => {
            let name = pin.definition_name(); let (_, links, _) = linked_table_asts(linked.map(|(_, g)| g));
            let bridge = universal_result_eq(prog_def_name, c(&name), links);
            defs.push(OptionBExpectedDef { name, expected: OptionBExpectedDefValue::BehavioralSpecAstDigest { expected_ast_blake3: pin.expected_ast_blake3 } });
            (app(c("And"), vec![translation, bridge]), VerificationDepth::SpecVerified)
        }
    };
    Ok(ConsumerBuiltObligation { binding: OptionBTargetBinding { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, theorem_name: theorem_name.into(), expected_defs: defs }, expected_theorem_ast, depth, max_stack_bytes })
}
