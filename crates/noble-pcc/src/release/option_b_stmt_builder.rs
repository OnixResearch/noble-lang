#![forbid(unsafe_code)]
//! Consumer-Owned Option B Statement AST & Value-Binding Builder (closes Soundness Audit C2).
//!
//! Derives exact Lean 4.35 `OptionBExprAst` theorem statements and consumer-owned `expected_defs`
//! directly from parsed `StoreWorldSsaProgram` + `StoreWorldEntryPre` + artifact metadata strictly
//! INSIDE `noble-pcc` — ZERO caller-authored statement ASTs.

use noble_pcc_elf_core::optb_stmt_core::{
    validate_consumer_statement_binding, validate_option_b_theorem_shape, CoreOptionBTheoremShape,
    CoreProgBindingMode, CoreStatementBindingInput, OptBStmtCoreError,
};
use noble_ssa_ast::{
    LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, WritableTableExtent,
};
use noble_verify_core::linked_admission::{BuiltinCalleeKind, ResolvedLinkedCallee, ValidatedLinkedGraph};

use super::check::decode_hex_32;
use super::custody::ReleaseDenial;
use super::option_b_sandbox::{
    OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBStatementAuthority,
    OptionBTargetBinding, encode_hex32,
};
use super::receipt::VerificationDepth;

/// Closed enum specifying whether the exported artifact byte list is a flat `List UInt8` or
/// chunked `List (List UInt8)` flattened via `List.flatten UInt8`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArtifactByteListLayout {
    FlatListUInt8,
    ChunkedListOfLists,
}

impl ArtifactByteListLayout {
    pub const fn is_chunked(self) -> bool {
        match self {
            Self::FlatListUInt8 => false,
            Self::ChunkedListOfLists => true,
        }
    }
}

/// Closed enum specifying how the target theorem's `StoreWorldProg` constant is value-bound
/// against the consumer-parsed `.nssa` program (Soundness Audit C1 + C2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBProgBindingMode {
    /// Pin the `StoreWorldProg` `def` directly via `ExactDefValueAst`.
    DirectExactDef,
    /// Pin the `StoreWorldProg` via a companion `evalStoreWorldProg ∧ swStepBound` equivalence
    /// theorem against the consumer-derived `StoreWorldProg` AST.
    CompanionProgEq { theorem_name: String },
}

/// Frozen pure definition over four registers and memory. The signed target refers to
/// its content-addressed name, so substituting a different value requires a new signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehavioralSpecPin {
    pub expected_ast_blake3: [u8; 32],
}

impl BehavioralSpecPin {
    pub fn definition_name(&self) -> String {
        format!("NobleSpec.h{}", encode_hex32(&self.expected_ast_blake3))
    }
}

/// Denial code when `RegAllocLinked` Option B statement building is attempted while
/// `X86_64RegAllocLinkedSem` awaits Step 4/5 strict flag-clearing semantics & pinned base closure.
pub const E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED: &str =
    "E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED";
pub const E_OPTB_UNSUPPORTED_CALLEE_KIND: &str = "E_OPTB_UNSUPPORTED_CALLEE_KIND";
pub const E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED: &str =
    "E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED";

/// Closed enum of supported consumer-owned Option B theorem shapes (`X86_64StoreWorldSem` and
/// quarantined `X86_64RegAllocLinkedSem`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionBTheoremShape {
    /// `validateStoreWorldLinked = true` + 15-conjunct `ExecStoreWorldLinked` theorem (`max_stack_bytes` bound).
    StoreWorldLinked { max_stack_bytes: u64 },
    /// Quarantined (`E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED`) until Step 4/5 strict-flag bridge.
    RegAllocLinked,
}

/// Consumer-supplied inputs for deriving BOTH `OptionBTargetBinding` and `expected_theorem_ast`
/// strictly inside `noble-pcc` (zero caller-authored ASTs!).
#[derive(Clone, Debug)]
pub struct ConsumerStoreWorldSpec<'a> {
    pub parsed_ssa: &'a StoreWorldSsaProgram,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub artifact_len: usize,
    pub artifact_layout: ArtifactByteListLayout,
    pub theorem_name: &'a str,
    pub artifact_def_name: &'a str,
    pub prog_def_name: &'a str,
    pub entry_pre_def_name: &'a str,
    pub max_stack_bytes: u64,
    pub prog_binding_mode: OptionBProgBindingMode,
    pub nonvacuous_theorem_name: &'a str,
    pub behavioral_spec: Option<&'a BehavioralSpecPin>,
}

/// Sealed consumer-generated Option B obligation (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerBuiltObligation {
    binding: OptionBTargetBinding,
    expected_theorem_ast: OptionBExprAst,
    depth: VerificationDepth,
    pub(super) max_stack_bytes: u64,
}

impl ConsumerBuiltObligation {
    pub fn binding(&self) -> &OptionBTargetBinding {
        &self.binding
    }

    pub fn expected_theorem_ast(&self) -> &OptionBExprAst {
        &self.expected_theorem_ast
    }

    pub const fn authority(&self) -> OptionBStatementAuthority {
        OptionBStatementAuthority::ConsumerGenerated
    }
    pub(super) const fn depth(&self) -> VerificationDepth { self.depth }
}

fn c(name: &str) -> OptionBExprAst { OptionBExprAst::Const(name.to_string()) }
fn app(head: OptionBExprAst, args: Vec<OptionBExprAst>) -> OptionBExprAst { OptionBExprAst::app_chain(head, args) }
fn nat_lit(digits: &str) -> OptionBExprAst {
    app(c("OfNat.ofNat"), vec![c("Nat"), OptionBExprAst::NatVal(digits.to_string()), app(c("instOfNatNat"), vec![OptionBExprAst::NatVal(digits.to_string())])])
}
fn nat_usize(v: usize) -> OptionBExprAst { nat_lit(&v.to_string()) }
fn nat_u64(v: u64) -> OptionBExprAst { nat_lit(&v.to_string()) }
fn bool_ast(b: bool) -> OptionBExprAst { c(if b { "Bool.true" } else { "Bool.false" }) }
fn list_ast(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    elems.into_iter().rev().fold(app(c("List.nil"), vec![elem_ty.clone()]), |acc, elem| app(c("List.cons"), vec![elem_ty.clone(), elem, acc]))
}
fn prod_ty(a: OptionBExprAst, b: OptionBExprAst) -> OptionBExprAst { app(c("Prod"), vec![a, b]) }
fn prod_mk(ta: OptionBExprAst, tb: OptionBExprAst, a: OptionBExprAst, b: OptionBExprAst) -> OptionBExprAst { app(c("Prod.mk"), vec![ta, tb, a, b]) }
fn forall_e(ty: OptionBExprAst, body: OptionBExprAst) -> OptionBExprAst { OptionBExprAst::ForallE { ty: Box::new(ty), body: Box::new(body) } }
fn lam(ty: OptionBExprAst, body: OptionBExprAst) -> OptionBExprAst { OptionBExprAst::Lam { ty: Box::new(ty), body: Box::new(body) } }
fn eq_ast(ty: OptionBExprAst, lhs: OptionBExprAst, rhs: OptionBExprAst) -> OptionBExprAst { app(c("Eq"), vec![ty, lhs, rhs]) }
fn le_nat(lhs: OptionBExprAst, rhs: OptionBExprAst) -> OptionBExprAst { app(c("LE.le"), vec![c("Nat"), c("instLENat"), lhs, rhs]) }
fn and_chain(items: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut it = items.into_iter().rev();
    let Some(first) = it.next() else { return c("True"); };
    it.fold(first, |acc, item| app(c("And"), vec![item, acc]))
}
fn bv64_ty() -> OptionBExprAst { app(c("BitVec"), vec![nat_lit("64")]) }
fn artifact_bytes_expr(artifact_def_name: &str, layout: ArtifactByteListLayout) -> OptionBExprAst {
    match layout {
        ArtifactByteListLayout::FlatListUInt8 => c(artifact_def_name),
        ArtifactByteListLayout::ChunkedListOfLists => app(c("List.flatten"), vec![c("UInt8"), c(artifact_def_name)]),
    }
}
fn mem_region_class_ast(rc: MemRegionClass) -> OptionBExprAst {
    c(match rc { MemRegionClass::Ram => "X86_64StoreWorldSem.MemRegionClass.ram", MemRegionClass::MmioVolatile => "X86_64StoreWorldSem.MemRegionClass.mmioVolatile" })
}
fn load_width_ast(w: LoadWidth) -> OptionBExprAst {
    c(match w { LoadWidth::U8 => "X86_64CallLinkSem.LoadWidth.u8", LoadWidth::U16 => "X86_64CallLinkSem.LoadWidth.u16", LoadWidth::U32 => "X86_64CallLinkSem.LoadWidth.u32", LoadWidth::U64 => "X86_64CallLinkSem.LoadWidth.u64" })
}
fn store_width_ast(w: StoreWidth) -> OptionBExprAst {
    c(match w { StoreWidth::U8 => "X86_64StoreWorldSem.StoreWidth.u8", StoreWidth::U16 => "X86_64StoreWorldSem.StoreWidth.u16", StoreWidth::U32 => "X86_64StoreWorldSem.StoreWidth.u32", StoreWidth::U64 => "X86_64StoreWorldSem.StoreWidth.u64" })
}
fn scalar_binop_ast(op: ScalarBinOp) -> OptionBExprAst {
    c(match op {
        ScalarBinOp::Add => "X86_64CallLinkSem.ScalarBinOp.add", ScalarBinOp::Sub => "X86_64CallLinkSem.ScalarBinOp.sub",
        ScalarBinOp::Mul => "X86_64CallLinkSem.ScalarBinOp.mul", ScalarBinOp::Band => "X86_64CallLinkSem.ScalarBinOp.band",
        ScalarBinOp::Bor => "X86_64CallLinkSem.ScalarBinOp.bor", ScalarBinOp::Bxor => "X86_64CallLinkSem.ScalarBinOp.bxor",
        ScalarBinOp::Shl => "X86_64CallLinkSem.ScalarBinOp.shl", ScalarBinOp::Shr => "X86_64CallLinkSem.ScalarBinOp.shr",
        ScalarBinOp::Eq => "X86_64CallLinkSem.ScalarBinOp.eq", ScalarBinOp::Ne => "X86_64CallLinkSem.ScalarBinOp.ne",
        ScalarBinOp::Ult => "X86_64CallLinkSem.ScalarBinOp.ult", ScalarBinOp::Ule => "X86_64CallLinkSem.ScalarBinOp.ule",
        ScalarBinOp::Slt => "X86_64CallLinkSem.ScalarBinOp.slt", ScalarBinOp::Sle => "X86_64CallLinkSem.ScalarBinOp.sle",
    })
}

/// Convert a parsed [`StoreWorldStmt`] into its exact Lean 4.35 kernel [`OptionBExprAst`]
/// for the base `X86_64StoreWorldSem` semantics (fails closed on `BreakIf`, which belongs to
/// `NobleBoundedBreakSem.SWBreakStmt`).
pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> Result<OptionBExprAst, ReleaseDenial> {
    let ast = match stmt {
        StoreWorldStmt::Nop => c("X86_64StoreWorldSem.StoreWorldStmt.nop"),
        StoreWorldStmt::SetConst { dst, imm } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.setConst"),
            vec![nat_usize(*dst), app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_u64(*imm)])],
        ),
        StoreWorldStmt::Copy { dst, src } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.copy"),
            vec![nat_usize(*dst), nat_usize(*src)],
        ),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.binOp"),
            vec![scalar_binop_ast(*op), nat_usize(*dst), nat_usize(*lhs), nat_usize(*rhs)],
        ),
        StoreWorldStmt::Load { rc, width, dst, base, idx } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.load"),
            vec![mem_region_class_ast(*rc), load_width_ast(*width), nat_usize(*dst), nat_usize(*base), nat_usize(*idx)],
        ),
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.loadBE"),
            vec![mem_region_class_ast(*rc), load_width_ast(*width), nat_usize(*dst), nat_usize(*base), nat_usize(*idx)],
        ),
        StoreWorldStmt::Store { rc, width, base, idx, val } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.store"),
            vec![mem_region_class_ast(*rc), store_width_ast(*width), nat_usize(*base), nat_usize(*idx), nat_usize(*val)],
        ),
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.storeBE"),
            vec![mem_region_class_ast(*rc), store_width_ast(*width), nat_usize(*base), nat_usize(*idx), nat_usize(*val)],
        ),
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.call"),
            vec![
                nat_usize(*dst),
                nat_usize(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                list_ast(&c("Nat"), args.iter().copied().map(nat_usize).collect()),
            ],
        ),
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.callSW"),
            vec![
                nat_usize(*dst),
                nat_usize(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                list_ast(&c("Nat"), args.iter().copied().map(nat_usize).collect()),
            ],
        ),
        StoreWorldStmt::IfNz { cond, then_body, else_body } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.ifNz"),
            vec![
                nat_usize(*cond),
                store_world_stmt_to_optb_ast(then_body)?,
                store_world_stmt_to_optb_ast(else_body)?,
            ],
        ),
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.forLoop"),
            vec![
                nat_usize(*count_slot),
                nat_usize(*iter_slot),
                store_world_stmt_to_optb_ast(body)?,
            ],
        ),
        StoreWorldStmt::Pair(s1, s2) => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.pair"),
            vec![store_world_stmt_to_optb_ast(s1)?, store_world_stmt_to_optb_ast(s2)?],
        ),
        StoreWorldStmt::BreakIf { cond_slot } => {
            return Err(ReleaseDenial::new(
                "E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW",
                format!(
                    "StoreWorldStmt::BreakIf (cond_slot={cond_slot}) is not part of base X86_64StoreWorldSem.StoreWorldStmt; use NobleBoundedBreakSem.SWBreakStmt"
                ),
            ));
        }
    };
    Ok(ast)
}

/// Convert a consumer-parsed [`StoreWorldSsaProgram`] into its exact Lean 4.35
/// `X86_64StoreWorldSem.StoreWorldProg.mk` [`OptionBExprAst`].
pub fn store_world_prog_to_optb_ast(
    prog: &StoreWorldSsaProgram,
) -> Result<OptionBExprAst, ReleaseDenial> {
    Ok(app(
        c("X86_64StoreWorldSem.StoreWorldProg.mk"),
        vec![
            nat_usize(prog.num_slots()),
            nat_usize(prog.frame_bytes()),
            store_world_stmt_to_optb_ast(prog.body())?,
            nat_usize(prog.ret_slot()),
            bool_ast(prog.entry_pre().has_world_token),
        ],
    ))
}

/// Convert a consumer-parsed [`StoreWorldEntryPre`] into its exact Lean 4.35
/// `X86_64StoreWorldSem.StoreWorldEntryPre.mk` [`OptionBExprAst`].
pub fn store_world_entry_pre_to_optb_ast(
    pre: &StoreWorldEntryPre,
) -> Result<OptionBExprAst, ReleaseDenial> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    let pair_nat_ty = prod_ty(c("Nat"), c("Nat"));
    let triple_nat_ty = prod_ty(c("Nat"), pair_nat_ty.clone());

    let rc_elems = readable_const
        .iter()
        .map(|&(a, b)| prod_mk(c("Nat"), c("Nat"), nat_usize(a), nat_u64(b)))
        .collect();
    let wc_elems = writable_const
        .iter()
        .map(|&(a, b)| prod_mk(c("Nat"), c("Nat"), nat_usize(a), nat_u64(b)))
        .collect();
    let rs_elems = readable_slices
        .iter()
        .map(|&(a, b, d)| {
            prod_mk(c("Nat"), pair_nat_ty.clone(), nat_usize(a), prod_mk(c("Nat"), c("Nat"), nat_usize(b), nat_u64(d)))
        })
        .collect();
    let mut wt_elems = Vec::with_capacity(writable_tables.len());
    for t in writable_tables {
        let WritableTableExtent { ptr_arg, cap_arg, elem_stride: _, max_cap } = *t;
        let stride_shift = t.stride_shift().map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_INVALID_ENTRY_PRE",
                format!("writable table elem_stride is not a valid power-of-two shift: {e}"),
            )
        })?;
        let opt_none_nat = app(c("Option.none"), vec![c("Nat")]);
        wt_elems.push(app(
            c("X86_64CallLinkSem.TableExtentSpec.mk"),
            vec![
                nat_usize(ptr_arg),
                nat_usize(cap_arg),
                nat_usize(stride_shift),
                nat_u64(max_cap),
                opt_none_nat.clone(),
                opt_none_nat,
            ],
        ));
    }
    let ab_elems = arg_bounds
        .iter()
        .map(|&(a, lo, hi)| {
            prod_mk(c("Nat"), pair_nat_ty.clone(), nat_usize(a), prod_mk(c("Nat"), c("Nat"), nat_u64(lo), nat_u64(hi)))
        })
        .collect();

    Ok(app(
        c("X86_64StoreWorldSem.StoreWorldEntryPre.mk"),
        vec![
            list_ast(&pair_nat_ty, rc_elems),
            list_ast(&pair_nat_ty, wc_elems),
            list_ast(&triple_nat_ty, rs_elems),
            list_ast(&c("X86_64CallLinkSem.TableExtentSpec"), wt_elems),
            list_ast(&triple_nat_ty, ab_elems),
            bool_ast(*has_world_token),
        ],
    ))
}

/// Consumer-owned builder for the hardened `validateStoreWorldLinked = true ∧ ExecStoreWorldLinked`
/// Option B target theorem AST (0-callee StoreWorld leaf kernel shape).
pub fn build_store_world_pcc_sound_stmt_ast(
    prog_def_name: &str,
    entry_pre_def_name: &str,
    artifact_def_name: &str,
    artifact_layout: ArtifactByteListLayout,
    max_stack_bytes: u64,
) -> OptionBExprAst {
    build_sw_stmt_ast_inner(
        prog_def_name, entry_pre_def_name, artifact_def_name, artifact_def_name, artifact_layout, max_stack_bytes, None,
    )
}

/// Consumer-owned linked Option B theorem AST builder deriving non-empty `callees`, `linkTable`,
/// `validateStoreWorldLinked ... = Bool.true`, `ExecStoreWorldLinkedWithRes`, and inclusive bound
/// `totalSteps ≤ swInclusiveStepBound` directly from `&ValidatedLinkedGraph`.
pub fn build_store_world_linked_pcc_sound_stmt_ast(
    prog_def_name: &str,
    entry_pre_def_name: &str,
    caller_def_name: &str,
    artifact_def_name: &str,
    artifact_layout: ArtifactByteListLayout,
    max_stack_bytes: u64,
    linked_graph: &ValidatedLinkedGraph,
) -> OptionBExprAst {
    build_sw_stmt_ast_inner(
        prog_def_name, entry_pre_def_name, caller_def_name, artifact_def_name, artifact_layout, max_stack_bytes, Some(linked_graph),
    )
}

fn linked_table_asts(linked_graph: Option<&ValidatedLinkedGraph>) -> (OptionBExprAst, OptionBExprAst, bool) {
    let direct = linked_graph.map_or(&[][..], ValidatedLinkedGraph::direct_callees);
    let callees = list_ast(
        &c("X86_64CallLinkSem.LinkedCallee"),
        direct.iter().map(|lc| c(lc.lean_linked_callee_ident())).collect(),
    );
    let links = list_ast(
        &c("X86_64CallLinkSem.LinkEntry"),
        direct
            .iter()
            .map(|lc| app(c("X86_64CallLinkSem.LinkedCallee.toLinkEntry"), vec![c(lc.lean_linked_callee_ident())]))
            .collect(),
    );
    (callees, links, !direct.is_empty())
}

fn build_sw_stmt_ast_inner(
    prog_def_name: &str,
    entry_pre_def_name: &str,
    caller_def_name: &str,
    artifact_def_name: &str,
    artifact_layout: ArtifactByteListLayout,
    max_stack_bytes: u64,
    linked_graph: Option<&ValidatedLinkedGraph>,
) -> OptionBExprAst {
    let init_field = |field: &str, depth: u64| {
        app(c(&format!("X86_64MemSem.MemAbiInitState.{field}")), vec![OptionBExprAst::BVar(depth)])
    };
    let post_field = |field: &str, depth: u64| {
        app(c(&format!("X86_64CallLinkSem.CallLinkState.{field}")), vec![OptionBExprAst::BVar(depth)])
    };
    let (callees, links, is_linked) = linked_table_asts(linked_graph);
    let d = u64::from(is_linked);
    let spec_ty = prod_ty(bv64_ty(), c("NobleMemSem.Mem"));
    let chunks_of = |def: &str| match artifact_layout {
        ArtifactByteListLayout::ChunkedListOfLists => c(def),
        ArtifactByteListLayout::FlatListUInt8 => list_ast(&app(c("List"), vec![c("UInt8")]), vec![c(def)]),
    };
    let validator_conj = eq_ast(
        c("Bool"),
        app(
            c("X86_64StoreWorldSem.validateStoreWorldLinked"),
            vec![c(prog_def_name), callees.clone(), chunks_of(caller_def_name), chunks_of(artifact_def_name)],
        ),
        c("Bool.true"),
    );
    let init_state = app(
        c("X86_64CallLinkSem.initCallLinkState"),
        vec![
            OptionBExprAst::BVar(11u64.saturating_add(d)),
            OptionBExprAst::BVar(10u64.saturating_add(d)),
            OptionBExprAst::BVar(9u64.saturating_add(d)),
            OptionBExprAst::BVar(8u64.saturating_add(d)),
        ],
    );
    let mut body_items = if is_linked {
        vec![
            app(
                c("X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes"),
                vec![
                    artifact_bytes_expr(artifact_def_name, artifact_layout),
                    callees,
                    OptionBExprAst::BVar(3),
                    OptionBExprAst::BVar(2),
                    OptionBExprAst::BVar(1),
                    init_state,
                    OptionBExprAst::BVar(0),
                ],
            ),
            le_nat(
                OptionBExprAst::BVar(2),
                app(c("X86_64StoreWorldSem.swStepBound"), vec![c(prog_def_name), links.clone(), OptionBExprAst::BVar(12)]),
            ),
            le_nat(
                OptionBExprAst::BVar(1),
                app(c("X86_64StoreWorldSem.swInclusiveStepBound"), vec![c(prog_def_name), links.clone(), OptionBExprAst::BVar(12)]),
            ),
        ]
    } else {
        vec![
            app(
                c("X86_64StoreWorldSem.ExecStoreWorldLinked"),
                vec![
                    artifact_bytes_expr(artifact_def_name, artifact_layout),
                    callees,
                    OptionBExprAst::BVar(2),
                    OptionBExprAst::BVar(1),
                    init_state,
                    OptionBExprAst::BVar(0),
                ],
            ),
            le_nat(
                OptionBExprAst::BVar(1),
                app(c("X86_64StoreWorldSem.swStepBound"), vec![c(prog_def_name), links.clone(), OptionBExprAst::BVar(11)]),
            ),
        ]
    };
    body_items.extend([
        eq_ast(c("Bool"), post_field("halted", 0), c("Bool.true")),
        eq_ast(bv64_ty(), post_field("rax", 0), app(c("Prod.fst"), vec![bv64_ty(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(3u64.saturating_add(d))])),
        forall_e(
            bv64_ty(),
            eq_ast(
                c("UInt8"),
                app(post_field("mem", 1), vec![OptionBExprAst::BVar(0)]),
                app(app(c("Prod.snd"), vec![bv64_ty(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(4u64.saturating_add(d))]), vec![OptionBExprAst::BVar(0)]),
            ),
        ),
        app(c("NobleMemSem.memFramePreserved"), vec![init_field("mem0", 11u64.saturating_add(d)), post_field("mem", 0), OptionBExprAst::BVar(10u64.saturating_add(d))]),
        eq_ast(bv64_ty(), post_field("rbx", 0), init_field("rbx0", 11u64.saturating_add(d))),
        eq_ast(bv64_ty(), post_field("rbp", 0), init_field("rbp0", 11u64.saturating_add(d))),
        eq_ast(bv64_ty(), post_field("r12", 0), init_field("r12_0", 11u64.saturating_add(d))),
        eq_ast(bv64_ty(), post_field("r13", 0), init_field("r13_0", 11u64.saturating_add(d))),
        eq_ast(bv64_ty(), post_field("r14", 0), init_field("r14_0", 11u64.saturating_add(d))),
        eq_ast(bv64_ty(), post_field("r15", 0), init_field("r15_0", 11u64.saturating_add(d))),
        eq_ast(
            bv64_ty(),
            post_field("rsp", 0),
            app(
                c("HAdd.hAdd"),
                vec![
                    bv64_ty(), bv64_ty(), bv64_ty(),
                    app(c("instHAdd"), vec![bv64_ty(), app(c("BitVec.instAdd"), vec![nat_lit("64")])]),
                    init_field("rsp0", 11u64.saturating_add(d)),
                    app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_lit("8")]),
                ],
            ),
        ),
        eq_ast(bv64_ty(), post_field("retPc", 0), init_field("retAddr", 11u64.saturating_add(d))),
        le_nat(post_field("maxStackUsed", 0), nat_u64(max_stack_bytes)),
    ]);
    let exists_post = app(c("Exists"), vec![c("X86_64CallLinkSem.CallLinkState"), lam(c("X86_64CallLinkSem.CallLinkState"), and_chain(body_items))]);
    let exists_inner = if is_linked { app(c("Exists"), vec![c("Nat"), lam(c("Nat"), exists_post)]) } else { exists_post };
    let exists_steps = app(c("Exists"), vec![c("Nat"), lam(c("Nat"), exists_inner)]);
    let forall_havoc = forall_e(forall_e(c("Nat"), c("X86_64CallLinkSem.CallerSavedHavoc")), exists_steps);
    let eval_spec_val = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![c(prog_def_name), links, init_field("rdi", 7), init_field("rsi", 7), init_field("rdx", 7), init_field("rcx", 7), init_field("mem0", 7)],
    );
    let let_spec = OptionBExprAst::LetE { ty: Box::new(spec_ty), val: Box::new(eval_spec_val), body: Box::new(forall_havoc) };
    let halign_ty = eq_ast(
        c("Nat"),
        app(c("HMod.hMod"), vec![c("Nat"), c("Nat"), c("Nat"), app(c("instHMod"), vec![c("Nat"), c("Nat.instMod")]), app(c("BitVec.toNat"), vec![nat_lit("64"), init_field("rsp0", 3)]), nat_lit("16")]),
        nat_lit("8"),
    );
    let hstack_ty = le_nat(nat_u64(max_stack_bytes), OptionBExprAst::BVar(2));
    let hdisj_ty = app(c("X86_64CallLinkSem.StackMemDisjoint"), vec![init_field("rsp0", 5), OptionBExprAst::BVar(3), init_field("readable", 5), OptionBExprAst::BVar(4)]);
    let hpre_ty = app(c("X86_64StoreWorldSem.SWEntryPreSat"), vec![c(entry_pre_def_name), OptionBExprAst::BVar(6), OptionBExprAst::BVar(5)]);
    let exec_forall = forall_e(
        c("X86_64MemSem.MemAbiInitState"),
        forall_e(
            app(c("List"), vec![c("NobleMemSem.MemRange")]),
            forall_e(c("Nat"), forall_e(c("NobleMemSem.Mem"), forall_e(halign_ty, forall_e(hstack_ty, forall_e(hdisj_ty, forall_e(hpre_ty, let_spec)))))),
        ),
    );
    app(c("And"), vec![validator_conj, exec_forall])
}

/// Quarantined Option B `RegAllocLinked` statement builder (fail-closed until Step 4/5 bridges
/// `X86_64RegAllocLinkedSem` to strict flag-clearing semantics and a compiled-in base closure).
pub fn build_regalloc_linked_stmt_ast(
    _prog_def_name: &str, _plan_def_name: &str, _artifact_def_name: &str, _artifact_layout: ArtifactByteListLayout,
) -> Result<OptionBExprAst, ReleaseDenial> {
    let err = validate_option_b_theorem_shape(CoreOptionBTheoremShape::RegAllocLinked).unwrap_err();
    Err(map_stmt_core_err(err))
}

fn map_stmt_core_err(err: OptBStmtCoreError) -> ReleaseDenial {
    match err {
        OptBStmtCoreError::InvalidIdentifier => ReleaseDenial::new("E_OPTB_INVALID_IDENTIFIER", "consumer Option B statement builder requires valid non-empty distinct identifiers"),
        OptBStmtCoreError::LinkedCompanionForbidden => ReleaseDenial::new("E_OPTB_LINKED_COMPANION_FORBIDDEN", "linked StoreWorld obligations require DirectExactDef (CompanionProgEq is forbidden for linked graphs)"),
        OptBStmtCoreError::LinkedContractMismatch => ReleaseDenial::new("E_LINKED_CONTRACT_MISMATCH", "ValidatedLinkedGraph caller_ssa_blake3 disagrees with parsed .nssa"),
        OptBStmtCoreError::LinkedCalleeSubstitution => ReleaseDenial::new("E_LINKED_CALLEE_SUBSTITUTION", "ValidatedLinkedGraph linked image disagrees with ConsumerStoreWorldSpec artifact"),
        OptBStmtCoreError::LinkedStackBudgetExceeded => ReleaseDenial::new("E_LINKED_STACK_BUDGET_EXCEEDED", "ValidatedLinkedGraph composed stack exceeds max_stack_bytes"),
        OptBStmtCoreError::RegAllocLinkedQuarantined => ReleaseDenial::new(E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED, "Option B RegAllocLinked statement builder is quarantined until Step 4/5 bridges X86_64RegAllocLinkedSem to strict flag-clearing semantics and a compiled-in pinned base closure"),
        OptBStmtCoreError::MissingArtifactByteDef | OptBStmtCoreError::ForbiddenAxiom
        | OptBStmtCoreError::MissingAxiomPin | OptBStmtCoreError::MissingRequiredBaseDecl
        | OptBStmtCoreError::PinnedDigestMismatch | OptBStmtCoreError::UnpinnedProtectedNamespaceDecl
        | OptBStmtCoreError::DagEdgeSliceMismatch | OptBStmtCoreError::DagRankBufTooShort
        | OptBStmtCoreError::DagNodeOutOfBounds | OptBStmtCoreError::DagCycleDetected
        | OptBStmtCoreError::DagDepthExceeded | OptBStmtCoreError::AxiomSliceMismatch
        | OptBStmtCoreError::ResidualAssumptionsEmpty | OptBStmtCoreError::ResidualAssumptionUnknown => {
            ReleaseDenial::new("E_OPTB_INVALID_IDENTIFIER", format!("unexpected optb_stmt_core error: {err:?}"))
        }
    }
}

/// Consumer-owned builder for the `evalStoreWorldProg ∧ swStepBound` companion equivalence theorem
/// AST tying `prog_def_name` to the parsed `.nssa` `StoreWorldProg`.
pub fn build_store_world_prog_eq_companion_ast(
    prog_def_name: &str,
    parsed: &StoreWorldSsaProgram,
) -> Result<OptionBExprAst, ReleaseDenial> {
    let parsed_prog_ast = store_world_prog_to_optb_ast(parsed)?;
    let nil_link = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]);
    let eval_eq = universal_result_eq(prog_def_name, evaluator(parsed_prog_ast.clone(), nil_link.clone()), nil_link.clone());
    let step_lhs = app(
        c("X86_64StoreWorldSem.swStepBound"),
        vec![c(prog_def_name), nil_link.clone(), OptionBExprAst::BVar(0)],
    );
    let step_rhs = app(
        c("X86_64StoreWorldSem.swStepBound"),
        vec![parsed_prog_ast, nil_link, OptionBExprAst::BVar(0)],
    );
    let step_eq = forall_e(c("X86_64MemSem.MemAbiInitState"), eq_ast(c("Nat"), step_lhs, step_rhs));
    Ok(app(c("And"), vec![eval_eq, step_eq]))
}

fn evaluator(prog: OptionBExprAst, links: OptionBExprAst) -> OptionBExprAst {
    app(c("X86_64StoreWorldSem.evalStoreWorldProg"), vec![prog, links])
}

/// Both functions receive exactly the same inputs; equality includes the final memory.
fn universal_result_eq(prog: &str, rhs: OptionBExprAst, links: OptionBExprAst) -> OptionBExprAst {
    let apply = |f| app(f, (0..5).rev().map(OptionBExprAst::BVar).collect());
    let ty = prod_ty(bv64_ty(), c("NobleMemSem.Mem"));
    let eq = eq_ast(ty, apply(evaluator(c(prog), links)), apply(rhs));
    (0..4).fold(forall_e(c("NobleMemSem.Mem"), eq), |body, _| forall_e(bv64_ty(), body))
}

/// Construct an existential at exactly the minimum allowed stack size. No user predicate wrapper.
pub fn build_store_world_nonvacuous_companion_ast(
    entry_pre_def_name: &str,
    max_stack_bytes: u64,
) -> OptionBExprAst {
    let init_field = |field: &str| {
        app(c(&format!("X86_64MemSem.MemAbiInitState.{field}")), vec![OptionBExprAst::BVar(1)])
    };
    let list_mr = app(c("List"), vec![c("NobleMemSem.MemRange")]);
    let exists = |ty: OptionBExprAst, body| app(c("Exists"), vec![ty.clone(), lam(ty, body)]);

    let nv_body = and_chain(vec![
        eq_ast(
            c("Nat"),
            app(
                c("HMod.hMod"),
                vec![
                    c("Nat"),
                    c("Nat"),
                    c("Nat"),
                    app(c("instHMod"), vec![c("Nat"), c("Nat.instMod")]),
                    app(c("BitVec.toNat"), vec![nat_lit("64"), init_field("rsp0")]),
                    nat_lit("16"),
                ],
            ),
            nat_lit("8"),
        ),
        app(
            c("X86_64CallLinkSem.StackMemDisjoint"),
            vec![init_field("rsp0"), nat_u64(max_stack_bytes), init_field("readable"), OptionBExprAst::BVar(0)],
        ),
        app(
            c("X86_64StoreWorldSem.SWEntryPreSat"),
            vec![c(entry_pre_def_name), OptionBExprAst::BVar(1), OptionBExprAst::BVar(0)],
        ),
    ]);
    exists(c("X86_64MemSem.MemAbiInitState"), exists(list_mr, nv_body))
}

/// Derive BOTH `OptionBTargetBinding` (with all consumer-derived `expected_defs`) AND the exact
/// `expected_theorem_ast` strictly inside `noble-pcc` from a parsed `.nssa` program (zero
/// caller-authored ASTs!).
pub fn build_consumer_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
) -> Result<ConsumerBuiltObligation, ReleaseDenial> {
    build_consumer_store_world_obligation_inner(spec, None)
}

/// Consumer-owned linked Option B obligation builder binding a consumer-verified
/// [`ValidatedLinkedGraph`] into `expected_defs` and the hardened linked theorem AST.
pub fn build_consumer_linked_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
    caller_def_name: &str,
    linked_graph: &ValidatedLinkedGraph,
) -> Result<ConsumerBuiltObligation, ReleaseDenial> {
    build_consumer_store_world_obligation_inner(spec, Some((caller_def_name, linked_graph)))
}

fn builtin_linked_callee_ast(
    lc: &ResolvedLinkedCallee,
    bytes_def: &str,
) -> Result<(OptionBExprAst, Option<(String, OptionBExprAst)>), ReleaseDenial> {
    let fn_hash = OptionBExprAst::StrVal(encode_hex32(&lc.placed_bytes_blake3()));
    let (contract_fn, exec_fn, peak_fn, sound_arg, companion) = match lc.kind() {
        BuiltinCalleeKind::Fnv1aHashU8 => ("X86_64CallLinkSem.fnv1aHashU8Contract", "X86_64CallLinkSem.execFnv1aCallee", "X86_64CallLinkSem.execFnv1aPeakStack", app(c("X86_64CallLinkSem.fnv1a_hash_u8_callee_sound"), vec![fn_hash.clone()]), None),
        BuiltinCalleeKind::Rfc1071CksumU8 => ("X86_64CallLinkSem.rfc1071CksumU8Contract", "X86_64CallLinkSem.execCksumCallee", "X86_64CallLinkSem.execCksumPeakStack", app(c("X86_64CallLinkSem.rfc1071_cksum_u8_callee_sound"), vec![fn_hash.clone()]), None),
        BuiltinCalleeKind::BytesEqAvx512 => ("X86_64CallLinkSem.bytesEqAvx512Contract", "X86_64CallLinkSem.execBytesEqCallee", "X86_64CallLinkSem.execBytesEqPeakStack", app(c("X86_64CallLinkSem.bytes_eq_avx512_callee_sound"), vec![fn_hash.clone()]), None),
        BuiltinCalleeKind::RespIndexLfAvx512 => ("X86_64CallLinkSem.respIndexLfAvx512Contract", "X86_64CallLinkSem.execRespIndexCallee", "X86_64CallLinkSem.execRespIndexPeakStack", app(c("X86_64CallLinkSem.resp_index_lf_avx512_callee_sound"), vec![fn_hash.clone()]), None),
        BuiltinCalleeKind::RespCtrlScanAvx2 => {
            let sound_def = format!("{}.sound", lc.lean_linked_callee_ident());
            let sound_ty = app(c("X86_64CallLinkSem.CalleeSound"), vec![c("X86_64ContractSwapSem.execK1Avx2Callee"), c(bytes_def), app(c("X86_64ContractSwapSem.byteClassScannerContract"), vec![fn_hash.clone()])]);
            ("X86_64ContractSwapSem.byteClassScannerContract", "X86_64ContractSwapSem.execK1Avx2Callee", "X86_64ContractSwapSem.execK1Avx2PeakStack", c(&sound_def), Some((sound_def, sound_ty)))
        }
        BuiltinCalleeKind::MemEqU8 => return Err(ReleaseDenial::new(E_OPTB_UNSUPPORTED_CALLEE_KIND, "scalar MemEqU8 has no pinned Lean CalleeContract in Option B; use BytesEqAvx512")),
        BuiltinCalleeKind::StoreWorldCallee => return Err(ReleaseDenial::new(E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED, format!("StoreWorldCallee `{}` requires child StoreWorldProg/EntryPre AST metadata for Option B binding", lc.lean_linked_callee_ident()))),
    };
    Ok((app(c("X86_64CallLinkSem.LinkedCallee.mk"), vec![nat_u64(lc.target_offset()), app(c(contract_fn), vec![fn_hash]), c(bytes_def), c(exec_fn), c(peak_fn), sound_arg]), companion))
}

fn build_consumer_store_world_obligation_inner(
    spec: &ConsumerStoreWorldSpec<'_>,
    linked: Option<(&str, &ValidatedLinkedGraph)>,
) -> Result<ConsumerBuiltObligation, ReleaseDenial> {
    let ConsumerStoreWorldSpec {
        parsed_ssa, spec_id, contract_id, abi_id, artifact_blake3, artifact_len, artifact_layout,
        theorem_name, artifact_def_name, prog_def_name, entry_pre_def_name, max_stack_bytes,
        ref prog_binding_mode, nonvacuous_theorem_name, behavioral_spec,
    } = *spec;
    let candidate_ssa_blake3 = decode_hex_32(parsed_ssa.ssa_blake3(), "candidate_ssa_blake3")?;
    let (core_mode, companion_nonempty) = match prog_binding_mode {
        OptionBProgBindingMode::DirectExactDef => (CoreProgBindingMode::DirectExactDef, false),
        OptionBProgBindingMode::CompanionProgEq { theorem_name: eq_thm } => {
            (CoreProgBindingMode::CompanionProgEq, !eq_thm.trim().is_empty())
        }
    };
    let verdict = validate_consumer_statement_binding(&CoreStatementBindingInput {
        theorem_name_nonempty: !theorem_name.trim().is_empty(),
        artifact_def_name_nonempty: !artifact_def_name.trim().is_empty(),
        prog_def_name_nonempty: !prog_def_name.trim().is_empty(),
        entry_pre_def_name_nonempty: !entry_pre_def_name.trim().is_empty(),
        nonvacuous_theorem_name_nonempty: !nonvacuous_theorem_name.trim().is_empty(),
        prog_binding_mode: core_mode,
        companion_theorem_name_nonempty: companion_nonempty,
        is_linked: linked.is_some(),
        caller_def_name_nonempty: linked.is_some_and(|(cd, _)| !cd.trim().is_empty()),
        caller_equals_artifact_def: linked.is_some_and(|(cd, _)| cd == artifact_def_name),
        direct_callees_empty: linked.is_none_or(|(_, g)| g.direct_callees().is_empty()),
        caller_ssa_matches: linked.is_none_or(|(_, g)| g.caller_ssa_blake3() == candidate_ssa_blake3),
        linked_image_matches: linked.is_none_or(|(_, g)| g.linked_image_blake3() == artifact_blake3 && g.linked_image_len() == artifact_len),
        caller_code_matches_artifact: linked.is_none_or(|(_, g)| g.caller_code_blake3() == artifact_blake3 && g.caller_code_len() == artifact_len),
        composed_stack_bytes: linked.map_or(0, |(_, g)| g.composed_stack_bytes()),
        max_stack_bytes,
        has_behavioral_spec: behavioral_spec.is_some(),
    })
    .map_err(map_stmt_core_err)?;
    let entry_pre_ast = store_world_entry_pre_to_optb_ast(parsed_ssa.entry_pre())?;
    let mut expected_defs = vec![
        OptionBExpectedDef {
            name: artifact_def_name.to_string(),
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: artifact_layout.is_chunked(), expected_blake3: artifact_blake3, expected_len: artifact_len,
            },
        },
        OptionBExpectedDef { name: entry_pre_def_name.to_string(), expected: OptionBExpectedDefValue::ExactDefValueAst(entry_pre_ast) },
    ];
    match prog_binding_mode {
        OptionBProgBindingMode::DirectExactDef => expected_defs.push(OptionBExpectedDef {
            name: prog_def_name.to_string(),
            expected: OptionBExpectedDefValue::ExactDefValueAst(store_world_prog_to_optb_ast(parsed_ssa)?),
        }),
        OptionBProgBindingMode::CompanionProgEq { theorem_name: eq_thm } => {
            expected_defs.push(OptionBExpectedDef {
                name: eq_thm.clone(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(build_store_world_prog_eq_companion_ast(prog_def_name, parsed_ssa)?),
            });
        }
    }
    expected_defs.push(OptionBExpectedDef {
        name: nonvacuous_theorem_name.to_string(),
        expected: OptionBExpectedDefValue::CompanionTheoremAst(build_store_world_nonvacuous_companion_ast(entry_pre_def_name, max_stack_bytes)),
    });
    let translation = if let Some((caller_def_name, graph)) = linked {
        if verdict.requires_caller_def {
            expected_defs.push(OptionBExpectedDef {
                name: caller_def_name.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: artifact_layout.is_chunked(),
                    expected_blake3: graph.caller_code_blake3(),
                    expected_len: graph.caller_code_len(),
                },
            });
        }
        for lc in graph.direct_callees() {
            let bytes_def = format!("{}.bytes", lc.lean_linked_callee_ident());
            expected_defs.push(OptionBExpectedDef {
                name: bytes_def.clone(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false, expected_blake3: lc.placed_bytes_blake3(), expected_len: lc.placed_bytes().len(),
                },
            });
            let (callee_ast, sound_companion) = builtin_linked_callee_ast(lc, &bytes_def)?;
            if let Some((sound_name, sound_ty)) = sound_companion {
                expected_defs.push(OptionBExpectedDef { name: sound_name, expected: OptionBExpectedDefValue::CompanionTheoremAst(sound_ty) });
            }
            expected_defs.push(OptionBExpectedDef {
                name: lc.lean_linked_callee_ident().to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(callee_ast),
            });
        }
        build_store_world_linked_pcc_sound_stmt_ast(prog_def_name, entry_pre_def_name, caller_def_name, artifact_def_name, artifact_layout, max_stack_bytes, graph)
    } else {
        build_store_world_pcc_sound_stmt_ast(prog_def_name, entry_pre_def_name, artifact_def_name, artifact_layout, max_stack_bytes)
    };
    let (expected_theorem_ast, depth) = match behavioral_spec {
        None => (translation, VerificationDepth::CompilationVerified),
        Some(pin) => {
            let expected_ast_blake3 = pin.expected_ast_blake3;
            let name = pin.definition_name();
            let (_, links, _) = linked_table_asts(linked.map(|(_, g)| g));
            let bridge = universal_result_eq(prog_def_name, c(&name), links);
            expected_defs.push(OptionBExpectedDef {
                name, expected: OptionBExpectedDefValue::BehavioralSpecAstDigest { expected_ast_blake3 },
            });
            (app(c("And"), vec![translation, bridge]), VerificationDepth::SpecVerified)
        }
    };
    Ok(ConsumerBuiltObligation {
        binding: OptionBTargetBinding {
            spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, theorem_name: theorem_name.to_string(), expected_defs,
        },
        expected_theorem_ast, depth, max_stack_bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};

    const SAMPLE_SW_SSA: &str = r#"
@pre writable_const 0 64
fn add_const_demo(buf.u8 %dst, %a: i64, %b: i64, %c: i64) -> i64 {
  %k = const 42
  %r = i64.add %a, %k
  ret %r
}
"#;

    #[test]
    fn consumer_stmt_builder_derives_store_world_and_regalloc_asts_without_caller_ast() {
        let parsed = parse_store_world_ssa_with_resolver(
            SAMPLE_SW_SSA,
            &BuiltinCalleeResolver::with_builtin_proved_kernels(),
        )
        .expect("parse sample StoreWorld SSA");
        let mut spec = ConsumerStoreWorldSpec {
            parsed_ssa: &parsed,
            spec_id: [0x11u8; 32],
            contract_id: [0x22u8; 32],
            abi_id: [0x33u8; 32],
            artifact_blake3: [0x44u8; 32],
            artifact_len: 16,
            artifact_layout: ArtifactByteListLayout::FlatListUInt8,
            theorem_name: "Demo.sw_pcc_sound",
            artifact_def_name: "Demo.codeBytes",
            prog_def_name: "Demo.prog",
            entry_pre_def_name: "Demo.entryPre",
            max_stack_bytes: 128,
            prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
            nonvacuous_theorem_name: "Demo.nonvacuous",
            behavioral_spec: None,
        };
        let built = build_consumer_store_world_obligation(&spec).expect("translation");
        assert_eq!(built.depth(), VerificationDepth::CompilationVerified);
        let pin = BehavioralSpecPin { expected_ast_blake3: [0xa5; 32] };
        spec.behavioral_spec = Some(&pin);
        let strong = build_consumer_store_world_obligation(&spec).expect("refinement");
        assert_eq!(strong.depth(), VerificationDepth::SpecVerified);
        assert_eq!(strong.expected_theorem_ast(), &app(c("And"), vec![
            built.expected_theorem_ast().clone(),
            universal_result_eq("Demo.prog", c(&format!("NobleSpec.h{}", "a5".repeat(32))), app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")])),
        ]));
        spec.nonvacuous_theorem_name = "";
        assert_eq!(build_consumer_store_world_obligation(&spec).unwrap_err().code, "E_OPTB_INVALID_IDENTIFIER");

        assert_eq!(built.authority(), OptionBStatementAuthority::ConsumerGenerated);
        assert_eq!(built.binding().expected_defs.len(), 4);
        match built.expected_theorem_ast() {
            OptionBExprAst::App(lhs_and, rhs_exec) => {
                assert!(matches!(rhs_exec.as_ref(), OptionBExprAst::ForallE { ty: _, body: _ }));
                assert!(matches!(lhs_and.as_ref(), OptionBExprAst::App(_, _)));
            }
            other => panic!("expected top-level And(validateStoreWorldLinked = true, ForallE ...), got {other:?}"),
        }
        let ra_err = build_regalloc_linked_stmt_ast(
            "Demo.prog",
            "Demo.plan",
            "Demo.codeChunks",
            ArtifactByteListLayout::ChunkedListOfLists,
        )
        .expect_err("RegAllocLinked Option B statement builder must be quarantined");
        assert_eq!(ra_err.code, E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED);
    }
}
