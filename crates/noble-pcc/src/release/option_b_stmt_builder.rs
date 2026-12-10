#![forbid(unsafe_code)]
//! Consumer-Owned Option B Statement AST & Value-Binding Builder (closes Soundness Audit C2).
//!
//! Derives exact Lean 4.35 `OptionBExprAst` theorem statements and consumer-owned `expected_defs`
//! directly from parsed `StoreWorldSsaProgram` + `StoreWorldEntryPre` + artifact metadata strictly
//! INSIDE `noble-pcc` — ZERO caller-authored statement ASTs.

use noble_ssa::nssa_call_ir::{LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    MemRegionClass, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    WritableTableExtent,
};

use super::check::decode_hex_32;
use super::custody::ReleaseDenial;
use super::option_b_sandbox::{
    OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBStatementAuthority,
    OptionBTargetBinding,
};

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

/// Consumer-pinned behavioral specification binding required to earn `VerificationDepth::SpecVerified`
/// (Soundness Audit H1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehavioralSpecPin {
    pub def_or_thm_name: String,
    pub expected_ast_blake3: [u8; 32],
}

/// Closed enum of supported consumer-owned Option B theorem shapes (`X86_64StoreWorldSem` and
/// `X86_64RegAllocLinkedSem`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionBTheoremShape {
    /// 15-conjunct `X86_64StoreWorldSem.ExecStoreWorldLinked` theorem (`max_stack_bytes` bound).
    StoreWorldLinked { max_stack_bytes: u64 },
    /// `X86_64RegAllocLinkedSem.ExecRALinked` + `raCallerStepBound` + `LinkedPost` theorem.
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
    pub nonvacuous_theorem_name: Option<&'a str>,
    pub behavioral_spec: Option<&'a BehavioralSpecPin>,
}

/// Sealed consumer-generated Option B obligation (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerBuiltObligation {
    binding: OptionBTargetBinding,
    expected_theorem_ast: OptionBExprAst,
    authority: OptionBStatementAuthority,
}

impl ConsumerBuiltObligation {
    pub fn binding(&self) -> &OptionBTargetBinding {
        &self.binding
    }

    pub fn expected_theorem_ast(&self) -> &OptionBExprAst {
        &self.expected_theorem_ast
    }

    pub const fn authority(&self) -> OptionBStatementAuthority {
        self.authority
    }
}

fn c(name: &str) -> OptionBExprAst {
    OptionBExprAst::Const(name.to_string())
}

fn app(head: OptionBExprAst, args: Vec<OptionBExprAst>) -> OptionBExprAst {
    OptionBExprAst::app_chain(head, args)
}

fn nat_lit(digits: &str) -> OptionBExprAst {
    app(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBExprAst::NatVal(digits.to_string()),
            app(c("instOfNatNat"), vec![OptionBExprAst::NatVal(digits.to_string())]),
        ],
    )
}

fn nat_usize(v: usize) -> OptionBExprAst {
    nat_lit(&v.to_string())
}

fn nat_u64(v: u64) -> OptionBExprAst {
    nat_lit(&v.to_string())
}

fn bool_ast(b: bool) -> OptionBExprAst {
    c(if b { "Bool.true" } else { "Bool.false" })
}

fn list_ast(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = app(c("List.nil"), vec![elem_ty.clone()]);
    for elem in elems.into_iter().rev() {
        acc = app(c("List.cons"), vec![elem_ty.clone(), elem, acc]);
    }
    acc
}

fn prod_ty(a: OptionBExprAst, b: OptionBExprAst) -> OptionBExprAst {
    app(c("Prod"), vec![a, b])
}

fn prod_mk(
    ta: OptionBExprAst,
    tb: OptionBExprAst,
    a: OptionBExprAst,
    b: OptionBExprAst,
) -> OptionBExprAst {
    app(c("Prod.mk"), vec![ta, tb, a, b])
}

fn forall_e(ty: OptionBExprAst, body: OptionBExprAst) -> OptionBExprAst {
    OptionBExprAst::ForallE { ty: Box::new(ty), body: Box::new(body) }
}

fn lam(ty: OptionBExprAst, body: OptionBExprAst) -> OptionBExprAst {
    OptionBExprAst::Lam { ty: Box::new(ty), body: Box::new(body) }
}

fn eq_ast(ty: OptionBExprAst, lhs: OptionBExprAst, rhs: OptionBExprAst) -> OptionBExprAst {
    app(c("Eq"), vec![ty, lhs, rhs])
}

fn le_nat(lhs: OptionBExprAst, rhs: OptionBExprAst) -> OptionBExprAst {
    app(c("LE.le"), vec![c("Nat"), c("instLENat"), lhs, rhs])
}

fn and_chain(items: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut it = items.into_iter().rev();
    let Some(mut acc) = it.next() else {
        return c("True");
    };
    for item in it {
        acc = app(c("And"), vec![item, acc]);
    }
    acc
}

fn bv64_ty() -> OptionBExprAst {
    app(c("BitVec"), vec![nat_lit("64")])
}

fn artifact_bytes_expr(artifact_def_name: &str, layout: ArtifactByteListLayout) -> OptionBExprAst {
    match layout {
        ArtifactByteListLayout::FlatListUInt8 => c(artifact_def_name),
        ArtifactByteListLayout::ChunkedListOfLists => {
            app(c("List.flatten"), vec![c("UInt8"), c(artifact_def_name)])
        }
    }
}

fn mem_region_class_ast(rc: MemRegionClass) -> OptionBExprAst {
    match rc {
        MemRegionClass::Ram => c("X86_64StoreWorldSem.MemRegionClass.ram"),
        MemRegionClass::MmioVolatile => c("X86_64StoreWorldSem.MemRegionClass.mmioVolatile"),
    }
}

fn load_width_ast(w: LoadWidth) -> OptionBExprAst {
    match w {
        LoadWidth::U8 => c("X86_64CallLinkSem.LoadWidth.u8"),
        LoadWidth::U16 => c("X86_64CallLinkSem.LoadWidth.u16"),
        LoadWidth::U32 => c("X86_64CallLinkSem.LoadWidth.u32"),
        LoadWidth::U64 => c("X86_64CallLinkSem.LoadWidth.u64"),
    }
}

fn store_width_ast(w: StoreWidth) -> OptionBExprAst {
    match w {
        StoreWidth::U8 => c("X86_64StoreWorldSem.StoreWidth.u8"),
        StoreWidth::U16 => c("X86_64StoreWorldSem.StoreWidth.u16"),
        StoreWidth::U32 => c("X86_64StoreWorldSem.StoreWidth.u32"),
        StoreWidth::U64 => c("X86_64StoreWorldSem.StoreWidth.u64"),
    }
}

fn scalar_binop_ast(op: ScalarBinOp) -> OptionBExprAst {
    match op {
        ScalarBinOp::Add => c("X86_64CallLinkSem.ScalarBinOp.add"),
        ScalarBinOp::Sub => c("X86_64CallLinkSem.ScalarBinOp.sub"),
        ScalarBinOp::Mul => c("X86_64CallLinkSem.ScalarBinOp.mul"),
        ScalarBinOp::Band => c("X86_64CallLinkSem.ScalarBinOp.band"),
        ScalarBinOp::Bor => c("X86_64CallLinkSem.ScalarBinOp.bor"),
        ScalarBinOp::Bxor => c("X86_64CallLinkSem.ScalarBinOp.bxor"),
        ScalarBinOp::Shl => c("X86_64CallLinkSem.ScalarBinOp.shl"),
        ScalarBinOp::Shr => c("X86_64CallLinkSem.ScalarBinOp.shr"),
        ScalarBinOp::Eq => c("X86_64CallLinkSem.ScalarBinOp.eq"),
        ScalarBinOp::Ne => c("X86_64CallLinkSem.ScalarBinOp.ne"),
        ScalarBinOp::Ult => c("X86_64CallLinkSem.ScalarBinOp.ult"),
        ScalarBinOp::Ule => c("X86_64CallLinkSem.ScalarBinOp.ule"),
        ScalarBinOp::Slt => c("X86_64CallLinkSem.ScalarBinOp.slt"),
        ScalarBinOp::Sle => c("X86_64CallLinkSem.ScalarBinOp.sle"),
    }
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

/// Consumer-owned builder for the canonical 15-conjunct `X86_64StoreWorldSem.ExecStoreWorldLinked`
/// Option B target theorem AST (0-callee StoreWorld leaf kernel shape).
pub fn build_store_world_pcc_sound_stmt_ast(
    prog_def_name: &str,
    entry_pre_def_name: &str,
    artifact_def_name: &str,
    artifact_layout: ArtifactByteListLayout,
    max_stack_bytes: u64,
) -> OptionBExprAst {
    let init_field = |field: &str, depth: u64| {
        app(c(&format!("X86_64MemSem.MemAbiInitState.{field}")), vec![OptionBExprAst::BVar(depth)])
    };
    let post_field = |field: &str, depth: u64| {
        app(c(&format!("X86_64CallLinkSem.CallLinkState.{field}")), vec![OptionBExprAst::BVar(depth)])
    };

    let nil_link = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]);
    let nil_callee = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkedCallee")]);
    let spec_ty = prod_ty(bv64_ty(), c("NobleMemSem.Mem"));

    let body_and = and_chain(vec![
        app(
            c("X86_64StoreWorldSem.ExecStoreWorldLinked"),
            vec![
                artifact_bytes_expr(artifact_def_name, artifact_layout),
                nil_callee,
                OptionBExprAst::BVar(2),
                OptionBExprAst::BVar(1),
                app(
                    c("X86_64CallLinkSem.initCallLinkState"),
                    vec![
                        OptionBExprAst::BVar(11),
                        OptionBExprAst::BVar(10),
                        OptionBExprAst::BVar(9),
                        OptionBExprAst::BVar(8),
                    ],
                ),
                OptionBExprAst::BVar(0),
            ],
        ),
        le_nat(
            OptionBExprAst::BVar(1),
            app(
                c("X86_64StoreWorldSem.swStepBound"),
                vec![c(prog_def_name), nil_link.clone(), OptionBExprAst::BVar(11)],
            ),
        ),
        eq_ast(c("Bool"), post_field("halted", 0), c("Bool.true")),
        eq_ast(
            bv64_ty(),
            post_field("rax", 0),
            app(c("Prod.fst"), vec![bv64_ty(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(3)]),
        ),
        forall_e(
            bv64_ty(),
            eq_ast(
                c("UInt8"),
                app(post_field("mem", 1), vec![OptionBExprAst::BVar(0)]),
                app(
                    app(c("Prod.snd"), vec![bv64_ty(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(4)]),
                    vec![OptionBExprAst::BVar(0)],
                ),
            ),
        ),
        app(
            c("NobleMemSem.memFramePreserved"),
            vec![init_field("mem0", 11), post_field("mem", 0), OptionBExprAst::BVar(10)],
        ),
        eq_ast(bv64_ty(), post_field("rbx", 0), init_field("rbx0", 11)),
        eq_ast(bv64_ty(), post_field("rbp", 0), init_field("rbp0", 11)),
        eq_ast(bv64_ty(), post_field("r12", 0), init_field("r12_0", 11)),
        eq_ast(bv64_ty(), post_field("r13", 0), init_field("r13_0", 11)),
        eq_ast(bv64_ty(), post_field("r14", 0), init_field("r14_0", 11)),
        eq_ast(bv64_ty(), post_field("r15", 0), init_field("r15_0", 11)),
        eq_ast(
            bv64_ty(),
            post_field("rsp", 0),
            app(
                c("HAdd.hAdd"),
                vec![
                    bv64_ty(),
                    bv64_ty(),
                    bv64_ty(),
                    app(c("instHAdd"), vec![bv64_ty(), app(c("BitVec.instAdd"), vec![nat_lit("64")])]),
                    init_field("rsp0", 11),
                    app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_lit("8")]),
                ],
            ),
        ),
        eq_ast(bv64_ty(), post_field("retPc", 0), init_field("retAddr", 11)),
        le_nat(post_field("maxStackUsed", 0), nat_u64(max_stack_bytes)),
    ]);

    let exists_post = app(
        c("Exists"),
        vec![c("X86_64CallLinkSem.CallLinkState"), lam(c("X86_64CallLinkSem.CallLinkState"), body_and)],
    );
    let exists_steps = app(c("Exists"), vec![c("Nat"), lam(c("Nat"), exists_post)]);
    let forall_havoc = forall_e(forall_e(c("Nat"), c("X86_64CallLinkSem.CallerSavedHavoc")), exists_steps);

    let eval_spec_val = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            c(prog_def_name),
            nil_link,
            init_field("rdi", 7),
            init_field("rsi", 7),
            init_field("rdx", 7),
            init_field("rcx", 7),
            init_field("mem0", 7),
        ],
    );
    let let_spec = OptionBExprAst::LetE {
        ty: Box::new(spec_ty),
        val: Box::new(eval_spec_val),
        body: Box::new(forall_havoc),
    };

    let halign_ty = eq_ast(
        c("Nat"),
        app(
            c("HMod.hMod"),
            vec![
                c("Nat"),
                c("Nat"),
                c("Nat"),
                app(c("instHMod"), vec![c("Nat"), c("Nat.instMod")]),
                app(c("BitVec.toNat"), vec![nat_lit("64"), init_field("rsp0", 3)]),
                nat_lit("16"),
            ],
        ),
        nat_lit("8"),
    );
    let hstack_ty = le_nat(nat_u64(max_stack_bytes), OptionBExprAst::BVar(2));
    let hdisj_ty = app(
        c("X86_64CallLinkSem.StackMemDisjoint"),
        vec![
            init_field("rsp0", 5),
            OptionBExprAst::BVar(3),
            init_field("readable", 5),
            OptionBExprAst::BVar(4),
        ],
    );
    let hpre_ty = app(
        c("X86_64StoreWorldSem.SWEntryPreSat"),
        vec![c(entry_pre_def_name), OptionBExprAst::BVar(6), OptionBExprAst::BVar(5)],
    );

    forall_e(
        c("X86_64MemSem.MemAbiInitState"),
        forall_e(
            app(c("List"), vec![c("NobleMemSem.MemRange")]),
            forall_e(
                c("Nat"),
                forall_e(
                    c("NobleMemSem.Mem"),
                    forall_e(
                        halign_ty,
                        forall_e(hstack_ty, forall_e(hdisj_ty, forall_e(hpre_ty, let_spec))),
                    ),
                ),
            ),
        ),
    )
}

/// Consumer-owned builder for the `X86_64RegAllocLinkedSem.ExecRALinked` Option B theorem AST
/// matching `validateRALinked_sound` (`EntryOK -> ∃ steps post, ExecRALinked ∧ steps ≤ raCallerStepBound ∧ LinkedPost`).
pub fn build_regalloc_linked_stmt_ast(
    prog_def_name: &str,
    plan_def_name: &str,
    artifact_def_name: &str,
    artifact_layout: ArtifactByteListLayout,
) -> OptionBExprAst {
    let nil_ra_callee = app(c("List.nil"), vec![c("X86_64RegAllocLinkedSem.RALinkedCallee")]);
    let nil_link = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]);
    let init_field = |field: &str, depth: u64| {
        app(c(&format!("X86_64MemSem.MemAbiInitState.{field}")), vec![OptionBExprAst::BVar(depth)])
    };

    let body_and = and_chain(vec![
        app(
            c("X86_64RegAllocLinkedSem.ExecRALinked"),
            vec![
                artifact_bytes_expr(artifact_def_name, artifact_layout),
                nil_ra_callee.clone(),
                init_field("readable", 7),
                OptionBExprAst::BVar(6),
                OptionBExprAst::BVar(3),
                OptionBExprAst::BVar(1),
                app(
                    c("X86_64RegAllocLinkedSem.mkInitialRAState"),
                    vec![OptionBExprAst::BVar(7), OptionBExprAst::BVar(5), OptionBExprAst::BVar(4)],
                ),
                OptionBExprAst::BVar(0),
            ],
        ),
        le_nat(
            OptionBExprAst::BVar(1),
            app(
                c("X86_64RegAllocLinkedSem.raCallerStepBound"),
                vec![
                    c(prog_def_name),
                    c(plan_def_name),
                    nil_link,
                    init_field("rdi", 7),
                    init_field("rsi", 7),
                    init_field("rdx", 7),
                    init_field("rcx", 7),
                    init_field("mem0", 7),
                ],
            ),
        ),
        app(
            c("X86_64RegAllocLinkedSem.LinkedPost"),
            vec![
                c(prog_def_name),
                c(plan_def_name),
                nil_ra_callee.clone(),
                OptionBExprAst::BVar(7),
                OptionBExprAst::BVar(6),
                OptionBExprAst::BVar(5),
                OptionBExprAst::BVar(0),
            ],
        ),
    ]);

    let exists_post = app(
        c("Exists"),
        vec![
            c("X86_64RegAllocLinkedSem.RALinkedState"),
            lam(c("X86_64RegAllocLinkedSem.RALinkedState"), body_and),
        ],
    );
    let exists_steps = app(c("Exists"), vec![c("Nat"), lam(c("Nat"), exists_post)]);
    let hentry_ty = app(
        c("X86_64RegAllocLinkedSem.EntryOK"),
        vec![
            c(prog_def_name),
            c(plan_def_name),
            nil_ra_callee,
            OptionBExprAst::BVar(4),
            OptionBExprAst::BVar(3),
            OptionBExprAst::BVar(2),
        ],
    );

    forall_e(
        c("X86_64MemSem.MemAbiInitState"),
        forall_e(
            app(c("List"), vec![c("NobleMemSem.MemRange")]),
            forall_e(
                c("Nat"),
                forall_e(
                    c("NobleMemSem.Mem"),
                    forall_e(c("X86_64RegAllocLinkedSem.RAHavoc"), forall_e(hentry_ty, exists_steps)),
                ),
            ),
        ),
    )
}

/// Consumer-owned builder for the `evalStoreWorldProg ∧ swStepBound` companion equivalence theorem
/// AST tying `prog_def_name` to the parsed `.nssa` `StoreWorldProg`.
pub fn build_store_world_prog_eq_companion_ast(
    prog_def_name: &str,
    parsed: &StoreWorldSsaProgram,
) -> Result<OptionBExprAst, ReleaseDenial> {
    let parsed_prog_ast = store_world_prog_to_optb_ast(parsed)?;
    let nil_link = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]);
    let spec_ty = prod_ty(bv64_ty(), c("NobleMemSem.Mem"));
    let eval_lhs = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            c(prog_def_name),
            nil_link.clone(),
            OptionBExprAst::BVar(4),
            OptionBExprAst::BVar(3),
            OptionBExprAst::BVar(2),
            OptionBExprAst::BVar(1),
            OptionBExprAst::BVar(0),
        ],
    );
    let eval_rhs = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            parsed_prog_ast.clone(),
            nil_link.clone(),
            OptionBExprAst::BVar(4),
            OptionBExprAst::BVar(3),
            OptionBExprAst::BVar(2),
            OptionBExprAst::BVar(1),
            OptionBExprAst::BVar(0),
        ],
    );
    let eval_eq = forall_e(
        bv64_ty(),
        forall_e(
            bv64_ty(),
            forall_e(
                bv64_ty(),
                forall_e(bv64_ty(), forall_e(c("NobleMemSem.Mem"), eq_ast(spec_ty, eval_lhs, eval_rhs))),
            ),
        ),
    );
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

/// Consumer-owned builder for the `NobleOptionBTactics.NobleNonVacuous` entry precondition witness AST.
pub fn build_store_world_nonvacuous_companion_ast(
    entry_pre_def_name: &str,
    max_stack_bytes: u64,
) -> OptionBExprAst {
    let init_field = |field: &str, expr: OptionBExprAst| {
        app(c(&format!("X86_64MemSem.MemAbiInitState.{field}")), vec![expr])
    };
    let list_mr = app(c("List"), vec![c("NobleMemSem.MemRange")]);
    let inner_prod = prod_ty(list_mr.clone(), c("Nat"));
    let outer_prod = prod_ty(c("X86_64MemSem.MemAbiInitState"), inner_prod.clone());
    let p_fst = || {
        app(c("Prod.fst"), vec![c("X86_64MemSem.MemAbiInitState"), inner_prod.clone(), OptionBExprAst::BVar(0)])
    };
    let p_snd = || {
        app(c("Prod.snd"), vec![c("X86_64MemSem.MemAbiInitState"), inner_prod.clone(), OptionBExprAst::BVar(0)])
    };
    let p_snd_fst = || app(c("Prod.fst"), vec![list_mr.clone(), c("Nat"), p_snd()]);
    let p_snd_snd = || app(c("Prod.snd"), vec![list_mr.clone(), c("Nat"), p_snd()]);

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
                    app(c("BitVec.toNat"), vec![nat_lit("64"), init_field("rsp0", p_fst())]),
                    nat_lit("16"),
                ],
            ),
            nat_lit("8"),
        ),
        le_nat(nat_u64(max_stack_bytes), p_snd_snd()),
        app(
            c("X86_64CallLinkSem.StackMemDisjoint"),
            vec![init_field("rsp0", p_fst()), p_snd_snd(), init_field("readable", p_fst()), p_snd_fst()],
        ),
        app(
            c("X86_64StoreWorldSem.SWEntryPreSat"),
            vec![c(entry_pre_def_name), p_fst(), p_snd_fst()],
        ),
    ]);
    app(c("NobleOptionBTactics.NobleNonVacuous"), vec![outer_prod.clone(), lam(outer_prod, nv_body)])
}

/// Derive BOTH `OptionBTargetBinding` (with all consumer-derived `expected_defs`) AND the exact
/// `expected_theorem_ast` strictly inside `noble-pcc` from a parsed `.nssa` program (zero
/// caller-authored ASTs!).
pub fn build_consumer_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
) -> Result<ConsumerBuiltObligation, ReleaseDenial> {
    let ConsumerStoreWorldSpec {
        parsed_ssa,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        artifact_len,
        artifact_layout,
        theorem_name,
        artifact_def_name,
        prog_def_name,
        entry_pre_def_name,
        max_stack_bytes,
        ref prog_binding_mode,
        nonvacuous_theorem_name,
        behavioral_spec,
    } = *spec;

    for (label, val) in [
        ("theorem_name", theorem_name),
        ("artifact_def_name", artifact_def_name),
        ("prog_def_name", prog_def_name),
        ("entry_pre_def_name", entry_pre_def_name),
    ] {
        if val.trim().is_empty() {
            return Err(ReleaseDenial::new(
                "E_OPTB_INVALID_IDENTIFIER",
                format!("consumer Option B statement builder requires non-empty `{label}`"),
            ));
        }
    }

    let candidate_ssa_blake3 = decode_hex_32(parsed_ssa.ssa_blake3(), "candidate_ssa_blake3")?;
    let entry_pre_ast = store_world_entry_pre_to_optb_ast(parsed_ssa.entry_pre())?;

    let mut expected_defs = vec![
        OptionBExpectedDef {
            name: artifact_def_name.to_string(),
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: artifact_layout.is_chunked(),
                expected_blake3: artifact_blake3,
                expected_len: artifact_len,
            },
        },
        OptionBExpectedDef {
            name: entry_pre_def_name.to_string(),
            expected: OptionBExpectedDefValue::ExactDefValueAst(entry_pre_ast),
        },
    ];
    match prog_binding_mode {
        OptionBProgBindingMode::DirectExactDef => {
            expected_defs.push(OptionBExpectedDef {
                name: prog_def_name.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(store_world_prog_to_optb_ast(
                    parsed_ssa,
                )?),
            });
        }
        OptionBProgBindingMode::CompanionProgEq { theorem_name: eq_thm } => {
            if eq_thm.trim().is_empty() {
                return Err(ReleaseDenial::new(
                    "E_OPTB_INVALID_IDENTIFIER",
                    "CompanionProgEq theorem_name must be non-empty",
                ));
            }
            expected_defs.push(OptionBExpectedDef {
                name: eq_thm.clone(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    build_store_world_prog_eq_companion_ast(prog_def_name, parsed_ssa)?,
                ),
            });
        }
    }
    if let Some(nv_thm) = nonvacuous_theorem_name {
        if nv_thm.trim().is_empty() {
            return Err(ReleaseDenial::new(
                "E_OPTB_INVALID_IDENTIFIER",
                "nonvacuous_theorem_name must be non-empty when supplied",
            ));
        }
        expected_defs.push(OptionBExpectedDef {
            name: nv_thm.to_string(),
            expected: OptionBExpectedDefValue::CompanionTheoremAst(
                build_store_world_nonvacuous_companion_ast(entry_pre_def_name, max_stack_bytes),
            ),
        });
    }
    if let Some(BehavioralSpecPin { def_or_thm_name, expected_ast_blake3 }) = behavioral_spec {
        if def_or_thm_name.trim().is_empty() {
            return Err(ReleaseDenial::new(
                "E_OPTB_INVALID_IDENTIFIER",
                "behavioral_spec.def_or_thm_name must be non-empty",
            ));
        }
        expected_defs.push(OptionBExpectedDef {
            name: def_or_thm_name.clone(),
            expected: OptionBExpectedDefValue::BehavioralSpecAstDigest {
                expected_ast_blake3: *expected_ast_blake3,
            },
        });
    }

    let expected_theorem_ast = build_store_world_pcc_sound_stmt_ast(
        prog_def_name,
        entry_pre_def_name,
        artifact_def_name,
        artifact_layout,
        max_stack_bytes,
    );

    Ok(ConsumerBuiltObligation {
        binding: OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: theorem_name.to_string(),
            expected_defs,
        },
        expected_theorem_ast,
        authority: OptionBStatementAuthority::ConsumerGenerated,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::nssa_call_ir::CalleeRegistry;
    use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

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
        let parsed = parse_store_world_ssa(SAMPLE_SW_SSA, &CalleeRegistry::with_builtin_proved_kernels())
            .expect("parse sample StoreWorld SSA");
        let built = build_consumer_store_world_obligation(&ConsumerStoreWorldSpec {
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
            nonvacuous_theorem_name: Some("Demo.nonvacuous"),
            behavioral_spec: None,
        })
        .expect("build consumer StoreWorld obligation");

        assert_eq!(built.authority(), OptionBStatementAuthority::ConsumerGenerated);
        assert_eq!(built.binding().expected_defs.len(), 4);
        assert!(matches!(
            built.expected_theorem_ast(),
            OptionBExprAst::ForallE { ty: _, body: _ }
        ));
        let ra_ast = build_regalloc_linked_stmt_ast(
            "Demo.prog",
            "Demo.plan",
            "Demo.codeChunks",
            ArtifactByteListLayout::ChunkedListOfLists,
        );
        assert!(matches!(ra_ast, OptionBExprAst::ForallE { ty: _, body: _ }));
    }
}
