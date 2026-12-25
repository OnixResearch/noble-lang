use super::{
    check::decode_hex_32,
    custody::ReleaseDenial,
    dn, hex32,
    option_b_sandbox::{
        OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBStatementAuthority,
        OptionBTargetBinding,
    },
    receipt::VerificationDepth,
};
use noble_pcc_elf_core::optb_stmt_core::{
    validate_consumer_statement_binding, validate_option_b_theorem_shape, CoreOptionBTheoremShape,
    CoreProgBindingMode, CoreStatementBindingInput, OptBStmtCoreError,
};
use noble_ssa_ast::{
    LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, WritableTableExtent,
};
use noble_verify_core::linked_admission::{
    BuiltinCalleeKind, ResolvedLinkedCallee, ValidatedLinkedGraph,
};
pub_codes!(
    E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
    E_OPTB_UNSUPPORTED_CALLEE_KIND,
    E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED
);
const SW: &str = "X86_64StoreWorldSem";
const CL: &str = "X86_64CallLinkSem";
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArtifactByteListLayout {
    FlatListUInt8,
    ChunkedListOfLists,
}
impl ArtifactByteListLayout {
    pub const fn is_chunked(self) -> bool {
        matches!(self, Self::ChunkedListOfLists)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBProgBindingMode {
    DirectExactDef,
    CompanionProgEq { theorem_name: String },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehavioralSpecPin {
    pub expected_ast_blake3: [u8; 32],
}
impl BehavioralSpecPin {
    pub fn definition_name(&self) -> String {
        format!("NobleSpec.h{}", hex32(&self.expected_ast_blake3))
    }
}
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerBuiltObligation {
    binding: OptionBTargetBinding,
    expected_theorem_ast: OptionBExprAst,
    depth: VerificationDepth,
    pub(super) max_stack_bytes: u64,
}
impl ConsumerBuiltObligation {
    getters!(ref binding: OptionBTargetBinding; ref expected_theorem_ast: OptionBExprAst;);
    pub const fn authority(&self) -> OptionBStatementAuthority {
        OptionBStatementAuthority::ConsumerGenerated
    }
    pub(super) const fn depth(&self) -> VerificationDepth {
        self.depth
    }
}
fn c(n: &str) -> OptionBExprAst {
    OptionBExprAst::Const(n.into())
}
fn q(ns: &str, s: &str) -> OptionBExprAst {
    c(&format!("{ns}.{s}"))
}
fn bv(i: u64) -> OptionBExprAst {
    OptionBExprAst::BVar(i)
}
fn app(h: OptionBExprAst, a: Vec<OptionBExprAst>) -> OptionBExprAst {
    OptionBExprAst::app_chain(h, a)
}
fn bv64_ty() -> OptionBExprAst {
    app(c("BitVec"), vec![nat_lit("64")])
}
fn pf(pfx: &str, f: &str, d: u64) -> OptionBExprAst {
    app(q(pfx, f), vec![bv(d)])
}
fn exp_def(name: impl Into<String>, expected: OptionBExpectedDefValue) -> OptionBExpectedDef {
    OptionBExpectedDef {
        name: name.into(),
        expected,
    }
}
fn nat_lit(d: &str) -> OptionBExprAst {
    app(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBExprAst::NatVal(d.into()),
            app(c("instOfNatNat"), vec![OptionBExprAst::NatVal(d.into())]),
        ],
    )
}
fn nu(v: usize) -> OptionBExprAst {
    nat_lit(&v.to_string())
}
fn n64(v: u64) -> OptionBExprAst {
    nat_lit(&v.to_string())
}
fn list_ast(ty: &OptionBExprAst, xs: Vec<OptionBExprAst>) -> OptionBExprAst {
    xs.into_iter()
        .rev()
        .fold(app(c("List.nil"), vec![ty.clone()]), |acc, e| {
            app(c("List.cons"), vec![ty.clone(), e, acc])
        })
}
fn forall_e(ty: OptionBExprAst, body: OptionBExprAst) -> OptionBExprAst {
    OptionBExprAst::ForallE {
        ty: Box::new(ty),
        body: Box::new(body),
    }
}
fn exists_e(ty: OptionBExprAst, body: OptionBExprAst) -> OptionBExprAst {
    app(
        c("Exists"),
        vec![
            ty.clone(),
            OptionBExprAst::Lam {
                ty: Box::new(ty),
                body: Box::new(body),
            },
        ],
    )
}
fn eq_ast(ty: OptionBExprAst, l: OptionBExprAst, r: OptionBExprAst) -> OptionBExprAst {
    app(c("Eq"), vec![ty, l, r])
}
fn le_nat(l: OptionBExprAst, r: OptionBExprAst) -> OptionBExprAst {
    app(c("LE.le"), vec![c("Nat"), c("instLENat"), l, r])
}
fn and_chain(xs: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut it = xs.into_iter().rev();
    it.next().map_or_else(
        || c("True"),
        |f| it.fold(f, |acc, i| app(c("And"), vec![i, acc])),
    )
}
fn rsp_mod16_eq_8(rsp: OptionBExprAst) -> OptionBExprAst {
    eq_ast(
        c("Nat"),
        app(
            c("HMod.hMod"),
            vec![
                c("Nat"),
                c("Nat"),
                c("Nat"),
                app(c("instHMod"), vec![c("Nat"), c("Nat.instMod")]),
                app(c("BitVec.toNat"), vec![nat_lit("64"), rsp]),
                nat_lit("16"),
            ],
        ),
        nat_lit("8"),
    )
}
pub fn store_world_stmt_to_optb_ast(
    stmt: &StoreWorldStmt,
) -> Result<OptionBExprAst, ReleaseDenial> {
    let (sw, rc_a, lw_a, sw_w) = (
        |ctor: &str, a: Vec<OptionBExprAst>| app(q(SW, &format!("StoreWorldStmt.{ctor}")), a),
        |r| {
            q(
                SW,
                match r {
                    MemRegionClass::Ram => "MemRegionClass.ram",
                    MemRegionClass::MmioVolatile => "MemRegionClass.mmioVolatile",
                },
            )
        },
        |w| {
            q(
                CL,
                match w {
                    LoadWidth::U8 => "LoadWidth.u8",
                    LoadWidth::U16 => "LoadWidth.u16",
                    LoadWidth::U32 => "LoadWidth.u32",
                    LoadWidth::U64 => "LoadWidth.u64",
                },
            )
        },
        |w| {
            q(
                SW,
                match w {
                    StoreWidth::U8 => "StoreWidth.u8",
                    StoreWidth::U16 => "StoreWidth.u16",
                    StoreWidth::U32 => "StoreWidth.u32",
                    StoreWidth::U64 => "StoreWidth.u64",
                },
            )
        },
    );
    Ok(match stmt {
        StoreWorldStmt::Nop => q(SW, "StoreWorldStmt.nop"),
        StoreWorldStmt::Copy { dst, src } => sw("copy", vec![nu(*dst), nu(*src)]),
        StoreWorldStmt::SetConst { dst, imm } => sw(
            "setConst",
            vec![
                nu(*dst),
                app(c("BitVec.ofNat"), vec![nat_lit("64"), n64(*imm)]),
            ],
        ),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => sw(
            "binOp",
            vec![
                q(
                    CL,
                    match op {
                        ScalarBinOp::Add => "ScalarBinOp.add",
                        ScalarBinOp::Sub => "ScalarBinOp.sub",
                        ScalarBinOp::Mul => "ScalarBinOp.mul",
                        ScalarBinOp::Band => "ScalarBinOp.band",
                        ScalarBinOp::Bor => "ScalarBinOp.bor",
                        ScalarBinOp::Bxor => "ScalarBinOp.bxor",
                        ScalarBinOp::Shl => "ScalarBinOp.shl",
                        ScalarBinOp::Shr => "ScalarBinOp.shr",
                        ScalarBinOp::Eq => "ScalarBinOp.eq",
                        ScalarBinOp::Ne => "ScalarBinOp.ne",
                        ScalarBinOp::Ult => "ScalarBinOp.ult",
                        ScalarBinOp::Ule => "ScalarBinOp.ule",
                        ScalarBinOp::Slt => "ScalarBinOp.slt",
                        ScalarBinOp::Sle => "ScalarBinOp.sle",
                    },
                ),
                nu(*dst),
                nu(*lhs),
                nu(*rhs),
            ],
        ),
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        }
        | StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => sw(
            if matches!(
                stmt,
                StoreWorldStmt::LoadBE {
                    rc: _,
                    width: _,
                    dst: _,
                    base: _,
                    idx: _
                }
            ) {
                "loadBE"
            } else {
                "load"
            },
            vec![rc_a(*rc), lw_a(*width), nu(*dst), nu(*base), nu(*idx)],
        ),
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        }
        | StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => sw(
            if matches!(
                stmt,
                StoreWorldStmt::StoreBE {
                    rc: _,
                    width: _,
                    base: _,
                    idx: _,
                    val: _
                }
            ) {
                "storeBE"
            } else {
                "store"
            },
            vec![rc_a(*rc), sw_w(*width), nu(*base), nu(*idx), nu(*val)],
        ),
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => sw(
            if matches!(
                stmt,
                StoreWorldStmt::CallSW {
                    dst: _,
                    callee_idx: _,
                    callee_hash: _,
                    args: _
                }
            ) {
                "callSW"
            } else {
                "call"
            },
            vec![
                nu(*dst),
                nu(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().into()),
                list_ast(&c("Nat"), args.iter().copied().map(nu).collect()),
            ],
        ),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => sw(
            "ifNz",
            vec![
                nu(*cond),
                store_world_stmt_to_optb_ast(then_body)?,
                store_world_stmt_to_optb_ast(else_body)?,
            ],
        ),
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => sw(
            "forLoop",
            vec![
                nu(*count_slot),
                nu(*iter_slot),
                store_world_stmt_to_optb_ast(body)?,
            ],
        ),
        StoreWorldStmt::Pair(s1, s2) => sw(
            "pair",
            vec![
                store_world_stmt_to_optb_ast(s1)?,
                store_world_stmt_to_optb_ast(s2)?,
            ],
        ),
        StoreWorldStmt::BreakIf { cond_slot } => {
            return Err(dn(
                "E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW",
                format!(
                    "BreakIf (cond_slot={cond_slot}) requires NobleBoundedBreakSem.SWBreakStmt"
                ),
            ))
        }
    })
}
pub fn store_world_prog_to_optb_ast(
    prog: &StoreWorldSsaProgram,
) -> Result<OptionBExprAst, ReleaseDenial> {
    Ok(app(
        q(SW, "StoreWorldProg.mk"),
        vec![
            nu(prog.num_slots()),
            nu(prog.frame_bytes()),
            store_world_stmt_to_optb_ast(prog.body())?,
            nu(prog.ret_slot()),
            c(if prog.entry_pre().has_world_token {
                "Bool.true"
            } else {
                "Bool.false"
            }),
        ],
    ))
}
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
    let (pair_ty, opt_none) = (
        app(c("Prod"), vec![c("Nat"), c("Nat")]),
        app(c("Option.none"), vec![c("Nat")]),
    );
    let (triple_ty, mk_pair) = (app(c("Prod"), vec![c("Nat"), pair_ty.clone()]), |a, b| {
        app(c("Prod.mk"), vec![c("Nat"), c("Nat"), a, b])
    });
    let (mk_triple, wt_elems) = (
        |a, b, d| {
            app(
                c("Prod.mk"),
                vec![c("Nat"), pair_ty.clone(), a, mk_pair(b, d)],
            )
        },
        writable_tables
            .iter()
            .map(|t| {
                let WritableTableExtent {
                    ptr_arg,
                    cap_arg,
                    elem_stride: _,
                    max_cap,
                } = *t;
                Ok(app(
                    q(CL, "TableExtentSpec.mk"),
                    vec![
                        nu(ptr_arg),
                        nu(cap_arg),
                        nu(t.stride_shift().map_err(|e| {
                            dn(
                                "E_OPTB_INVALID_ENTRY_PRE",
                                format!("bad writable table stride: {e}"),
                            )
                        })?),
                        n64(max_cap),
                        opt_none.clone(),
                        opt_none.clone(),
                    ],
                ))
            })
            .collect::<Result<Vec<_>, ReleaseDenial>>()?,
    );
    Ok(app(
        q(SW, "StoreWorldEntryPre.mk"),
        vec![
            list_ast(
                &pair_ty,
                readable_const
                    .iter()
                    .map(|&(a, b)| mk_pair(nu(a), n64(b)))
                    .collect(),
            ),
            list_ast(
                &pair_ty,
                writable_const
                    .iter()
                    .map(|&(a, b)| mk_pair(nu(a), n64(b)))
                    .collect(),
            ),
            list_ast(
                &triple_ty,
                readable_slices
                    .iter()
                    .map(|&(a, b, d)| mk_triple(nu(a), nu(b), n64(d)))
                    .collect(),
            ),
            list_ast(&q(CL, "TableExtentSpec"), wt_elems),
            list_ast(
                &triple_ty,
                arg_bounds
                    .iter()
                    .map(|&(a, lo, hi)| mk_triple(nu(a), n64(lo), n64(hi)))
                    .collect(),
            ),
            c(if *has_world_token {
                "Bool.true"
            } else {
                "Bool.false"
            }),
        ],
    ))
}
pub fn build_store_world_pcc_sound_stmt_ast(
    p: &str,
    e: &str,
    a: &str,
    l: ArtifactByteListLayout,
    s: u64,
) -> OptionBExprAst {
    build_sw_stmt_ast_inner(p, e, a, a, l, s, None)
}
pub fn build_store_world_linked_pcc_sound_stmt_ast(
    p: &str,
    e: &str,
    ca: &str,
    a: &str,
    l: ArtifactByteListLayout,
    s: u64,
    g: &ValidatedLinkedGraph,
) -> OptionBExprAst {
    build_sw_stmt_ast_inner(p, e, ca, a, l, s, Some(g))
}
fn linked_table_asts(g: Option<&ValidatedLinkedGraph>) -> (OptionBExprAst, OptionBExprAst, bool) {
    let direct = g.map_or(&[][..], ValidatedLinkedGraph::direct_callees);
    (
        list_ast(
            &q(CL, "LinkedCallee"),
            direct
                .iter()
                .map(|lc| c(lc.lean_linked_callee_ident()))
                .collect(),
        ),
        list_ast(
            &q(CL, "LinkEntry"),
            direct
                .iter()
                .map(|lc| {
                    app(
                        q(CL, "LinkedCallee.toLinkEntry"),
                        vec![c(lc.lean_linked_callee_ident())],
                    )
                })
                .collect(),
        ),
        !direct.is_empty(),
    )
}
fn build_sw_stmt_ast_inner(
    prog_def: &str,
    entry_pre_def: &str,
    caller_def: &str,
    artifact_def: &str,
    layout: ArtifactByteListLayout,
    max_stack_bytes: u64,
    linked_graph: Option<&ValidatedLinkedGraph>,
) -> OptionBExprAst {
    let ((callees, links, is_linked), init_f, post_f) = (
        linked_table_asts(linked_graph),
        |f, k| pf("X86_64MemSem.MemAbiInitState", f, k),
        |f, k| pf("X86_64CallLinkSem.CallLinkState", f, k),
    );
    let (d, init_d, chunks_of) = (
        u64::from(is_linked),
        11u64 + u64::from(is_linked),
        |def: &str| {
            if layout.is_chunked() {
                c(def)
            } else {
                list_ast(&app(c("List"), vec![c("UInt8")]), vec![c(def)])
            }
        },
    );
    let (art_expr, validator_conj) = (
        if layout.is_chunked() {
            app(c("List.flatten"), vec![c("UInt8"), c(artifact_def)])
        } else {
            c(artifact_def)
        },
        eq_ast(
            c("Bool"),
            app(
                q(SW, "validateStoreWorldLinked"),
                vec![
                    c(prog_def),
                    callees.clone(),
                    chunks_of(caller_def),
                    chunks_of(artifact_def),
                ],
            ),
            c("Bool.true"),
        ),
    );
    let mut exec_args = vec![art_expr, callees, bv(2 + d), bv(1 + d)];
    if is_linked {
        exec_args.push(bv(1));
    }
    exec_args.extend([
        app(
            q(CL, "initCallLinkState"),
            vec![bv(init_d), bv(10 + d), bv(9 + d), bv(8 + d)],
        ),
        bv(0),
    ]);
    let mut body = vec![
        app(
            q(
                SW,
                if is_linked {
                    "ExecStoreWorldLinkedWithRes"
                } else {
                    "ExecStoreWorldLinked"
                },
            ),
            exec_args,
        ),
        le_nat(
            bv(1 + d),
            app(
                q(SW, "swStepBound"),
                vec![c(prog_def), links.clone(), bv(init_d)],
            ),
        ),
    ];
    if is_linked {
        body.push(le_nat(
            bv(1),
            app(
                q(SW, "swInclusiveStepBound"),
                vec![c(prog_def), links.clone(), bv(init_d)],
            ),
        ));
    }
    body.extend(
        [
            eq_ast(c("Bool"), post_f("halted", 0), c("Bool.true")),
            eq_ast(
                bv64_ty(),
                post_f("rax", 0),
                app(
                    c("Prod.fst"),
                    vec![bv64_ty(), c("NobleMemSem.Mem"), bv(3 + d)],
                ),
            ),
            forall_e(
                bv64_ty(),
                eq_ast(
                    c("UInt8"),
                    app(post_f("mem", 1), vec![bv(0)]),
                    app(
                        app(
                            c("Prod.snd"),
                            vec![bv64_ty(), c("NobleMemSem.Mem"), bv(4 + d)],
                        ),
                        vec![bv(0)],
                    ),
                ),
            ),
            app(
                c("NobleMemSem.memFramePreserved"),
                vec![init_f("mem0", init_d), post_f("mem", 0), bv(10 + d)],
            ),
        ]
        .into_iter()
        .chain(
            [
                ("rbx", "rbx0"),
                ("rbp", "rbp0"),
                ("r12", "r12_0"),
                ("r13", "r13_0"),
                ("r14", "r14_0"),
                ("r15", "r15_0"),
            ]
            .map(|(pr, ir)| eq_ast(bv64_ty(), post_f(pr, 0), init_f(ir, init_d))),
        )
        .chain([
            eq_ast(
                bv64_ty(),
                post_f("rsp", 0),
                app(
                    c("HAdd.hAdd"),
                    vec![
                        bv64_ty(),
                        bv64_ty(),
                        bv64_ty(),
                        app(
                            c("instHAdd"),
                            vec![bv64_ty(), app(c("BitVec.instAdd"), vec![nat_lit("64")])],
                        ),
                        init_f("rsp0", init_d),
                        app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_lit("8")]),
                    ],
                ),
            ),
            eq_ast(bv64_ty(), post_f("retPc", 0), init_f("retAddr", init_d)),
            le_nat(post_f("maxStackUsed", 0), n64(max_stack_bytes)),
        ]),
    );
    let exists_post = exists_e(q(CL, "CallLinkState"), and_chain(body));
    let let_spec = OptionBExprAst::LetE {
        ty: Box::new(app(c("Prod"), vec![bv64_ty(), c("NobleMemSem.Mem")])),
        val: Box::new(app(
            q(SW, "evalStoreWorldProg"),
            vec![
                c(prog_def),
                links,
                init_f("rdi", 7),
                init_f("rsi", 7),
                init_f("rdx", 7),
                init_f("rcx", 7),
                init_f("mem0", 7),
            ],
        )),
        body: Box::new(forall_e(
            forall_e(c("Nat"), q(CL, "CallerSavedHavoc")),
            exists_e(
                c("Nat"),
                if is_linked {
                    exists_e(c("Nat"), exists_post)
                } else {
                    exists_post
                },
            ),
        )),
    };
    app(
        c("And"),
        vec![
            validator_conj,
            [
                c("X86_64MemSem.MemAbiInitState"),
                app(c("List"), vec![c("NobleMemSem.MemRange")]),
                c("Nat"),
                c("NobleMemSem.Mem"),
                rsp_mod16_eq_8(init_f("rsp0", 3)),
                le_nat(n64(max_stack_bytes), bv(2)),
                app(
                    q(CL, "StackMemDisjoint"),
                    vec![init_f("rsp0", 5), bv(3), init_f("readable", 5), bv(4)],
                ),
                app(q(SW, "SWEntryPreSat"), vec![c(entry_pre_def), bv(6), bv(5)]),
            ]
            .into_iter()
            .rev()
            .fold(let_spec, |acc, ty| forall_e(ty, acc)),
        ],
    )
}
pub fn build_regalloc_linked_stmt_ast(
    _p: &str,
    _pl: &str,
    _a: &str,
    _l: ArtifactByteListLayout,
) -> Result<OptionBExprAst, ReleaseDenial> {
    Err(map_stmt_core_err(
        validate_option_b_theorem_shape(CoreOptionBTheoremShape::RegAllocLinked)
            .err()
            .unwrap_or(OptBStmtCoreError::RegAllocLinkedQuarantined),
    ))
}
fn map_stmt_core_err(err: OptBStmtCoreError) -> ReleaseDenial {
    use OptBStmtCoreError as E;
    dn(
        match err {
            E::LinkedCompanionForbidden => "E_OPTB_LINKED_COMPANION_FORBIDDEN",
            E::LinkedContractMismatch => "E_LINKED_CONTRACT_MISMATCH",
            E::LinkedCalleeSubstitution => "E_LINKED_CALLEE_SUBSTITUTION",
            E::LinkedStackBudgetExceeded => "E_LINKED_STACK_BUDGET_EXCEEDED",
            E::RegAllocLinkedQuarantined => E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
            E::InvalidIdentifier
            | E::MissingArtifactByteDef
            | E::ForbiddenAxiom
            | E::MissingAxiomPin
            | E::MissingRequiredBaseDecl
            | E::PinnedDigestMismatch
            | E::UnpinnedProtectedNamespaceDecl
            | E::DagEdgeSliceMismatch
            | E::DagRankBufTooShort
            | E::DagNodeOutOfBounds
            | E::DagCycleDetected
            | E::DagDepthExceeded
            | E::AxiomSliceMismatch
            | E::ResidualAssumptionsEmpty
            | E::ResidualAssumptionUnknown => "E_OPTB_INVALID_IDENTIFIER",
        },
        format!("Option B statement binding denied: {err:?}"),
    )
}
fn universal_result_eq(prog: &str, rhs: OptionBExprAst, links: OptionBExprAst) -> OptionBExprAst {
    let apply = |f| app(f, (0..5).rev().map(bv).collect());
    (0..4).fold(
        forall_e(
            c("NobleMemSem.Mem"),
            eq_ast(
                app(c("Prod"), vec![bv64_ty(), c("NobleMemSem.Mem")]),
                apply(app(q(SW, "evalStoreWorldProg"), vec![c(prog), links])),
                apply(rhs),
            ),
        ),
        |b, _| forall_e(bv64_ty(), b),
    )
}
pub fn build_store_world_prog_eq_companion_ast(
    prog_def: &str,
    parsed: &StoreWorldSsaProgram,
) -> Result<OptionBExprAst, ReleaseDenial> {
    let (p, nil) = (
        store_world_prog_to_optb_ast(parsed)?,
        app(c("List.nil"), vec![q(CL, "LinkEntry")]),
    );
    Ok(app(
        c("And"),
        vec![
            universal_result_eq(
                prog_def,
                app(q(SW, "evalStoreWorldProg"), vec![p.clone(), nil.clone()]),
                nil.clone(),
            ),
            forall_e(
                c("X86_64MemSem.MemAbiInitState"),
                eq_ast(
                    c("Nat"),
                    app(q(SW, "swStepBound"), vec![c(prog_def), nil.clone(), bv(0)]),
                    app(q(SW, "swStepBound"), vec![p, nil, bv(0)]),
                ),
            ),
        ],
    ))
}
pub fn build_store_world_nonvacuous_companion_ast(
    entry_pre_def: &str,
    max_stack_bytes: u64,
) -> OptionBExprAst {
    let init_f = |f, k| pf("X86_64MemSem.MemAbiInitState", f, k);
    exists_e(
        c("X86_64MemSem.MemAbiInitState"),
        exists_e(
            app(c("List"), vec![c("NobleMemSem.MemRange")]),
            and_chain(vec![
                rsp_mod16_eq_8(init_f("rsp0", 1)),
                app(
                    q(CL, "StackMemDisjoint"),
                    vec![
                        init_f("rsp0", 1),
                        n64(max_stack_bytes),
                        init_f("readable", 1),
                        bv(0),
                    ],
                ),
                app(q(SW, "SWEntryPreSat"), vec![c(entry_pre_def), bv(1), bv(0)]),
            ]),
        ),
    )
}
pub fn build_consumer_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
) -> Result<ConsumerBuiltObligation, ReleaseDenial> {
    build_consumer_obligation_inner(spec, None)
}
pub fn build_consumer_linked_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
    caller_def: &str,
    linked_graph: &ValidatedLinkedGraph,
) -> Result<ConsumerBuiltObligation, ReleaseDenial> {
    build_consumer_obligation_inner(spec, Some((caller_def, linked_graph)))
}
fn builtin_linked_callee_ast(
    lc: &ResolvedLinkedCallee,
    bytes_def: &str,
) -> Result<(OptionBExprAst, Option<(String, OptionBExprAst)>), ReleaseDenial> {
    let (h, std_cl) = (
        OptionBExprAst::StrVal(hex32(&lc.placed_bytes_blake3())),
        |ct, ex, pk, snd, h: &OptionBExprAst| {
            (
                q(CL, ct),
                q(CL, ex),
                q(CL, pk),
                app(q(CL, snd), vec![h.clone()]),
                None,
            )
        },
    );
    let (contract, exec, peak, sound, companion) = match lc.kind() {
        BuiltinCalleeKind::Fnv1aHashU8 => std_cl(
            "fnv1aHashU8Contract",
            "execFnv1aCallee",
            "execFnv1aPeakStack",
            "fnv1a_hash_u8_callee_sound",
            &h,
        ),
        BuiltinCalleeKind::Rfc1071CksumU8 => std_cl(
            "rfc1071CksumU8Contract",
            "execCksumCallee",
            "execCksumPeakStack",
            "rfc1071_cksum_u8_callee_sound",
            &h,
        ),
        BuiltinCalleeKind::BytesEqAvx512 => std_cl(
            "bytesEqAvx512Contract",
            "execBytesEqCallee",
            "execBytesEqPeakStack",
            "bytes_eq_avx512_callee_sound",
            &h,
        ),
        BuiltinCalleeKind::RespIndexLfAvx512 => std_cl(
            "respIndexLfAvx512Contract",
            "execRespIndexCallee",
            "execRespIndexPeakStack",
            "resp_index_lf_avx512_callee_sound",
            &h,
        ),
        BuiltinCalleeKind::RespCtrlScanAvx2 => {
            let (ns, sd) = (
                "X86_64ContractSwapSem",
                format!("{}.sound", lc.lean_linked_callee_ident()),
            );
            (
                q(ns, "byteClassScannerContract"),
                q(ns, "execK1Avx2Callee"),
                q(ns, "execK1Avx2PeakStack"),
                c(&sd),
                Some((
                    sd,
                    app(
                        q(CL, "CalleeSound"),
                        vec![
                            q(ns, "execK1Avx2Callee"),
                            c(bytes_def),
                            app(q(ns, "byteClassScannerContract"), vec![h.clone()]),
                        ],
                    ),
                )),
            )
        }
        BuiltinCalleeKind::MemEqU8 => {
            return Err(dn(
                E_OPTB_UNSUPPORTED_CALLEE_KIND,
                "MemEqU8 unsupported in Option B",
            ))
        }
        BuiltinCalleeKind::StoreWorldCallee => {
            return Err(dn(
                E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED,
                format!(
                    "StoreWorldCallee `{}` requires child AST",
                    lc.lean_linked_callee_ident()
                ),
            ))
        }
    };
    Ok((
        app(
            q(CL, "LinkedCallee.mk"),
            vec![
                n64(lc.target_offset()),
                app(contract, vec![h]),
                c(bytes_def),
                exec,
                peak,
                sound,
            ],
        ),
        companion,
    ))
}
fn build_consumer_obligation_inner(
    spec: &ConsumerStoreWorldSpec<'_>,
    linked: Option<(&str, &ValidatedLinkedGraph)>,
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
    let (candidate_ssa_blake3, (core_mode, comp_ne)) = (
        decode_hex_32(parsed_ssa.ssa_blake3(), "candidate_ssa_blake3")?,
        match prog_binding_mode {
            OptionBProgBindingMode::DirectExactDef => (CoreProgBindingMode::DirectExactDef, false),
            OptionBProgBindingMode::CompanionProgEq { theorem_name: t } => {
                (CoreProgBindingMode::CompanionProgEq, !t.trim().is_empty())
            }
        },
    );
    let verdict = validate_consumer_statement_binding(&CoreStatementBindingInput {
        theorem_name_nonempty: !theorem_name.trim().is_empty(),
        artifact_def_name_nonempty: !artifact_def_name.trim().is_empty(),
        prog_def_name_nonempty: !prog_def_name.trim().is_empty(),
        entry_pre_def_name_nonempty: !entry_pre_def_name.trim().is_empty(),
        nonvacuous_theorem_name_nonempty: !nonvacuous_theorem_name.trim().is_empty(),
        prog_binding_mode: core_mode,
        companion_theorem_name_nonempty: comp_ne,
        is_linked: linked.is_some(),
        caller_def_name_nonempty: linked.is_some_and(|(cd, _)| !cd.trim().is_empty()),
        caller_equals_artifact_def: linked.is_some_and(|(cd, _)| cd == artifact_def_name),
        direct_callees_empty: linked.is_none_or(|(_, g)| g.direct_callees().is_empty()),
        caller_ssa_matches: linked
            .is_none_or(|(_, g)| g.caller_ssa_blake3() == candidate_ssa_blake3),
        linked_image_matches: linked.is_none_or(|(_, g)| {
            g.linked_image_blake3() == artifact_blake3 && g.linked_image_len() == artifact_len
        }),
        caller_code_matches_artifact: linked.is_none_or(|(_, g)| {
            g.caller_code_blake3() == artifact_blake3 && g.caller_code_len() == artifact_len
        }),
        composed_stack_bytes: linked.map_or(0, |(_, g)| g.composed_stack_bytes()),
        max_stack_bytes,
        has_behavioral_spec: behavioral_spec.is_some(),
    })
    .map_err(map_stmt_core_err)?;
    let mut defs = vec![
        exp_def(
            artifact_def_name,
            OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: artifact_layout.is_chunked(),
                expected_blake3: artifact_blake3,
                expected_len: artifact_len,
            },
        ),
        exp_def(
            entry_pre_def_name,
            OptionBExpectedDefValue::ExactDefValueAst(store_world_entry_pre_to_optb_ast(
                parsed_ssa.entry_pre(),
            )?),
        ),
        match prog_binding_mode {
            OptionBProgBindingMode::DirectExactDef => exp_def(
                prog_def_name,
                OptionBExpectedDefValue::ExactDefValueAst(store_world_prog_to_optb_ast(
                    parsed_ssa,
                )?),
            ),
            OptionBProgBindingMode::CompanionProgEq {
                theorem_name: eq_thm,
            } => exp_def(
                eq_thm.clone(),
                OptionBExpectedDefValue::CompanionTheoremAst(
                    build_store_world_prog_eq_companion_ast(prog_def_name, parsed_ssa)?,
                ),
            ),
        },
        exp_def(
            nonvacuous_theorem_name,
            OptionBExpectedDefValue::CompanionTheoremAst(
                build_store_world_nonvacuous_companion_ast(entry_pre_def_name, max_stack_bytes),
            ),
        ),
    ];
    let translation = if let Some((caller_def, graph)) = linked {
        if verdict.requires_caller_def {
            defs.push(exp_def(
                caller_def,
                OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: artifact_layout.is_chunked(),
                    expected_blake3: graph.caller_code_blake3(),
                    expected_len: graph.caller_code_len(),
                },
            ));
        }
        for lc in graph.direct_callees() {
            let bdef = format!("{}.bytes", lc.lean_linked_callee_ident());
            defs.push(exp_def(
                bdef.clone(),
                OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false,
                    expected_blake3: lc.placed_bytes_blake3(),
                    expected_len: lc.placed_bytes().len(),
                },
            ));
            let (callee_ast, companion) = builtin_linked_callee_ast(lc, &bdef)?;
            if let Some((sn, sty)) = companion {
                defs.push(exp_def(
                    sn,
                    OptionBExpectedDefValue::CompanionTheoremAst(sty),
                ));
            }
            defs.push(exp_def(
                lc.lean_linked_callee_ident(),
                OptionBExpectedDefValue::ExactDefValueAst(callee_ast),
            ));
        }
        build_store_world_linked_pcc_sound_stmt_ast(
            prog_def_name,
            entry_pre_def_name,
            caller_def,
            artifact_def_name,
            artifact_layout,
            max_stack_bytes,
            graph,
        )
    } else {
        build_store_world_pcc_sound_stmt_ast(
            prog_def_name,
            entry_pre_def_name,
            artifact_def_name,
            artifact_layout,
            max_stack_bytes,
        )
    };
    let (expected_theorem_ast, depth) = match behavioral_spec {
        None => (translation, VerificationDepth::CompilationVerified),
        Some(pin) => {
            let (name, (_, links, _)) = (
                pin.definition_name(),
                linked_table_asts(linked.map(|(_, g)| g)),
            );
            defs.push(exp_def(
                name.clone(),
                OptionBExpectedDefValue::BehavioralSpecAstDigest {
                    expected_ast_blake3: pin.expected_ast_blake3,
                },
            ));
            (
                app(
                    c("And"),
                    vec![
                        translation,
                        universal_result_eq(prog_def_name, c(&name), links),
                    ],
                ),
                VerificationDepth::SpecVerified,
            )
        }
    };
    Ok(ConsumerBuiltObligation {
        binding: OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: theorem_name.into(),
            expected_defs: defs,
        },
        expected_theorem_ast,
        depth,
        max_stack_bytes,
    })
}
