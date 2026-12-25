use super::{
    check::decode_hex_32,
    custody::ReleaseDenial,
    dn, hex32,
    option_b_sandbox::{
        OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst as Ast,
        OptionBStatementAuthority, OptionBTargetBinding,
    },
    receipt::VerificationDepth,
    RRes,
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
const INIT_S: &str = "X86_64MemSem.MemAbiInitState";
const MEM: &str = "NobleMemSem.Mem";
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
    expected_theorem_ast: Ast,
    depth: VerificationDepth,
    pub(super) max_stack_bytes: u64,
}
impl ConsumerBuiltObligation {
    getters!(ref binding: OptionBTargetBinding; ref expected_theorem_ast: Ast;);
    pub const fn authority(&self) -> OptionBStatementAuthority {
        OptionBStatementAuthority::ConsumerGenerated
    }
    pub(super) const fn depth(&self) -> VerificationDepth {
        self.depth
    }
}
macro_rules! app {
    ($h:expr $(, $a:expr)* $(,)?) => {
        Ast::app_chain($h, vec![$($a),*])
    };
}
fn c(n: &str) -> Ast {
    Ast::Const(n.into())
}
fn q(ns: &str, s: &str) -> Ast {
    c(&format!("{ns}.{s}"))
}
fn sw(s: &str) -> Ast {
    q(SW, s)
}
fn cl(s: &str) -> Ast {
    q(CL, s)
}
fn bv(i: u64) -> Ast {
    Ast::BVar(i)
}
fn bv64_ty() -> Ast {
    app!(c("BitVec"), nat_lit("64"))
}
fn bool_c(b: bool) -> Ast {
    c(if b { "Bool.true" } else { "Bool.false" })
}
fn pf(pfx: &str, f: &str, d: u64) -> Ast {
    app!(q(pfx, f), bv(d))
}
fn exp_def(name: impl Into<String>, expected: OptionBExpectedDefValue) -> OptionBExpectedDef {
    OptionBExpectedDef {
        name: name.into(),
        expected,
    }
}
fn byte_def(
    name: impl Into<String>,
    is_chunked_list: bool,
    expected_blake3: [u8; 32],
    expected_len: usize,
) -> OptionBExpectedDef {
    exp_def(
        name,
        OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list,
            expected_blake3,
            expected_len,
        },
    )
}
fn nat_lit(d: &str) -> Ast {
    let v = Ast::NatVal(d.into());
    app!(
        c("OfNat.ofNat"),
        c("Nat"),
        v.clone(),
        app!(c("instOfNatNat"), v)
    )
}
fn nu(v: usize) -> Ast {
    nat_lit(&v.to_string())
}
fn n64(v: u64) -> Ast {
    nat_lit(&v.to_string())
}
fn list_ast(ty: &Ast, xs: impl IntoIterator<Item = Ast>) -> Ast {
    let mut v: Vec<_> = xs.into_iter().collect();
    v.reverse();
    v.into_iter()
        .fold(app!(c("List.nil"), ty.clone()), |acc, e| {
            app!(c("List.cons"), ty.clone(), e, acc)
        })
}
fn forall_e(ty: Ast, body: Ast) -> Ast {
    Ast::ForallE {
        ty: Box::new(ty),
        body: Box::new(body),
    }
}
fn exists_e(ty: Ast, body: Ast) -> Ast {
    app!(
        c("Exists"),
        ty.clone(),
        Ast::Lam {
            ty: Box::new(ty),
            body: Box::new(body),
        }
    )
}
fn eq_ast(ty: Ast, l: Ast, r: Ast) -> Ast {
    app!(c("Eq"), ty, l, r)
}
fn le_nat(l: Ast, r: Ast) -> Ast {
    app!(c("LE.le"), c("Nat"), c("instLENat"), l, r)
}
fn and_chain(xs: Vec<Ast>) -> Ast {
    let mut it = xs.into_iter().rev();
    it.next().map_or_else(
        || c("True"),
        |f| it.fold(f, |acc, i| app!(c("And"), i, acc)),
    )
}
fn rsp_mod16_eq_8(rsp: Ast) -> Ast {
    eq_ast(
        c("Nat"),
        app!(
            c("HMod.hMod"),
            c("Nat"),
            c("Nat"),
            c("Nat"),
            app!(c("instHMod"), c("Nat"), c("Nat.instMod")),
            app!(c("BitVec.toNat"), nat_lit("64"), rsp),
            nat_lit("16")
        ),
        nat_lit("8"),
    )
}
fn binop_tag(op: ScalarBinOp) -> &'static str {
    use ScalarBinOp as O;
    match op {
        O::Add => "add",
        O::Sub => "sub",
        O::Mul => "mul",
        O::Band => "band",
        O::Bor => "bor",
        O::Bxor => "bxor",
        O::Shl => "shl",
        O::Shr => "shr",
        O::Eq => "eq",
        O::Ne => "ne",
        O::Ult => "ult",
        O::Ule => "ule",
        O::Slt => "slt",
        O::Sle => "sle",
    }
}
fn width_tag(u8_tag: bool, u16_tag: bool, u32_tag: bool) -> &'static str {
    if u8_tag {
        "u8"
    } else if u16_tag {
        "u16"
    } else if u32_tag {
        "u32"
    } else {
        "u64"
    }
}
pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> RRes<Ast> {
    let mk = |ctor: &str, a: Vec<Ast>| Ast::app_chain(sw(&format!("StoreWorldStmt.{ctor}")), a);
    let rc_a = |r| {
        sw(match r {
            MemRegionClass::Ram => "MemRegionClass.ram",
            MemRegionClass::MmioVolatile => "MemRegionClass.mmioVolatile",
        })
    };
    let ld = |k, rc, w, d, b, i| {
        let wt = width_tag(
            matches!(w, LoadWidth::U8),
            matches!(w, LoadWidth::U16),
            matches!(w, LoadWidth::U32),
        );
        mk(
            k,
            vec![
                rc_a(rc),
                cl(&format!("LoadWidth.{wt}")),
                nu(d),
                nu(b),
                nu(i),
            ],
        )
    };
    let st = |k, rc, w, b, i, v| {
        let wt = width_tag(
            matches!(w, StoreWidth::U8),
            matches!(w, StoreWidth::U16),
            matches!(w, StoreWidth::U32),
        );
        mk(
            k,
            vec![
                rc_a(rc),
                sw(&format!("StoreWidth.{wt}")),
                nu(b),
                nu(i),
                nu(v),
            ],
        )
    };
    let call = |k, dst, idx, h: &str, args: &[usize]| {
        mk(
            k,
            vec![
                nu(dst),
                nu(idx),
                Ast::StrVal(h.into()),
                list_ast(&c("Nat"), args.iter().copied().map(nu)),
            ],
        )
    };
    use StoreWorldStmt as S;
    Ok(match stmt {
        S::Nop => sw("StoreWorldStmt.nop"),
        S::Copy { dst, src } => mk("copy", vec![nu(*dst), nu(*src)]),
        S::SetConst { dst, imm } => mk(
            "setConst",
            vec![nu(*dst), app!(c("BitVec.ofNat"), nat_lit("64"), n64(*imm))],
        ),
        S::BinOp { op, dst, lhs, rhs } => mk(
            "binOp",
            vec![
                cl(&format!("ScalarBinOp.{}", binop_tag(*op))),
                nu(*dst),
                nu(*lhs),
                nu(*rhs),
            ],
        ),
        S::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => ld("load", *rc, *width, *dst, *base, *idx),
        S::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => ld("loadBE", *rc, *width, *dst, *base, *idx),
        S::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => st("store", *rc, *width, *base, *idx, *val),
        S::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => st("storeBE", *rc, *width, *base, *idx, *val),
        S::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => call("call", *dst, *callee_idx, callee_hash.as_str(), args),
        S::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => call("callSW", *dst, *callee_idx, callee_hash.as_str(), args),
        S::IfNz {
            cond,
            then_body,
            else_body,
        } => mk(
            "ifNz",
            vec![
                nu(*cond),
                store_world_stmt_to_optb_ast(then_body)?,
                store_world_stmt_to_optb_ast(else_body)?,
            ],
        ),
        S::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => mk(
            "forLoop",
            vec![
                nu(*count_slot),
                nu(*iter_slot),
                store_world_stmt_to_optb_ast(body)?,
            ],
        ),
        S::Pair(s1, s2) => mk(
            "pair",
            vec![
                store_world_stmt_to_optb_ast(s1)?,
                store_world_stmt_to_optb_ast(s2)?,
            ],
        ),
        S::BreakIf { cond_slot } => {
            return Err(dn(
                "E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW",
                format!(
                    "BreakIf (cond_slot={cond_slot}) requires NobleBoundedBreakSem.SWBreakStmt"
                ),
            ))
        }
    })
}
pub fn store_world_prog_to_optb_ast(prog: &StoreWorldSsaProgram) -> RRes<Ast> {
    Ok(app!(
        sw("StoreWorldProg.mk"),
        nu(prog.num_slots()),
        nu(prog.frame_bytes()),
        store_world_stmt_to_optb_ast(prog.body())?,
        nu(prog.ret_slot()),
        bool_c(prog.entry_pre().has_world_token)
    ))
}
pub fn store_world_entry_pre_to_optb_ast(pre: &StoreWorldEntryPre) -> RRes<Ast> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    let nat = c("Nat");
    let pair_ty = app!(c("Prod"), nat.clone(), nat.clone());
    let triple_ty = app!(c("Prod"), nat.clone(), pair_ty.clone());
    let opt_none = app!(c("Option.none"), nat.clone());
    let mk_pair = |a, b| app!(c("Prod.mk"), nat.clone(), nat.clone(), a, b);
    let mk_triple = |a, b, d| app!(c("Prod.mk"), nat.clone(), pair_ty.clone(), a, mk_pair(b, d));
    let wt_elems = writable_tables
        .iter()
        .map(|t| {
            let WritableTableExtent {
                ptr_arg,
                cap_arg,
                elem_stride: _,
                max_cap,
            } = *t;
            let sh = t.stride_shift().map_err(|e| {
                dn(
                    "E_OPTB_INVALID_ENTRY_PRE",
                    format!("bad writable table stride: {e}"),
                )
            })?;
            Ok(app!(
                cl("TableExtentSpec.mk"),
                nu(ptr_arg),
                nu(cap_arg),
                nu(sh),
                n64(max_cap),
                opt_none.clone(),
                opt_none.clone()
            ))
        })
        .collect::<RRes<Vec<_>>>()?;
    Ok(app!(
        sw("StoreWorldEntryPre.mk"),
        list_ast(
            &pair_ty,
            readable_const.iter().map(|&(a, b)| mk_pair(nu(a), n64(b)))
        ),
        list_ast(
            &pair_ty,
            writable_const.iter().map(|&(a, b)| mk_pair(nu(a), n64(b)))
        ),
        list_ast(
            &triple_ty,
            readable_slices
                .iter()
                .map(|&(a, b, d)| mk_triple(nu(a), nu(b), n64(d)))
        ),
        list_ast(&cl("TableExtentSpec"), wt_elems),
        list_ast(
            &triple_ty,
            arg_bounds
                .iter()
                .map(|&(a, lo, hi)| mk_triple(nu(a), n64(lo), n64(hi)))
        ),
        bool_c(*has_world_token)
    ))
}
pub fn build_store_world_pcc_sound_stmt_ast(
    p: &str,
    e: &str,
    a: &str,
    l: ArtifactByteListLayout,
    s: u64,
) -> Ast {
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
) -> Ast {
    build_sw_stmt_ast_inner(p, e, ca, a, l, s, Some(g))
}
fn linked_table_asts(g: Option<&ValidatedLinkedGraph>) -> (Ast, Ast, bool) {
    let d = g.map_or(&[][..], ValidatedLinkedGraph::direct_callees);
    (
        list_ast(
            &cl("LinkedCallee"),
            d.iter().map(|lc| c(lc.lean_linked_callee_ident())),
        ),
        list_ast(
            &cl("LinkEntry"),
            d.iter().map(|lc| {
                app!(
                    cl("LinkedCallee.toLinkEntry"),
                    c(lc.lean_linked_callee_ident())
                )
            }),
        ),
        !d.is_empty(),
    )
}
fn chunks_ast(def: &str, chunked: bool) -> Ast {
    if chunked {
        c(def)
    } else {
        list_ast(&app!(c("List"), c("UInt8")), [c(def)])
    }
}
fn build_sw_stmt_ast_inner(
    prog_def: &str,
    entry_pre_def: &str,
    caller_def: &str,
    artifact_def: &str,
    layout: ArtifactByteListLayout,
    max_stack_bytes: u64,
    linked_graph: Option<&ValidatedLinkedGraph>,
) -> Ast {
    let (callees, links, is_linked) = linked_table_asts(linked_graph);
    let (b64, nat, mem) = (bv64_ty(), c("Nat"), c(MEM));
    let init_f = |f, k| pf(INIT_S, f, k);
    let post_f = |f, k| pf("X86_64CallLinkSem.CallLinkState", f, k);
    let (d, init_d, ch) = (
        u64::from(is_linked),
        11u64 + u64::from(is_linked),
        layout.is_chunked(),
    );
    let art_expr = if ch {
        app!(c("List.flatten"), c("UInt8"), c(artifact_def))
    } else {
        c(artifact_def)
    };
    let validator_conj = eq_ast(
        c("Bool"),
        app!(
            sw("validateStoreWorldLinked"),
            c(prog_def),
            callees.clone(),
            chunks_ast(caller_def, ch),
            chunks_ast(artifact_def, ch)
        ),
        c("Bool.true"),
    );
    let mut exec_args = vec![art_expr, callees, bv(2 + d), bv(1 + d)];
    if is_linked {
        exec_args.push(bv(1));
    }
    exec_args.extend([
        app!(
            cl("initCallLinkState"),
            bv(init_d),
            bv(10 + d),
            bv(9 + d),
            bv(8 + d)
        ),
        bv(0),
    ]);
    let mut body = vec![
        Ast::app_chain(
            sw(if is_linked {
                "ExecStoreWorldLinkedWithRes"
            } else {
                "ExecStoreWorldLinked"
            }),
            exec_args,
        ),
        le_nat(
            bv(1 + d),
            app!(sw("swStepBound"), c(prog_def), links.clone(), bv(init_d)),
        ),
    ];
    if is_linked {
        body.push(le_nat(
            bv(1),
            app!(
                sw("swInclusiveStepBound"),
                c(prog_def),
                links.clone(),
                bv(init_d)
            ),
        ));
    }
    body.extend(
        [
            eq_ast(c("Bool"), post_f("halted", 0), c("Bool.true")),
            eq_ast(
                b64.clone(),
                post_f("rax", 0),
                app!(c("Prod.fst"), b64.clone(), mem.clone(), bv(3 + d)),
            ),
            forall_e(
                b64.clone(),
                eq_ast(
                    c("UInt8"),
                    app!(post_f("mem", 1), bv(0)),
                    app!(
                        app!(c("Prod.snd"), b64.clone(), mem.clone(), bv(4 + d)),
                        bv(0)
                    ),
                ),
            ),
            app!(
                c("NobleMemSem.memFramePreserved"),
                init_f("mem0", init_d),
                post_f("mem", 0),
                bv(10 + d)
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
            .map(|(pr, ir)| eq_ast(b64.clone(), post_f(pr, 0), init_f(ir, init_d))),
        )
        .chain([
            eq_ast(
                b64.clone(),
                post_f("rsp", 0),
                app!(
                    c("HAdd.hAdd"),
                    b64.clone(),
                    b64.clone(),
                    b64.clone(),
                    app!(
                        c("instHAdd"),
                        b64.clone(),
                        app!(c("BitVec.instAdd"), nat_lit("64"))
                    ),
                    init_f("rsp0", init_d),
                    app!(c("BitVec.ofNat"), nat_lit("64"), nat_lit("8"))
                ),
            ),
            eq_ast(b64.clone(), post_f("retPc", 0), init_f("retAddr", init_d)),
            le_nat(post_f("maxStackUsed", 0), n64(max_stack_bytes)),
        ]),
    );
    let exists_post = exists_e(cl("CallLinkState"), and_chain(body));
    let let_spec = Ast::LetE {
        ty: Box::new(app!(c("Prod"), b64, mem.clone())),
        val: Box::new(app!(
            sw("evalStoreWorldProg"),
            c(prog_def),
            links,
            init_f("rdi", 7),
            init_f("rsi", 7),
            init_f("rdx", 7),
            init_f("rcx", 7),
            init_f("mem0", 7)
        )),
        body: Box::new(forall_e(
            forall_e(nat.clone(), cl("CallerSavedHavoc")),
            exists_e(
                nat.clone(),
                if is_linked {
                    exists_e(nat.clone(), exists_post)
                } else {
                    exists_post
                },
            ),
        )),
    };
    app!(
        c("And"),
        validator_conj,
        [
            c(INIT_S),
            app!(c("List"), c("NobleMemSem.MemRange")),
            nat,
            mem,
            rsp_mod16_eq_8(init_f("rsp0", 3)),
            le_nat(n64(max_stack_bytes), bv(2)),
            app!(
                cl("StackMemDisjoint"),
                init_f("rsp0", 5),
                bv(3),
                init_f("readable", 5),
                bv(4)
            ),
            app!(sw("SWEntryPreSat"), c(entry_pre_def), bv(6), bv(5)),
        ]
        .into_iter()
        .rev()
        .fold(let_spec, |acc, ty| forall_e(ty, acc))
    )
}
pub fn build_regalloc_linked_stmt_ast(
    _p: &str,
    _pl: &str,
    _a: &str,
    _l: ArtifactByteListLayout,
) -> RRes<Ast> {
    Err(map_stmt_core_err(
        validate_option_b_theorem_shape(CoreOptionBTheoremShape::RegAllocLinked)
            .err()
            .unwrap_or(OptBStmtCoreError::RegAllocLinkedQuarantined),
    ))
}
fn map_stmt_core_err(err: OptBStmtCoreError) -> ReleaseDenial {
    use OptBStmtCoreError::*;
    let code = match err {
        LinkedCompanionForbidden => "E_OPTB_LINKED_COMPANION_FORBIDDEN",
        LinkedContractMismatch => "E_LINKED_CONTRACT_MISMATCH",
        LinkedCalleeSubstitution => "E_LINKED_CALLEE_SUBSTITUTION",
        LinkedStackBudgetExceeded => "E_LINKED_STACK_BUDGET_EXCEEDED",
        RegAllocLinkedQuarantined => E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
        InvalidIdentifier
        | MissingArtifactByteDef
        | ForbiddenAxiom
        | MissingAxiomPin
        | MissingRequiredBaseDecl
        | PinnedDigestMismatch
        | UnpinnedProtectedNamespaceDecl
        | DagEdgeSliceMismatch
        | DagRankBufTooShort
        | DagNodeOutOfBounds
        | DagCycleDetected
        | DagDepthExceeded
        | AxiomSliceMismatch
        | ResidualAssumptionsEmpty
        | ResidualAssumptionUnknown => "E_OPTB_INVALID_IDENTIFIER",
    };
    dn(code, format!("Option B statement binding denied: {err:?}"))
}
fn universal_result_eq(prog: &str, rhs: Ast, links: Ast) -> Ast {
    let apply = |f| Ast::app_chain(f, (0..5).rev().map(bv).collect());
    (0..4).fold(
        forall_e(
            c(MEM),
            eq_ast(
                app!(c("Prod"), bv64_ty(), c(MEM)),
                apply(app!(sw("evalStoreWorldProg"), c(prog), links)),
                apply(rhs),
            ),
        ),
        |b, _| forall_e(bv64_ty(), b),
    )
}
pub fn build_store_world_prog_eq_companion_ast(
    prog_def: &str,
    parsed: &StoreWorldSsaProgram,
) -> RRes<Ast> {
    let (p, nil) = (
        store_world_prog_to_optb_ast(parsed)?,
        app!(c("List.nil"), cl("LinkEntry")),
    );
    Ok(app!(
        c("And"),
        universal_result_eq(
            prog_def,
            app!(sw("evalStoreWorldProg"), p.clone(), nil.clone()),
            nil.clone()
        ),
        forall_e(
            c(INIT_S),
            eq_ast(
                c("Nat"),
                app!(sw("swStepBound"), c(prog_def), nil.clone(), bv(0)),
                app!(sw("swStepBound"), p, nil, bv(0))
            )
        )
    ))
}
pub fn build_store_world_nonvacuous_companion_ast(
    entry_pre_def: &str,
    max_stack_bytes: u64,
) -> Ast {
    let init_f = |f, k| pf(INIT_S, f, k);
    exists_e(
        c(INIT_S),
        exists_e(
            app!(c("List"), c("NobleMemSem.MemRange")),
            and_chain(vec![
                rsp_mod16_eq_8(init_f("rsp0", 1)),
                app!(
                    cl("StackMemDisjoint"),
                    init_f("rsp0", 1),
                    n64(max_stack_bytes),
                    init_f("readable", 1),
                    bv(0)
                ),
                app!(sw("SWEntryPreSat"), c(entry_pre_def), bv(1), bv(0)),
            ]),
        ),
    )
}
pub fn build_consumer_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
) -> RRes<ConsumerBuiltObligation> {
    build_consumer_obligation_inner(spec, None)
}
pub fn build_consumer_linked_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
    caller_def: &str,
    linked_graph: &ValidatedLinkedGraph,
) -> RRes<ConsumerBuiltObligation> {
    build_consumer_obligation_inner(spec, Some((caller_def, linked_graph)))
}
fn builtin_linked_callee_ast(
    lc: &ResolvedLinkedCallee,
    bytes_def: &str,
) -> RRes<(Ast, Option<(String, Ast)>)> {
    let h = Ast::StrVal(hex32(&lc.placed_bytes_blake3()));
    use BuiltinCalleeKind as K;
    let (contract, exec, peak, sound, companion) = match lc.kind() {
        K::Fnv1aHashU8 | K::Rfc1071CksumU8 | K::BytesEqAvx512 | K::RespIndexLfAvx512 => {
            let (ct, ex, pk, snd) = match lc.kind() {
                K::Fnv1aHashU8 => (
                    "fnv1aHashU8Contract",
                    "execFnv1aCallee",
                    "execFnv1aPeakStack",
                    "fnv1a_hash_u8_callee_sound",
                ),
                K::Rfc1071CksumU8 => (
                    "rfc1071CksumU8Contract",
                    "execCksumCallee",
                    "execCksumPeakStack",
                    "rfc1071_cksum_u8_callee_sound",
                ),
                K::BytesEqAvx512 => (
                    "bytesEqAvx512Contract",
                    "execBytesEqCallee",
                    "execBytesEqPeakStack",
                    "bytes_eq_avx512_callee_sound",
                ),
                _ => (
                    "respIndexLfAvx512Contract",
                    "execRespIndexCallee",
                    "execRespIndexPeakStack",
                    "resp_index_lf_avx512_callee_sound",
                ),
            };
            (cl(ct), cl(ex), cl(pk), app!(cl(snd), h.clone()), None)
        }
        K::RespCtrlScanAvx2 => {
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
                    app!(
                        cl("CalleeSound"),
                        q(ns, "execK1Avx2Callee"),
                        c(bytes_def),
                        app!(q(ns, "byteClassScannerContract"), h.clone())
                    ),
                )),
            )
        }
        K::MemEqU8 => {
            return Err(dn(
                E_OPTB_UNSUPPORTED_CALLEE_KIND,
                "MemEqU8 unsupported in Option B",
            ))
        }
        K::StoreWorldCallee => {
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
        app!(
            cl("LinkedCallee.mk"),
            n64(lc.target_offset()),
            app!(contract, h),
            c(bytes_def),
            exec,
            peak,
            sound
        ),
        companion,
    ))
}
fn build_consumer_obligation_inner(
    spec: &ConsumerStoreWorldSpec<'_>,
    linked: Option<(&str, &ValidatedLinkedGraph)>,
) -> RRes<ConsumerBuiltObligation> {
    let ConsumerStoreWorldSpec {
        parsed_ssa: ssa,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: art_b3,
        artifact_len: art_len,
        artifact_layout: layout,
        theorem_name: thm,
        artifact_def_name: art_def,
        prog_def_name: prog_def,
        entry_pre_def_name: pre_def,
        max_stack_bytes: max_s,
        ref prog_binding_mode,
        nonvacuous_theorem_name: nv_thm,
        behavioral_spec: bspec,
    } = *spec;
    let cand_b3 = decode_hex_32(ssa.ssa_blake3(), "candidate_ssa_blake3")?;
    let (core_mode, comp_ne) = match prog_binding_mode {
        OptionBProgBindingMode::DirectExactDef => (CoreProgBindingMode::DirectExactDef, false),
        OptionBProgBindingMode::CompanionProgEq { theorem_name: t } => {
            (CoreProgBindingMode::CompanionProgEq, !t.trim().is_empty())
        }
    };
    let verdict = validate_consumer_statement_binding(&CoreStatementBindingInput {
        theorem_name_nonempty: !thm.trim().is_empty(),
        artifact_def_name_nonempty: !art_def.trim().is_empty(),
        prog_def_name_nonempty: !prog_def.trim().is_empty(),
        entry_pre_def_name_nonempty: !pre_def.trim().is_empty(),
        nonvacuous_theorem_name_nonempty: !nv_thm.trim().is_empty(),
        prog_binding_mode: core_mode,
        companion_theorem_name_nonempty: comp_ne,
        is_linked: linked.is_some(),
        caller_def_name_nonempty: linked.is_some_and(|(cd, _)| !cd.trim().is_empty()),
        caller_equals_artifact_def: linked.is_some_and(|(cd, _)| cd == art_def),
        direct_callees_empty: linked.is_none_or(|(_, g)| g.direct_callees().is_empty()),
        caller_ssa_matches: linked.is_none_or(|(_, g)| g.caller_ssa_blake3() == cand_b3),
        linked_image_matches: linked.is_none_or(|(_, g)| {
            g.linked_image_blake3() == art_b3 && g.linked_image_len() == art_len
        }),
        caller_code_matches_artifact: linked.is_none_or(|(_, g)| {
            g.caller_code_blake3() == art_b3 && g.caller_code_len() == art_len
        }),
        composed_stack_bytes: linked.map_or(0, |(_, g)| g.composed_stack_bytes()),
        max_stack_bytes: max_s,
        has_behavioral_spec: bspec.is_some(),
    })
    .map_err(map_stmt_core_err)?;
    use OptionBExpectedDefValue as V;
    let mut defs = vec![
        byte_def(art_def, layout.is_chunked(), art_b3, art_len),
        exp_def(
            pre_def,
            V::ExactDefValueAst(store_world_entry_pre_to_optb_ast(ssa.entry_pre())?),
        ),
        match prog_binding_mode {
            OptionBProgBindingMode::DirectExactDef => exp_def(
                prog_def,
                V::ExactDefValueAst(store_world_prog_to_optb_ast(ssa)?),
            ),
            OptionBProgBindingMode::CompanionProgEq {
                theorem_name: eq_thm,
            } => exp_def(
                eq_thm.clone(),
                V::CompanionTheoremAst(build_store_world_prog_eq_companion_ast(prog_def, ssa)?),
            ),
        },
        exp_def(
            nv_thm,
            V::CompanionTheoremAst(build_store_world_nonvacuous_companion_ast(pre_def, max_s)),
        ),
    ];
    let translation = if let Some((caller_def, graph)) = linked {
        if verdict.requires_caller_def {
            defs.push(byte_def(
                caller_def,
                layout.is_chunked(),
                graph.caller_code_blake3(),
                graph.caller_code_len(),
            ));
        }
        for lc in graph.direct_callees() {
            let bdef = format!("{}.bytes", lc.lean_linked_callee_ident());
            defs.push(byte_def(
                bdef.clone(),
                false,
                lc.placed_bytes_blake3(),
                lc.placed_bytes().len(),
            ));
            let (callee_ast, companion) = builtin_linked_callee_ast(lc, &bdef)?;
            if let Some((sn, sty)) = companion {
                defs.push(exp_def(sn, V::CompanionTheoremAst(sty)));
            }
            defs.push(exp_def(
                lc.lean_linked_callee_ident(),
                V::ExactDefValueAst(callee_ast),
            ));
        }
        build_store_world_linked_pcc_sound_stmt_ast(
            prog_def, pre_def, caller_def, art_def, layout, max_s, graph,
        )
    } else {
        build_store_world_pcc_sound_stmt_ast(prog_def, pre_def, art_def, layout, max_s)
    };
    let (expected_theorem_ast, depth) = match bspec {
        None => (translation, VerificationDepth::CompilationVerified),
        Some(pin) => {
            let (name, (_, links, _)) = (
                pin.definition_name(),
                linked_table_asts(linked.map(|(_, g)| g)),
            );
            defs.push(exp_def(
                name.clone(),
                V::BehavioralSpecAstDigest {
                    expected_ast_blake3: pin.expected_ast_blake3,
                },
            ));
            (
                app!(
                    c("And"),
                    translation,
                    universal_result_eq(prog_def, c(&name), links)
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
            candidate_ssa_blake3: cand_b3,
            artifact_blake3: art_b3,
            theorem_name: thm.into(),
            expected_defs: defs,
        },
        expected_theorem_ast,
        depth,
        max_stack_bytes: max_s,
    })
}
