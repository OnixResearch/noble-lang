use super::{
    check::decode_hex_32,
    custody::ReleaseDenial as Den,
    dn, hex32,
    option_b_sandbox::{
        OptionBExpectedDef as Def, OptionBExpectedDefValue as Val, OptionBExprAst as Ast,
        OptionBStatementAuthority as Auth, OptionBTargetBinding as Bind,
    },
    receipt::VerificationDepth as VD,
    RRes,
};
use noble_pcc_elf_core::optb_stmt_core::{
    validate_consumer_statement_binding, validate_option_b_theorem_shape, CoreOptionBTheoremShape,
    CoreProgBindingMode, CoreStatementBindingInput, OptBStmtCoreError as CoreErr,
};
use noble_ssa_ast::{
    LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, WritableTableExtent,
};
use noble_verify_core::linked_admission::{
    BuiltinCalleeKind, ResolvedLinkedCallee, ValidatedLinkedGraph as Lg,
};

pub_codes!(
    E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
    E_OPTB_UNSUPPORTED_CALLEE_KIND,
    E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED
);

const SW: &str = "X86_64StoreWorldSem";
const CL: &str = "X86_64CallLinkSem";
const INIT_S: &str = "X86_64MemSem.MemAbiInitState";
const CALL_S: &str = "X86_64CallLinkSem.CallLinkState";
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
    binding: Bind,
    expected_theorem_ast: Ast,
    depth: VD,
    pub(super) max_stack_bytes: u64,
}

impl ConsumerBuiltObligation {
    getters!(ref binding: Bind; ref expected_theorem_ast: Ast;);

    pub const fn authority(&self) -> Auth {
        Auth::ConsumerGenerated
    }

    pub(super) const fn depth(&self) -> VD {
        self.depth
    }
}

type Layout = ArtifactByteListLayout;
type Spec<'a> = ConsumerStoreWorldSpec<'a>;
type Obl = ConsumerBuiltObligation;
type Prog = StoreWorldSsaProgram;

macro_rules! app {
    ($h:expr $(, $a:expr)* $(,)?) => {
        Ast::app_chain($h, vec![$($a),*])
    };
}

macro_rules! wtag {
    ($e:ident, $v:expr) => {
        match $v {
            $e::U8 => "u8",
            $e::U16 => "u16",
            $e::U32 => "u32",
            $e::U64 => "u64",
        }
    };
}

macro_rules! sw_stmt {
    ($k:expr $(, $a:expr)* $(,)?) => {
        app!(sw(concat!("StoreWorldStmt.", $k)) $(, $a)*)
    };
}

fn c(s: &str) -> Ast {
    Ast::Const(s.into())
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

fn nat() -> Ast {
    c("Nat")
}

fn n(v: u64) -> Ast {
    let d = Ast::NatVal(v.to_string());
    app!(
        c("OfNat.ofNat"),
        nat(),
        d.clone(),
        app!(c("instOfNatNat"), d)
    )
}

fn nu(v: usize) -> Ast {
    n(v as u64)
}

fn b64() -> Ast {
    app!(c("BitVec"), n(64))
}

fn bv_of(v: u64) -> Ast {
    app!(c("BitVec.ofNat"), n(64), n(v))
}

fn prod(a: Ast, b: Ast) -> Ast {
    app!(c("Prod"), a, b)
}

fn and(a: Ast, b: Ast) -> Ast {
    app!(c("And"), a, b)
}

fn bool_c(b: bool) -> Ast {
    c(if b { "Bool.true" } else { "Bool.false" })
}

fn pf(pfx: &str, f: &str, d: u64) -> Ast {
    app!(q(pfx, f), bv(d))
}

fn ed(name: impl Into<String>, expected: Val) -> Def {
    Def {
        name: name.into(),
        expected,
    }
}

fn ex_def(name: impl Into<String>, ast: Ast) -> Def {
    ed(name, Val::ExactDefValueAst(ast))
}

fn cmp_def(name: impl Into<String>, ast: Ast) -> Def {
    ed(name, Val::CompanionTheoremAst(ast))
}

fn bd(name: impl Into<String>, ch: bool, b3: [u8; 32], len: usize) -> Def {
    ed(
        name,
        Val::ByteListMatchingBlake3 {
            is_chunked_list: ch,
            expected_blake3: b3,
            expected_len: len,
        },
    )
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
            body: Box::new(body)
        }
    )
}

fn eq_ast(ty: Ast, l: Ast, r: Ast) -> Ast {
    app!(c("Eq"), ty, l, r)
}

fn is_true(x: Ast) -> Ast {
    eq_ast(c("Bool"), x, c("Bool.true"))
}

fn le_nat(l: Ast, r: Ast) -> Ast {
    app!(c("LE.le"), nat(), c("instLENat"), l, r)
}

fn and_chain(xs: Vec<Ast>) -> Ast {
    let mut it = xs.into_iter().rev();
    it.next()
        .map_or_else(|| c("True"), |f| it.fold(f, |acc, i| and(i, acc)))
}

fn mem_ranges() -> Ast {
    app!(c("List"), c("NobleMemSem.MemRange"))
}

fn rsp_mod16_eq_8(rsp: Ast) -> Ast {
    eq_ast(
        nat(),
        app!(
            c("HMod.hMod"),
            nat(),
            nat(),
            nat(),
            app!(c("instHMod"), nat(), c("Nat.instMod")),
            app!(c("BitVec.toNat"), n(64), rsp),
            n(16)
        ),
        n(8),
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

pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> RRes<Ast> {
    let rec = store_world_stmt_to_optb_ast;
    let mem = |k, rc, w, a, b, d| {
        app!(
            sw(&format!("StoreWorldStmt.{k}")),
            sw(match rc {
                MemRegionClass::Ram => "MemRegionClass.ram",
                MemRegionClass::MmioVolatile => "MemRegionClass.mmioVolatile",
            }),
            w,
            nu(a),
            nu(b),
            nu(d)
        )
    };
    let lw = |w| cl(&format!("LoadWidth.{}", wtag!(LoadWidth, w)));
    let sw_w = |w| sw(&format!("StoreWidth.{}", wtag!(StoreWidth, w)));
    let call = |k, dst, idx, h: &str, args: &[usize]| {
        app!(
            sw(&format!("StoreWorldStmt.{k}")),
            nu(dst),
            nu(idx),
            Ast::StrVal(h.into()),
            list_ast(&nat(), args.iter().copied().map(nu))
        )
    };
    use StoreWorldStmt as S;
    Ok(match stmt {
        S::Nop => sw("StoreWorldStmt.nop"),
        S::Copy { dst: d, src: s } => sw_stmt!("copy", nu(*d), nu(*s)),
        S::SetConst { dst: d, imm: i } => sw_stmt!("setConst", nu(*d), bv_of(*i)),
        S::BinOp {
            op,
            dst: d,
            lhs: l,
            rhs: r,
        } => {
            sw_stmt!(
                "binOp",
                cl(&format!("ScalarBinOp.{}", binop_tag(*op))),
                nu(*d),
                nu(*l),
                nu(*r)
            )
        }
        S::Load {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => mem("load", *rc, lw(*w), *d, *b, *i),
        S::LoadBE {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => mem("loadBE", *rc, lw(*w), *d, *b, *i),
        S::Store {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => mem("store", *rc, sw_w(*w), *b, *i, *v),
        S::StoreBE {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => mem("storeBE", *rc, sw_w(*w), *b, *i, *v),
        S::Call {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => call("call", *d, *i, h.as_str(), a),
        S::CallSW {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => call("callSW", *d, *i, h.as_str(), a),
        S::IfNz {
            cond: c0,
            then_body: t,
            else_body: e0,
        } => sw_stmt!("ifNz", nu(*c0), rec(t)?, rec(e0)?),
        S::ForLoop {
            count_slot: cs,
            iter_slot: is,
            body: b,
        } => sw_stmt!("forLoop", nu(*cs), nu(*is), rec(b)?),
        S::Pair(s1, s2) => sw_stmt!("pair", rec(s1)?, rec(s2)?),
        S::BreakIf { cond_slot } => {
            return Err(dn(
                "E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW",
                format!("BreakIf ({cond_slot})"),
            ));
        }
    })
}

pub fn store_world_prog_to_optb_ast(prog: &Prog) -> RRes<Ast> {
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
        readable_const: rc,
        writable_const: wc,
        readable_slices: rs,
        writable_tables: wt,
        arg_bounds: ab,
        has_world_token: hw,
    } = pre;
    let pty = prod(nat(), nat());
    let tty = prod(nat(), pty.clone());
    let none = app!(c("Option.none"), nat());
    let p2 = |a, b| app!(c("Prod.mk"), nat(), nat(), a, b);
    let p3 = |a, b, d| app!(c("Prod.mk"), nat(), pty.clone(), a, p2(b, d));
    let plist = |xs: &[(usize, u64)]| list_ast(&pty, xs.iter().map(|&(a, b)| p2(nu(a), n(b))));
    let wts = wt
        .iter()
        .map(|t| {
            let WritableTableExtent {
                ptr_arg: p,
                cap_arg: ca,
                elem_stride: _,
                max_cap: mc,
            } = *t;
            let sh = t
                .stride_shift()
                .map_err(|e| dn("E_OPTB_INVALID_ENTRY_PRE", e.to_string()))?;
            Ok(app!(
                cl("TableExtentSpec.mk"),
                nu(p),
                nu(ca),
                nu(sh),
                n(mc),
                none.clone(),
                none.clone()
            ))
        })
        .collect::<RRes<Vec<_>>>()?;
    Ok(app!(
        sw("StoreWorldEntryPre.mk"),
        plist(rc),
        plist(wc),
        list_ast(&tty, rs.iter().map(|&(a, b, d)| p3(nu(a), nu(b), n(d)))),
        list_ast(&cl("TableExtentSpec"), wts),
        list_ast(&tty, ab.iter().map(|&(a, lo, hi)| p3(nu(a), n(lo), n(hi)))),
        bool_c(*hw)
    ))
}

pub fn build_store_world_pcc_sound_stmt_ast(p: &str, e: &str, a: &str, l: Layout, s: u64) -> Ast {
    sw_stmt_inner(p, e, a, a, l, s, None)
}

pub fn build_store_world_linked_pcc_sound_stmt_ast(
    p: &str,
    e: &str,
    ca: &str,
    a: &str,
    l: Layout,
    s: u64,
    g: &Lg,
) -> Ast {
    sw_stmt_inner(p, e, ca, a, l, s, Some(g))
}

fn linked_tables(g: Option<&Lg>) -> (Ast, Ast, bool) {
    let d = g.map_or(&[][..], Lg::direct_callees);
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

fn sw_stmt_inner(
    prog: &str,
    pre: &str,
    caller: &str,
    art: &str,
    layout: Layout,
    max_s: u64,
    graph: Option<&Lg>,
) -> Ast {
    let (callees, links, linked) = linked_tables(graph);
    let (d, init_d, ch) = (
        u64::from(linked),
        11 + u64::from(linked),
        layout.is_chunked(),
    );
    let ifld = |f, k| pf(INIT_S, f, k);
    let pfld = |f, k| pf(CALL_S, f, k);
    let eq64 = |l, r| eq_ast(b64(), l, r);
    let bound = |nm, i| le_nat(bv(i), app!(sw(nm), c(prog), links.clone(), bv(init_d)));
    let art_e = if ch {
        app!(c("List.flatten"), c("UInt8"), c(art))
    } else {
        c(art)
    };
    let val_conj = is_true(app!(
        sw("validateStoreWorldLinked"),
        c(prog),
        callees.clone(),
        chunks_ast(caller, ch),
        chunks_ast(art, ch)
    ));
    let mut exec_args = vec![art_e, callees, bv(2 + d), bv(1 + d)];
    if linked {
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
            sw(if linked {
                "ExecStoreWorldLinkedWithRes"
            } else {
                "ExecStoreWorldLinked"
            }),
            exec_args,
        ),
        bound("swStepBound", 1 + d),
    ];
    if linked {
        body.push(bound("swInclusiveStepBound", 1));
    }
    body.extend([
        is_true(pfld("halted", 0)),
        eq64(
            pfld("rax", 0),
            app!(c("Prod.fst"), b64(), c(MEM), bv(3 + d)),
        ),
        forall_e(
            b64(),
            eq_ast(
                c("UInt8"),
                app!(pfld("mem", 1), bv(0)),
                app!(app!(c("Prod.snd"), b64(), c(MEM), bv(4 + d)), bv(0)),
            ),
        ),
        app!(
            c("NobleMemSem.memFramePreserved"),
            ifld("mem0", init_d),
            pfld("mem", 0),
            bv(10 + d)
        ),
    ]);
    for (pr, ir) in [
        ("rbx", "rbx0"),
        ("rbp", "rbp0"),
        ("r12", "r12_0"),
        ("r13", "r13_0"),
        ("r14", "r14_0"),
        ("r15", "r15_0"),
    ] {
        body.push(eq64(pfld(pr, 0), ifld(ir, init_d)));
    }
    body.extend([
        eq64(
            pfld("rsp", 0),
            app!(
                c("HAdd.hAdd"),
                b64(),
                b64(),
                b64(),
                app!(c("instHAdd"), b64(), app!(c("BitVec.instAdd"), n(64))),
                ifld("rsp0", init_d),
                bv_of(8)
            ),
        ),
        eq64(pfld("retPc", 0), ifld("retAddr", init_d)),
        le_nat(pfld("maxStackUsed", 0), n(max_s)),
    ]);
    let mut ev = vec![c(prog), links];
    ev.extend(["rdi", "rsi", "rdx", "rcx", "mem0"].map(|f| ifld(f, 7)));
    let post = exists_e(cl("CallLinkState"), and_chain(body));
    let let_spec = Ast::LetE {
        ty: Box::new(prod(b64(), c(MEM))),
        val: Box::new(Ast::app_chain(sw("evalStoreWorldProg"), ev)),
        body: Box::new(forall_e(
            forall_e(nat(), cl("CallerSavedHavoc")),
            exists_e(nat(), if linked { exists_e(nat(), post) } else { post }),
        )),
    };
    and(
        val_conj,
        [
            c(INIT_S),
            mem_ranges(),
            nat(),
            c(MEM),
            rsp_mod16_eq_8(ifld("rsp0", 3)),
            le_nat(n(max_s), bv(2)),
            app!(
                cl("StackMemDisjoint"),
                ifld("rsp0", 5),
                bv(3),
                ifld("readable", 5),
                bv(4)
            ),
            app!(sw("SWEntryPreSat"), c(pre), bv(6), bv(5)),
        ]
        .into_iter()
        .rev()
        .fold(let_spec, |acc, ty| forall_e(ty, acc)),
    )
}

pub fn build_regalloc_linked_stmt_ast(_p: &str, _pl: &str, _a: &str, _l: Layout) -> RRes<Ast> {
    Err(map_stmt_err(
        validate_option_b_theorem_shape(CoreOptionBTheoremShape::RegAllocLinked)
            .err()
            .unwrap_or(CoreErr::RegAllocLinkedQuarantined),
    ))
}

fn map_stmt_err(err: CoreErr) -> Den {
    use CoreErr as E;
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
        format!("{err:?}"),
    )
}

fn univ_res_eq(prog: &str, rhs: Ast, links: Ast) -> Ast {
    let apply = |f| Ast::app_chain(f, (0..5).rev().map(bv).collect());
    (0..4).fold(
        forall_e(
            c(MEM),
            eq_ast(
                prod(b64(), c(MEM)),
                apply(app!(sw("evalStoreWorldProg"), c(prog), links)),
                apply(rhs),
            ),
        ),
        |b, _| forall_e(b64(), b),
    )
}

pub fn build_store_world_prog_eq_companion_ast(prog: &str, parsed: &Prog) -> RRes<Ast> {
    let (p, nil) = (
        store_world_prog_to_optb_ast(parsed)?,
        app!(c("List.nil"), cl("LinkEntry")),
    );
    Ok(and(
        univ_res_eq(
            prog,
            app!(sw("evalStoreWorldProg"), p.clone(), nil.clone()),
            nil.clone(),
        ),
        forall_e(
            c(INIT_S),
            eq_ast(
                nat(),
                app!(sw("swStepBound"), c(prog), nil.clone(), bv(0)),
                app!(sw("swStepBound"), p, nil, bv(0)),
            ),
        ),
    ))
}

pub fn build_store_world_nonvacuous_companion_ast(pre: &str, max_s: u64) -> Ast {
    let ifld = |f, k| pf(INIT_S, f, k);
    exists_e(
        c(INIT_S),
        exists_e(
            mem_ranges(),
            and_chain(vec![
                rsp_mod16_eq_8(ifld("rsp0", 1)),
                app!(
                    cl("StackMemDisjoint"),
                    ifld("rsp0", 1),
                    n(max_s),
                    ifld("readable", 1),
                    bv(0)
                ),
                app!(sw("SWEntryPreSat"), c(pre), bv(1), bv(0)),
            ]),
        ),
    )
}

pub fn build_consumer_store_world_obligation(spec: &Spec<'_>) -> RRes<Obl> {
    build_obl_inner(spec, None)
}

pub fn build_consumer_linked_store_world_obligation(
    spec: &Spec<'_>,
    caller_def: &str,
    linked_graph: &Lg,
) -> RRes<Obl> {
    build_obl_inner(spec, Some((caller_def, linked_graph)))
}

fn builtin_callee_ast(lc: &ResolvedLinkedCallee, bdef: &str) -> RRes<(Ast, Option<(String, Ast)>)> {
    let h = Ast::StrVal(hex32(&lc.placed_bytes_blake3()));
    let std = |ct, ex, sn| {
        (
            cl(&format!("{ct}Contract")),
            cl(&format!("exec{ex}Callee")),
            cl(&format!("exec{ex}PeakStack")),
            app!(cl(&format!("{sn}_callee_sound")), h.clone()),
            None,
        )
    };
    use BuiltinCalleeKind as K;
    let (contract, exec, peak, sound, companion) = match lc.kind() {
        K::Fnv1aHashU8 => std("fnv1aHashU8", "Fnv1a", "fnv1a_hash_u8"),
        K::Rfc1071CksumU8 => std("rfc1071CksumU8", "Cksum", "rfc1071_cksum_u8"),
        K::BytesEqAvx512 => std("bytesEqAvx512", "BytesEq", "bytes_eq_avx512"),
        K::RespIndexLfAvx512 => std("respIndexLfAvx512", "RespIndex", "resp_index_lf_avx512"),
        K::RespCtrlScanAvx2 => {
            let (ns, sd) = (
                "X86_64ContractSwapSem",
                format!("{}.sound", lc.lean_linked_callee_ident()),
            );
            let (ct, ex) = (q(ns, "byteClassScannerContract"), q(ns, "execK1Avx2Callee"));
            (
                ct.clone(),
                ex.clone(),
                q(ns, "execK1Avx2PeakStack"),
                c(&sd),
                Some((
                    sd,
                    app!(cl("CalleeSound"), ex, c(bdef), app!(ct, h.clone())),
                )),
            )
        }
        K::MemEqU8 => return Err(dn(E_OPTB_UNSUPPORTED_CALLEE_KIND, "MemEqU8")),
        K::StoreWorldCallee => {
            return Err(dn(
                E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED,
                lc.lean_linked_callee_ident(),
            ));
        }
    };
    Ok((
        app!(
            cl("LinkedCallee.mk"),
            n(lc.target_offset()),
            app!(contract, h),
            c(bdef),
            exec,
            peak,
            sound
        ),
        companion,
    ))
}

fn build_obl_inner(spec: &Spec<'_>, linked: Option<(&str, &Lg)>) -> RRes<Obl> {
    let Spec {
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
    let ne = |s: &str| !s.trim().is_empty();
    let (cd, lg, ch) = (
        linked.map(|(d, _)| d),
        linked.map(|(_, g)| g),
        layout.is_chunked(),
    );
    use OptionBProgBindingMode as M;
    let (core_mode, comp_ne) = match prog_binding_mode {
        M::DirectExactDef => (CoreProgBindingMode::DirectExactDef, false),
        M::CompanionProgEq { theorem_name: t } => (CoreProgBindingMode::CompanionProgEq, ne(t)),
    };
    let verdict = validate_consumer_statement_binding(&CoreStatementBindingInput {
        theorem_name_nonempty: ne(thm),
        artifact_def_name_nonempty: ne(art_def),
        prog_def_name_nonempty: ne(prog_def),
        entry_pre_def_name_nonempty: ne(pre_def),
        nonvacuous_theorem_name_nonempty: ne(nv_thm),
        prog_binding_mode: core_mode,
        companion_theorem_name_nonempty: comp_ne,
        is_linked: linked.is_some(),
        caller_def_name_nonempty: cd.is_some_and(ne),
        caller_equals_artifact_def: cd == Some(art_def),
        direct_callees_empty: lg.is_none_or(|g| g.direct_callees().is_empty()),
        caller_ssa_matches: lg.is_none_or(|g| g.caller_ssa_blake3() == cand_b3),
        linked_image_matches: lg
            .is_none_or(|g| g.linked_image_blake3() == art_b3 && g.linked_image_len() == art_len),
        caller_code_matches_artifact: lg
            .is_none_or(|g| g.caller_code_blake3() == art_b3 && g.caller_code_len() == art_len),
        composed_stack_bytes: lg.map_or(0, Lg::composed_stack_bytes),
        max_stack_bytes: max_s,
        has_behavioral_spec: bspec.is_some(),
    })
    .map_err(map_stmt_err)?;
    let mut defs = vec![
        bd(art_def, ch, art_b3, art_len),
        ex_def(pre_def, store_world_entry_pre_to_optb_ast(ssa.entry_pre())?),
        match prog_binding_mode {
            M::DirectExactDef => ex_def(prog_def, store_world_prog_to_optb_ast(ssa)?),
            M::CompanionProgEq { theorem_name: t } => cmp_def(
                t.clone(),
                build_store_world_prog_eq_companion_ast(prog_def, ssa)?,
            ),
        },
        cmp_def(
            nv_thm,
            build_store_world_nonvacuous_companion_ast(pre_def, max_s),
        ),
    ];
    if let Some((caller_def, graph)) = linked {
        if verdict.requires_caller_def {
            defs.push(bd(
                caller_def,
                ch,
                graph.caller_code_blake3(),
                graph.caller_code_len(),
            ));
        }
        for lc in graph.direct_callees() {
            let id = lc.lean_linked_callee_ident();
            let bdef = format!("{id}.bytes");
            defs.push(bd(
                bdef.clone(),
                false,
                lc.placed_bytes_blake3(),
                lc.placed_bytes().len(),
            ));
            let (callee_ast, companion) = builtin_callee_ast(lc, &bdef)?;
            if let Some((sn, sty)) = companion {
                defs.push(cmp_def(sn, sty));
            }
            defs.push(ex_def(id, callee_ast));
        }
    }
    let tr = sw_stmt_inner(
        prog_def,
        pre_def,
        cd.unwrap_or(art_def),
        art_def,
        layout,
        max_s,
        lg,
    );
    let (expected_theorem_ast, depth) = match bspec {
        None => (tr, VD::CompilationVerified),
        Some(pin) => {
            let (name, (_, links, _)) = (pin.definition_name(), linked_tables(lg));
            defs.push(ed(
                name.clone(),
                Val::BehavioralSpecAstDigest {
                    expected_ast_blake3: pin.expected_ast_blake3,
                },
            ));
            (
                and(tr, univ_res_eq(prog_def, c(&name), links)),
                VD::SpecVerified,
            )
        }
    };
    Ok(Obl {
        binding: Bind {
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
