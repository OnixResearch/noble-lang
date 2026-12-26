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
use noble_pcc_elf_core::optb_stmt_core::*;
use noble_ssa_ast::*;
use noble_verify_core::linked_admission::{
    BuiltinCalleeKind as Bck, ResolvedLinkedCallee as Rlc, ValidatedLinkedGraph as Lg,
};
type O<T> = Option<T>;
type V<T> = Vec<T>;
type Spec<'a> = ConsumerStoreWorldSpec<'a>;
ta!(
    S = String,
    B3 = [u8; 32],
    Prog = StoreWorldSsaProgram,
    Lay = ArtifactByteListLayout,
    Obl = ConsumerBuiltObligation
);
pub_codes!(
    E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
    E_OPTB_UNSUPPORTED_CALLEE_KIND,
    E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED
);
cs!(
    INIT_S = "X86_64MemSem.MemAbiInitState",
    CALL_S = "X86_64CallLinkSem.CallLinkState",
    MEM = "NobleMemSem.Mem",
    EVAL_SW = "evalStoreWorldProg"
);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArtifactByteListLayout {
    FlatListUInt8,
    ChunkedListOfLists,
}
impl Lay {
    pub const fn is_chunked(self) -> bool {
        matches!(self, Self::ChunkedListOfLists)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBProgBindingMode {
    DirectExactDef,
    CompanionProgEq { theorem_name: S },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehavioralSpecPin {
    pub expected_ast_blake3: B3,
}
impl BehavioralSpecPin {
    pub fn definition_name(&self) -> S {
        format!("NobleSpec.h{}", hex32(&self.expected_ast_blake3))
    }
}
st!(#[derive(Clone, Debug)] pub ConsumerStoreWorldSpec<'a> {
    pub parsed_ssa: &'a Prog;
    pub spec_id, contract_id, abi_id, artifact_blake3: B3;
    pub artifact_len: usize;
    pub artifact_layout: Lay;
    pub theorem_name, artifact_def_name, prog_def_name, entry_pre_def_name, nonvacuous_theorem_name: &'a str;
    pub max_stack_bytes: u64;
    pub prog_binding_mode: OptionBProgBindingMode;
    pub behavioral_spec: O<&'a BehavioralSpecPin>;
});
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerBuiltObligation(Bind, Ast, VD, pub(super) u64);
impl Obl {
    getters!(ref [binding => 0]: Bind; ref [expected_theorem_ast => 1]: Ast;);
    pub const fn authority(&self) -> Auth {
        Auth::ConsumerGenerated
    }
    pub(super) const fn depth(&self) -> VD {
        self.2
    }
    pub(super) const fn max_stack(&self) -> u64 {
        self.3
    }
}
macro_rules! ap {
    (c $h:expr $(, $a:expr)*) => { Ast::app_chain(c($h), vec![$($a),*]) };
    (w $h:expr $(, $a:expr)*) => { Ast::app_chain(sw($h), vec![$($a),*]) };
    (l $h:expr $(, $a:expr)*) => { Ast::app_chain(cl($h), vec![$($a),*]) };
    ($h:expr $(, $a:expr)*) => { Ast::app_chain($h, vec![$($a),*]) };
}
fn bx(a: Ast) -> Box<Ast> {
    Box::new(a)
}
fn c(s: &str) -> Ast {
    Ast::Const(s.into())
}
fn q(ns: &str, s: &str) -> Ast {
    c(&format!("{ns}.{s}"))
}
fn sw(s: &str) -> Ast {
    q("X86_64StoreWorldSem", s)
}
fn cl(s: &str) -> Ast {
    q("X86_64CallLinkSem", s)
}
fn bv(k: u64) -> Ast {
    Ast::BVar(k)
}
fn nat() -> Ast {
    c("Nat")
}
fn bl(v: bool) -> Ast {
    c(if v { "Bool.true" } else { "Bool.false" })
}
fn n(v: u64) -> Ast {
    let d = Ast::NatVal(v.to_string());
    ap!(c "OfNat.ofNat", nat(), d.clone(), ap!(c "instOfNatNat", d))
}
fn nu(v: usize) -> Ast {
    n(v as u64)
}
fn b64() -> Ast {
    ap!(c "BitVec", n(64))
}
fn ret_ty() -> Ast {
    ap!(c "Prod", b64(), c(MEM))
}
fn mr_list() -> Ast {
    ap!(c "List", c("NobleMemSem.MemRange"))
}
fn bvo(v: u64) -> Ast {
    ap!(c "BitVec.ofNat", n(64), n(v))
}
fn and(a: Ast, b: Ast) -> Ast {
    ap!(c "And", a, b)
}
fn df(nm: impl Into<S>, cmp: bool, a: Ast) -> Def {
    Def::new(
        nm,
        if cmp {
            Val::CompanionTheoremAst(a)
        } else {
            Val::ExactDefValueAst(a)
        },
    )
}
fn bd(nm: impl Into<S>, is_chunked_list: bool, expected_blake3: B3, expected_len: usize) -> Def {
    Def::new(
        nm,
        Val::ByteListMatchingBlake3 {
            is_chunked_list,
            expected_blake3,
            expected_len,
        },
    )
}
fn ls(ty: &Ast, xs: impl IntoIterator<Item = Ast>) -> Ast {
    let mut v: V<_> = xs.into_iter().collect();
    v.reverse();
    v.into_iter().fold(
        ap!(c "List.nil", ty.clone()),
        |a, e| ap!(c "List.cons", ty.clone(), e, a),
    )
}
fn fa(ty: Ast, body: Ast) -> Ast {
    Ast::ForallE {
        ty: bx(ty),
        body: bx(body),
    }
}
fn ex(ty: Ast, body: Ast) -> Ast {
    ap!(c "Exists", ty.clone(), Ast::Lam { ty: bx(ty), body: bx(body) })
}
fn eq(ty: Ast, l: Ast, r: Ast) -> Ast {
    ap!(c "Eq", ty, l, r)
}
fn le(l: Ast, r: Ast) -> Ast {
    ap!(c "LE.le", nat(), c("instLENat"), l, r)
}
fn ands(xs: V<Ast>) -> Ast {
    let mut it = xs.into_iter().rev();
    it.next()
        .map_or_else(|| c("True"), |f| it.fold(f, |a, i| and(i, a)))
}
fn hbin(op: &str, ty: Ast, inst: Ast, l: Ast, r: Ast) -> Ast {
    ap!(
        c & format!("H{op}.h{op}"),
        ty.clone(),
        ty.clone(),
        ty.clone(),
        ap!(c & format!("instH{op}"), ty, inst),
        l,
        r
    )
}
fn entry_conds(pre: &str, ri: u64, si: u64, st: Ast, m: u64, ei: u64, em: u64) -> [Ast; 3] {
    let fi = |f, k| ap!(q(INIT_S, f), bv(k));
    [
        eq(
            nat(),
            hbin(
                "Mod",
                nat(),
                c("Nat.instMod"),
                ap!(c "BitVec.toNat", n(64), fi("rsp0", ri)),
                n(16),
            ),
            n(8),
        ),
        ap!(l "StackMemDisjoint", fi("rsp0", si), st, fi("readable", si), bv(m)),
        ap!(w "SWEntryPreSat", c(pre), bv(ei), bv(em)),
    ]
}
pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> RRes<Ast> {
    let r = store_world_stmt_to_optb_ast;
    let sk = |k| sw(&format!("StoreWorldStmt.{k}"));
    let mem = |k, rc: &MemRegionClass, is_l, wc, a, b, d| {
        let w = if is_l {
            cl(&format!("LoadWidth{wc}"))
        } else {
            sw(&format!("StoreWidth{wc}"))
        };
        ap!(
            sk(k),
            sw(&format!("MemRegionClass{}", rc.lean_ctor())),
            w,
            nu(a),
            nu(b),
            nu(d)
        )
    };
    let kc = |k, d, i, h: &Blake3Hex, a: &[usize]| {
        ap!(
            sk(k),
            nu(d),
            nu(i),
            Ast::StrVal(h.as_str().into()),
            ls(&nat(), a.iter().copied().map(nu))
        )
    };
    use StoreWorldStmt as T;
    Ok(match stmt {
        T::Nop => sk("nop"),
        T::Copy { dst, src } => ap!(sk("copy"), nu(*dst), nu(*src)),
        T::SetConst { dst, imm } => ap!(sk("setConst"), nu(*dst), bvo(*imm)),
        T::BinOp { op, dst, lhs, rhs } => ap!(
            sk("binOp"),
            cl(&format!("ScalarBinOp{}", op.lean_ctor())),
            nu(*dst),
            nu(*lhs),
            nu(*rhs)
        ),
        T::Load {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => mem("load", rc, true, w.lean_ctor(), *d, *b, *i),
        T::LoadBE {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => mem("loadBE", rc, true, w.lean_ctor(), *d, *b, *i),
        T::Store {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => mem("store", rc, false, w.lean_ctor(), *b, *i, *v),
        T::StoreBE {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => mem("storeBE", rc, false, w.lean_ctor(), *b, *i, *v),
        T::Call {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => kc("call", *d, *i, h, a),
        T::CallSW {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => kc("callSW", *d, *i, h, a),
        T::IfNz {
            cond,
            then_body: t,
            else_body: e,
        } => ap!(sk("ifNz"), nu(*cond), r(t)?, r(e)?),
        T::ForLoop {
            count_slot: cs,
            iter_slot: is,
            body,
        } => {
            ap!(sk("forLoop"), nu(*cs), nu(*is), r(body)?)
        }
        T::Pair(a, b) => ap!(sk("pair"), r(a)?, r(b)?),
        T::BreakIf { cond_slot } => {
            return Err(dn(
                "E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW",
                format!("{cond_slot}"),
            ))
        }
    })
}
pub fn store_world_prog_to_optb_ast(p: &Prog) -> RRes<Ast> {
    Ok(
        ap!(w "StoreWorldProg.mk", nu(p.num_slots()), nu(p.frame_bytes()), store_world_stmt_to_optb_ast(p.body())?, nu(p.ret_slot()), bl(p.entry_pre().has_world_token)),
    )
}
pub fn store_world_entry_pre_to_optb_ast(pre: &StoreWorldEntryPre) -> RRes<Ast> {
    let pty = ap!(c "Prod", nat(), nat());
    let (tty, none) = (
        ap!(c "Prod", nat(), pty.clone()),
        ap!(c "Option.none", nat()),
    );
    let p2 = |a, b| ap!(c "Prod.mk", nat(), nat(), a, b);
    let p3 = |a, b, d| ap!(c "Prod.mk", nat(), pty.clone(), a, p2(b, d));
    let pl = |xs: &[(usize, u64)]| ls(&pty, xs.iter().map(|&(a, b)| p2(nu(a), n(b))));
    let wts = pre
        .writable_tables
        .iter()
        .map(|t| {
            let sh = t
                .stride_shift()
                .map_err(|e| dn("E_OPTB_INVALID_ENTRY_PRE", e.to_string()))?;
            Ok(ap!(l "TableExtentSpec.mk", nu(t.ptr_arg), nu(t.cap_arg), nu(sh), n(t.max_cap), none.clone(), none.clone()))
        })
        .collect::<RRes<V<_>>>()?;
    Ok(ap!(
        w "StoreWorldEntryPre.mk",
        pl(&pre.readable_const),
        pl(&pre.writable_const),
        ls(&tty, pre.readable_slices.iter().map(|&(a, b, d)| p3(nu(a), nu(b), n(d)))),
        ls(&cl("TableExtentSpec"), wts),
        ls(&tty, pre.arg_bounds.iter().map(|&(a, lo, hi)| p3(nu(a), n(lo), n(hi)))),
        bl(pre.has_world_token)
    ))
}
pub fn build_store_world_pcc_sound_stmt_ast(p: &str, e: &str, a: &str, l: Lay, s: u64) -> Ast {
    sw_stmt_inner(p, e, a, a, l, s, None)
}
pub fn build_store_world_linked_pcc_sound_stmt_ast(
    p: &str,
    e: &str,
    ca: &str,
    a: &str,
    l: Lay,
    s: u64,
    g: &Lg,
) -> Ast {
    sw_stmt_inner(p, e, ca, a, l, s, Some(g))
}
fn ltab(g: O<&Lg>) -> (Ast, Ast, bool) {
    let d = g.map_or(&[][..], Lg::direct_callees);
    let id = |x: &Rlc| c(x.lean_linked_callee_ident());
    (
        ls(&cl("LinkedCallee"), d.iter().map(id)),
        ls(
            &cl("LinkEntry"),
            d.iter().map(|x| ap!(l "LinkedCallee.toLinkEntry", id(x))),
        ),
        !d.is_empty(),
    )
}
fn sw_stmt_inner(p: &str, e: &str, ca: &str, a: &str, l: Lay, ms: u64, g: O<&Lg>) -> Ast {
    let (cs, lks, lk) = ltab(g);
    let (d, ch, u8t) = (u64::from(lk), l.is_chunked(), c("UInt8"));
    let id = 11 + d;
    let (fi, fc, e6, bvd) = (
        |f, k| ap!(q(INIT_S, f), bv(k)),
        |f, k| ap!(q(CALL_S, f), bv(k)),
        |x, y| eq(b64(), x, y),
        |k| bv(k + d),
    );
    let bnd = |nm, i| le(bv(i), ap!(sw(nm), c(p), lks.clone(), bv(id)));
    let okb = |x| eq(c("Bool"), x, bl(true));
    let chk = |x| {
        if ch {
            c(x)
        } else {
            ls(&ap!(c "List", u8t.clone()), [c(x)])
        }
    };
    let art = if ch {
        ap!(c "List.flatten", u8t.clone(), c(a))
    } else {
        c(a)
    };
    let init = ap!(l "initCallLinkState", bv(id), bvd(10), bvd(9), bvd(8));
    let mut ea = vec![art, cs.clone(), bvd(2), bvd(1), init, bv(0)];
    if lk {
        ea.insert(4, bv(1));
    }
    let ek = if lk {
        "ExecStoreWorldLinkedWithRes"
    } else {
        "ExecStoreWorldLinked"
    };
    let mem_eq = eq(
        u8t.clone(),
        ap!(fc("mem", 1), bv(0)),
        ap!(ap!(c "Prod.snd", b64(), c(MEM), bvd(4)), bv(0)),
    );
    let mut b = vec![
        Ast::app_chain(sw(ek), ea),
        bnd("swStepBound", 1 + d),
        okb(fc("halted", 0)),
        e6(fc("rax", 0), ap!(c "Prod.fst", b64(), c(MEM), bvd(3))),
        fa(b64(), mem_eq),
        ap!(c "NobleMemSem.memFramePreserved", fi("mem0", id), fc("mem", 0), bvd(10)),
    ];
    if lk {
        b.insert(2, bnd("swInclusiveStepBound", 1));
    }
    for ir in ["rbx0", "rbp0", "r12_0", "r13_0", "r14_0", "r15_0"] {
        b.push(e6(fc(&ir[..3], 0), fi(ir, id)));
    }
    b.extend([
        e6(
            fc("rsp", 0),
            hbin(
                "Add",
                b64(),
                ap!(c "BitVec.instAdd", n(64)),
                fi("rsp0", id),
                bvo(8),
            ),
        ),
        e6(fc("retPc", 0), fi("retAddr", id)),
        le(fc("maxStackUsed", 0), n(ms)),
    ]);
    let ev = [c(p), lks]
        .into_iter()
        .chain("rdi rsi rdx rcx mem0".split(' ').map(|f| fi(f, 7)))
        .collect();
    let post = ex(cl("CallLinkState"), ands(b));
    let body = fa(
        fa(nat(), cl("CallerSavedHavoc")),
        ex(nat(), if lk { ex(nat(), post) } else { post }),
    );
    let let_s = Ast::LetE {
        ty: bx(ret_ty()),
        val: bx(Ast::app_chain(sw(EVAL_SW), ev)),
        body: bx(body),
    };
    let [ec0, ec1, ec2] = entry_conds(e, 3, 5, bv(3), 4, 6, 5);
    let q_body = [
        c(INIT_S),
        mr_list(),
        nat(),
        c(MEM),
        ec0,
        le(n(ms), bv(2)),
        ec1,
        ec2,
    ]
    .into_iter()
    .rev()
    .fold(let_s, |acc, ty| fa(ty, acc));
    and(
        okb(ap!(w "validateStoreWorldLinked", c(p), cs, chk(ca), chk(a))),
        q_body,
    )
}
pub fn build_regalloc_linked_stmt_ast(_: &str, _: &str, _: &str, _: Lay) -> RRes<Ast> {
    Err(map_stmt_err(
        validate_option_b_theorem_shape(CoreOptionBTheoremShape::RegAllocLinked)
            .err()
            .unwrap_or(OptBStmtCoreError::RegAllocLinkedQuarantined),
    ))
}
fn map_stmt_err(err: OptBStmtCoreError) -> Den {
    use OptBStmtCoreError::*;
    dn(
        match err {
            LinkedCompanionForbidden => "E_OPTB_LINKED_COMPANION_FORBIDDEN",
            LinkedContractMismatch => "E_LINKED_CONTRACT_MISMATCH",
            LinkedCalleeSubstitution => "E_LINKED_CALLEE_SUBSTITUTION",
            LinkedStackBudgetExceeded => "E_LINKED_STACK_BUDGET_EXCEEDED",
            RegAllocLinkedQuarantined => E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
            _ => "E_OPTB_INVALID_IDENTIFIER",
        },
        format!("{err:?}"),
    )
}
fn ueq(prog: &str, rhs: Ast, links: Ast) -> Ast {
    let ap = |f| Ast::app_chain(f, (0..5).rev().map(bv).collect());
    let inner = fa(
        c(MEM),
        eq(ret_ty(), ap(ap!(w EVAL_SW, c(prog), links)), ap(rhs)),
    );
    (0..4).fold(inner, |b, _| fa(b64(), b))
}
pub fn build_store_world_prog_eq_companion_ast(prog: &str, parsed: &Prog) -> RRes<Ast> {
    let (p, nil) = (
        store_world_prog_to_optb_ast(parsed)?,
        ap!(c "List.nil", cl("LinkEntry")),
    );
    let sb = |x| ap!(w "swStepBound", x, nil.clone(), bv(0));
    Ok(and(
        ueq(prog, ap!(w EVAL_SW, p.clone(), nil.clone()), nil.clone()),
        fa(c(INIT_S), eq(nat(), sb(c(prog)), sb(p))),
    ))
}
pub fn build_store_world_nonvacuous_companion_ast(pre: &str, ms: u64) -> Ast {
    ex(
        c(INIT_S),
        ex(
            mr_list(),
            ands(entry_conds(pre, 1, 1, n(ms), 0, 1, 0).into()),
        ),
    )
}
pub fn build_consumer_store_world_obligation(spec: &Spec<'_>) -> RRes<Obl> {
    build_obl_inner(spec, None)
}
pub fn build_consumer_linked_store_world_obligation(spec: &Spec<'_>, c: &str, g: &Lg) -> RRes<Obl> {
    build_obl_inner(spec, Some((c, g)))
}
fn builtin_callee_ast(lc: &Rlc, bdef: &str) -> RRes<(Ast, O<(S, Ast)>)> {
    let (h, id) = (
        Ast::StrVal(hex32(&lc.placed_bytes_blake3())),
        lc.lean_linked_callee_ident(),
    );
    use Bck::*;
    let (ct, ex, pk, sd, comp) = match lc.kind() {
        Fnv1aHashU8 | Rfc1071CksumU8 | BytesEqAvx512 | RespIndexLfAvx512 => {
            let (ct, ex, sn) = match lc.kind() {
                Fnv1aHashU8 => ("fnv1aHashU8", "Fnv1a", "fnv1a_hash_u8"),
                Rfc1071CksumU8 => ("rfc1071CksumU8", "Cksum", "rfc1071_cksum_u8"),
                BytesEqAvx512 => ("bytesEqAvx512", "BytesEq", "bytes_eq_avx512"),
                _ => ("respIndexLfAvx512", "RespIndex", "resp_index_lf_avx512"),
            };
            (
                cl(&format!("{ct}Contract")),
                cl(&format!("exec{ex}Callee")),
                cl(&format!("exec{ex}PeakStack")),
                ap!(cl(&format!("{sn}_callee_sound")), h.clone()),
                None,
            )
        }
        RespCtrlScanAvx2 => {
            let (ns, sn) = ("X86_64ContractSwapSem", format!("{id}.sound"));
            let (ct, ex) = (q(ns, "byteClassScannerContract"), q(ns, "execK1Avx2Callee"));
            let c_ast = ap!(l "CalleeSound", ex.clone(), c(bdef), ap!(ct.clone(), h.clone()));
            (
                ct,
                ex,
                q(ns, "execK1Avx2PeakStack"),
                c(&sn),
                Some((sn, c_ast)),
            )
        }
        MemEqU8 => return Err(dn(E_OPTB_UNSUPPORTED_CALLEE_KIND, "MemEqU8")),
        StoreWorldCallee => return Err(dn(E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED, id)),
    };
    Ok((
        ap!(l "LinkedCallee.mk", n(lc.target_offset()), ap!(ct, h), c(bdef), ex, pk, sd),
        comp,
    ))
}
fn build_obl_inner(s: &Spec<'_>, linked: O<(&str, &Lg)>) -> RRes<Obl> {
    let Spec {
        parsed_ssa: ps,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: ab,
        artifact_len: al,
        artifact_layout: lay,
        theorem_name: tn,
        artifact_def_name: ad,
        prog_def_name: pd,
        entry_pre_def_name: ed,
        nonvacuous_theorem_name: nv,
        max_stack_bytes: ms,
        prog_binding_mode: ref pbm_i,
        behavioral_spec: bs,
    } = *s;
    let (cb, ne, ch) = (
        decode_hex_32(ps.ssa_blake3(), "ssa")?,
        |x: &str| !x.trim().is_empty(),
        lay.is_chunked(),
    );
    let (cdef_o, lg) = (linked.map(|(d, _)| d), linked.map(|(_, g)| g));
    use {CoreProgBindingMode as Cpm, OptionBProgBindingMode as Pbm};
    let (comp_thm, pbm) = match pbm_i {
        Pbm::DirectExactDef => (None, Cpm::DirectExactDef),
        Pbm::CompanionProgEq { theorem_name: t } => (Some(t.as_str()), Cpm::CompanionProgEq),
    };
    let eq_art = |h, l| h == ab && l == al;
    let v = validate_consumer_statement_binding(&CoreStatementBindingInput {
        theorem_name_nonempty: ne(tn),
        artifact_def_name_nonempty: ne(ad),
        prog_def_name_nonempty: ne(pd),
        entry_pre_def_name_nonempty: ne(ed),
        nonvacuous_theorem_name_nonempty: ne(nv),
        prog_binding_mode: pbm,
        companion_theorem_name_nonempty: comp_thm.is_some_and(ne),
        is_linked: linked.is_some(),
        caller_def_name_nonempty: cdef_o.is_some_and(ne),
        caller_equals_artifact_def: cdef_o == Some(ad),
        direct_callees_empty: lg.is_none_or(|g| g.direct_callees().is_empty()),
        caller_ssa_matches: lg.is_none_or(|g| g.caller_ssa_blake3() == cb),
        linked_image_matches: lg
            .is_none_or(|g| eq_art(g.linked_image_blake3(), g.linked_image_len())),
        caller_code_matches_artifact: lg
            .is_none_or(|g| eq_art(g.caller_code_blake3(), g.caller_code_len())),
        composed_stack_bytes: lg.map_or(0, Lg::composed_stack_bytes),
        max_stack_bytes: ms,
        has_behavioral_spec: bs.is_some(),
    })
    .map_err(map_stmt_err)?;
    let mut defs = vec![
        bd(ad, ch, ab, al),
        df(
            ed,
            false,
            store_world_entry_pre_to_optb_ast(ps.entry_pre())?,
        ),
        match comp_thm {
            None => df(pd, false, store_world_prog_to_optb_ast(ps)?),
            Some(t) => df(t, true, build_store_world_prog_eq_companion_ast(pd, ps)?),
        },
        df(nv, true, build_store_world_nonvacuous_companion_ast(ed, ms)),
    ];
    if let Some((cdef, g)) = linked {
        if v.requires_caller_def {
            defs.push(bd(cdef, ch, g.caller_code_blake3(), g.caller_code_len()));
        }
        for lc in g.direct_callees() {
            let id = lc.lean_linked_callee_ident();
            let bdef = format!("{id}.bytes");
            defs.push(bd(
                bdef.clone(),
                false,
                lc.placed_bytes_blake3(),
                lc.placed_bytes().len(),
            ));
            let (ast, comp) = builtin_callee_ast(lc, &bdef)?;
            defs.extend(comp.map(|(sn, sty)| df(sn, true, sty)));
            defs.push(df(id, false, ast));
        }
    }
    let tr = sw_stmt_inner(pd, ed, cdef_o.unwrap_or(ad), ad, lay, ms, lg);
    let (ast, depth) = match bs {
        None => (tr, VD::CompilationVerified),
        Some(pin) => {
            let (nm, (_, links, _)) = (pin.definition_name(), ltab(lg));
            defs.push(Def::new(
                nm.clone(),
                Val::BehavioralSpecAstDigest {
                    expected_ast_blake3: pin.expected_ast_blake3,
                },
            ));
            (and(tr, ueq(pd, c(&nm), links)), VD::SpecVerified)
        }
    };
    Ok(ConsumerBuiltObligation(
        Bind {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3: cb,
            artifact_blake3: ab,
            theorem_name: tn.into(),
            expected_defs: defs,
        },
        ast,
        depth,
        ms,
    ))
}
