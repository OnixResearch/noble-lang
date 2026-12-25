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
macro_rules! ta { ($($a:ident = $t:ty),+) => { $(type $a = $t;)+ }; }
type O<T> = Option<T>;
type V<T> = Vec<T>;
type Spec<'a> = ConsumerStoreWorldSpec<'a>;
ta!(S = String, SS = &'static str, B3 = [u8; 32], Prog = StoreWorldSsaProgram, Lay = ArtifactByteListLayout, Obl = ConsumerBuiltObligation);
pub_codes!(
    E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
    E_OPTB_UNSUPPORTED_CALLEE_KIND,
    E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED
);
macro_rules! cs { ($($n:ident = $v:literal),+) => { $(const $n: SS = $v;)+ }; }
cs!(
    SW = "X86_64StoreWorldSem",
    CL = "X86_64CallLinkSem",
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
macro_rules! pstruct {
    ($(#[$m:meta])* $n:ident $(<$l:lifetime>)? { $($($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* pub struct $n $(<$l>)? { $($(pub $f: $t,)+)+ }
    };
}
pstruct!(#[derive(Clone, Debug)] ConsumerStoreWorldSpec<'a> {
    parsed_ssa: &'a Prog;
    spec_id, contract_id, abi_id, artifact_blake3: B3;
    artifact_len: usize;
    artifact_layout: Lay;
    theorem_name, artifact_def_name, prog_def_name, entry_pre_def_name, nonvacuous_theorem_name: &'a str;
    max_stack_bytes: u64;
    prog_binding_mode: OptionBProgBindingMode;
    behavioral_spec: O<&'a BehavioralSpecPin>;
});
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
macro_rules! ap {
    (c $h:expr $(, $a:expr)* $(,)?) => { Ast::app_chain(c($h), vec![$($a),*]) };
    (w $h:expr $(, $a:expr)* $(,)?) => { Ast::app_chain(sw($h), vec![$($a),*]) };
    (l $h:expr $(, $a:expr)* $(,)?) => { Ast::app_chain(cl($h), vec![$($a),*]) };
    (s $k:expr $(, $a:expr)* $(,)?) => { Ast::app_chain(sw(concat!("StoreWorldStmt.", $k)), vec![$($a),*]) };
    ($h:expr $(, $a:expr)* $(,)?) => { Ast::app_chain($h, vec![$($a),*]) };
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
    ap!(c "OfNat.ofNat", nat(), d.clone(), ap!(c "instOfNatNat", d))
}
fn nu(v: usize) -> Ast {
    n(v as u64)
}
fn b64() -> Ast {
    ap!(c "BitVec", n(64))
}
fn bvo(v: u64) -> Ast {
    ap!(c "BitVec.ofNat", n(64), n(v))
}
fn prod(a: Ast, b: Ast) -> Ast {
    ap!(c "Prod", a, b)
}
fn and(a: Ast, b: Ast) -> Ast {
    ap!(c "And", a, b)
}
fn bc(b: bool) -> Ast {
    c(if b { "Bool.true" } else { "Bool.false" })
}
fn pf(pfx: &str, f: &str, d: u64) -> Ast {
    ap!(q(pfx, f), bv(d))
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
        |acc, e| ap!(c "List.cons", ty.clone(), e, acc),
    )
}
fn fa(ty: Ast, body: Ast) -> Ast {
    Ast::ForallE {
        ty: bx(ty),
        body: bx(body),
    }
}
fn ex(ty: Ast, body: Ast) -> Ast {
    ap!(
        c "Exists",
        ty.clone(),
        Ast::Lam {
            ty: bx(ty),
            body: bx(body)
        }
    )
}
fn eq(ty: Ast, l: Ast, r: Ast) -> Ast {
    ap!(c "Eq", ty, l, r)
}
fn is_true(x: Ast) -> Ast {
    eq(c("Bool"), x, c("Bool.true"))
}
fn le(l: Ast, r: Ast) -> Ast {
    ap!(c "LE.le", nat(), c("instLENat"), l, r)
}
fn ands(xs: V<Ast>) -> Ast {
    let mut it = xs.into_iter().rev();
    it.next()
        .map_or_else(|| c("True"), |f| it.fold(f, |acc, i| and(i, acc)))
}
fn mr() -> Ast {
    ap!(c "List", c("NobleMemSem.MemRange"))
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
fn rsp8(rsp: Ast) -> Ast {
    eq(
        nat(),
        hbin(
            "Mod",
            nat(),
            c("Nat.instMod"),
            ap!(c "BitVec.toNat", n(64), rsp),
            n(16),
        ),
        n(8),
    )
}
pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> RRes<Ast> {
    let (r, sk) = (store_world_stmt_to_optb_ast, |k| {
        sw(&format!("StoreWorldStmt.{k}"))
    });
    let m = |k, rc: &MemRegionClass, ld: bool, w: &str, a, b, d| {
        ap!(
            sk(k),
            sw(&format!("MemRegionClass{}", rc.lean_ctor())),
            if ld {
                cl(&format!("LoadWidth{w}"))
            } else {
                sw(&format!("StoreWidth{w}"))
            },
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
        T::Copy { dst, src } => ap!(s "copy", nu(*dst), nu(*src)),
        T::SetConst { dst, imm } => ap!(s "setConst", nu(*dst), bvo(*imm)),
        T::BinOp { op, dst, lhs, rhs } => ap!(
            s "binOp",
            cl(&format!("ScalarBinOp{}", op.lean_ctor())),
            nu(*dst),
            nu(*lhs),
            nu(*rhs)
        ),
        T::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => m("load", rc, true, width.lean_ctor(), *dst, *base, *idx),
        T::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => m("loadBE", rc, true, width.lean_ctor(), *dst, *base, *idx),
        T::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => m("store", rc, false, width.lean_ctor(), *base, *idx, *val),
        T::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => m("storeBE", rc, false, width.lean_ctor(), *base, *idx, *val),
        T::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => kc("call", *dst, *callee_idx, callee_hash, args),
        T::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => kc("callSW", *dst, *callee_idx, callee_hash, args),
        T::IfNz {
            cond,
            then_body,
            else_body,
        } => ap!(s "ifNz", nu(*cond), r(then_body)?, r(else_body)?),
        T::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => ap!(s "forLoop", nu(*count_slot), nu(*iter_slot), r(body)?),
        T::Pair(a, b) => ap!(s "pair", r(a)?, r(b)?),
        T::BreakIf { cond_slot } => {
            return Err(dn(
                "E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW",
                format!("{cond_slot}"),
            ))
        }
    })
}
pub fn store_world_prog_to_optb_ast(p: &Prog) -> RRes<Ast> {
    Ok(ap!(
        w "StoreWorldProg.mk",
        nu(p.num_slots()),
        nu(p.frame_bytes()),
        store_world_stmt_to_optb_ast(p.body())?,
        nu(p.ret_slot()),
        bc(p.entry_pre().has_world_token)
    ))
}
pub fn store_world_entry_pre_to_optb_ast(pre: &StoreWorldEntryPre) -> RRes<Ast> {
    let pty = prod(nat(), nat());
    let (tty, none) = (prod(nat(), pty.clone()), ap!(c "Option.none", nat()));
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
            Ok(ap!(
                l "TableExtentSpec.mk",
                nu(t.ptr_arg),
                nu(t.cap_arg),
                nu(sh),
                n(t.max_cap),
                none.clone(),
                none.clone()
            ))
        })
        .collect::<RRes<V<_>>>()?;
    Ok(ap!(
        w "StoreWorldEntryPre.mk",
        pl(&pre.readable_const),
        pl(&pre.writable_const),
        ls(
            &tty,
            pre.readable_slices
                .iter()
                .map(|&(a, b, d)| p3(nu(a), nu(b), n(d)))
        ),
        ls(&cl("TableExtentSpec"), wts),
        ls(
            &tty,
            pre.arg_bounds
                .iter()
                .map(|&(a, lo, hi)| p3(nu(a), n(lo), n(hi)))
        ),
        bc(pre.has_world_token)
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
    (
        ls(
            &cl("LinkedCallee"),
            d.iter().map(|x| c(x.lean_linked_callee_ident())),
        ),
        ls(
            &cl("LinkEntry"),
            d.iter()
                .map(|x| ap!(l "LinkedCallee.toLinkEntry", c(x.lean_linked_callee_ident()))),
        ),
        !d.is_empty(),
    )
}
fn sw_stmt_inner(p: &str, e: &str, ca: &str, a: &str, l: Lay, ms: u64, g: O<&Lg>) -> Ast {
    let (cs, lks, lk) = ltab(g);
    let (d, id, ch, u8t) = (
        u64::from(lk),
        11 + u64::from(lk),
        l.is_chunked(),
        c("UInt8"),
    );
    let (fi, fc, e6, bvd) = (
        |f, k| pf(INIT_S, f, k),
        |f, k| pf(CALL_S, f, k),
        |x, y| eq(b64(), x, y),
        |k| bv(k + d),
    );
    let bnd = |nm, i| le(bv(i), ap!(sw(nm), c(p), lks.clone(), bv(id)));
    let chk = |x| {
        if ch {
            c(x)
        } else {
            ls(&ap!(c "List", u8t.clone()), [c(x)])
        }
    };
    let mut ea = vec![
        if ch {
            ap!(c "List.flatten", u8t.clone(), c(a))
        } else {
            c(a)
        },
        cs.clone(),
        bvd(2),
        bvd(1),
        ap!(l "initCallLinkState", bv(id), bvd(10), bvd(9), bvd(8)),
        bv(0),
    ];
    if lk {
        ea.insert(4, bv(1));
    }
    let mut b = vec![
        Ast::app_chain(
            sw(if lk {
                "ExecStoreWorldLinkedWithRes"
            } else {
                "ExecStoreWorldLinked"
            }),
            ea,
        ),
        bnd("swStepBound", 1 + d),
        is_true(fc("halted", 0)),
        e6(fc("rax", 0), ap!(c "Prod.fst", b64(), c(MEM), bvd(3))),
        fa(
            b64(),
            eq(
                u8t.clone(),
                ap!(fc("mem", 1), bv(0)),
                ap!(ap!(c "Prod.snd", b64(), c(MEM), bvd(4)), bv(0)),
            ),
        ),
        ap!(
            c "NobleMemSem.memFramePreserved",
            fi("mem0", id),
            fc("mem", 0),
            bvd(10)
        ),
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
    let let_s = Ast::LetE {
        ty: bx(prod(b64(), c(MEM))),
        val: bx(Ast::app_chain(sw(EVAL_SW), ev)),
        body: bx(fa(
            fa(nat(), cl("CallerSavedHavoc")),
            ex(nat(), if lk { ex(nat(), post) } else { post }),
        )),
    };
    and(
        is_true(ap!(
            w "validateStoreWorldLinked",
            c(p),
            cs,
            chk(ca),
            chk(a)
        )),
        [
            c(INIT_S),
            mr(),
            nat(),
            c(MEM),
            rsp8(fi("rsp0", 3)),
            le(n(ms), bv(2)),
            ap!(
                l "StackMemDisjoint",
                fi("rsp0", 5),
                bv(3),
                fi("readable", 5),
                bv(4)
            ),
            ap!(w "SWEntryPreSat", c(e), bv(6), bv(5)),
        ]
        .into_iter()
        .rev()
        .fold(let_s, |acc, ty| fa(ty, acc)),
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
        },
        format!("{err:?}"),
    )
}
fn ueq(prog: &str, rhs: Ast, links: Ast) -> Ast {
    let ap = |f| Ast::app_chain(f, (0..5).rev().map(bv).collect());
    (0..4).fold(
        fa(
            c(MEM),
            eq(
                prod(b64(), c(MEM)),
                ap(ap!(w EVAL_SW, c(prog), links)),
                ap(rhs),
            ),
        ),
        |b, _| fa(b64(), b),
    )
}
pub fn build_store_world_prog_eq_companion_ast(prog: &str, parsed: &Prog) -> RRes<Ast> {
    let (p, nil) = (
        store_world_prog_to_optb_ast(parsed)?,
        ap!(c "List.nil", cl("LinkEntry")),
    );
    Ok(and(
        ueq(prog, ap!(w EVAL_SW, p.clone(), nil.clone()), nil.clone()),
        fa(
            c(INIT_S),
            eq(
                nat(),
                ap!(w "swStepBound", c(prog), nil.clone(), bv(0)),
                ap!(w "swStepBound", p, nil, bv(0)),
            ),
        ),
    ))
}
pub fn build_store_world_nonvacuous_companion_ast(pre: &str, ms: u64) -> Ast {
    let fi = |f, k| pf(INIT_S, f, k);
    ex(
        c(INIT_S),
        ex(
            mr(),
            ands(vec![
                rsp8(fi("rsp0", 1)),
                ap!(
                    l "StackMemDisjoint",
                    fi("rsp0", 1),
                    n(ms),
                    fi("readable", 1),
                    bv(0)
                ),
                ap!(w "SWEntryPreSat", c(pre), bv(1), bv(0)),
            ]),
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
    let std = |ct, ex, sn| {
        (
            cl(&format!("{ct}Contract")),
            cl(&format!("exec{ex}Callee")),
            cl(&format!("exec{ex}PeakStack")),
            ap!(cl(&format!("{sn}_callee_sound")), h.clone()),
            None,
        )
    };
    use Bck::*;
    let (ct, ex, pk, sd, comp) = match lc.kind() {
        Fnv1aHashU8 => std("fnv1aHashU8", "Fnv1a", "fnv1a_hash_u8"),
        Rfc1071CksumU8 => std("rfc1071CksumU8", "Cksum", "rfc1071_cksum_u8"),
        BytesEqAvx512 => std("bytesEqAvx512", "BytesEq", "bytes_eq_avx512"),
        RespIndexLfAvx512 => std("respIndexLfAvx512", "RespIndex", "resp_index_lf_avx512"),
        RespCtrlScanAvx2 => {
            let (ns, sn) = ("X86_64ContractSwapSem", format!("{id}.sound"));
            let (ct, ex) = (q(ns, "byteClassScannerContract"), q(ns, "execK1Avx2Callee"));
            (
                ct.clone(),
                ex.clone(),
                q(ns, "execK1Avx2PeakStack"),
                c(&sn),
                Some((sn, ap!(l "CalleeSound", ex, c(bdef), ap!(ct, h.clone())))),
            )
        }
        MemEqU8 => return Err(dn(E_OPTB_UNSUPPORTED_CALLEE_KIND, "MemEqU8")),
        StoreWorldCallee => return Err(dn(E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED, id)),
    };
    Ok((
        ap!(
            l "LinkedCallee.mk",
            n(lc.target_offset()),
            ap!(ct, h),
            c(bdef),
            ex,
            pk,
            sd
        ),
        comp,
    ))
}
fn build_obl_inner(s: &Spec<'_>, linked: O<(&str, &Lg)>) -> RRes<Obl> {
    let (ssa, ab, al, ad, pd, epd, ms, thm) = (
        s.parsed_ssa,
        s.artifact_blake3,
        s.artifact_len,
        s.artifact_def_name,
        s.prog_def_name,
        s.entry_pre_def_name,
        s.max_stack_bytes,
        s.theorem_name,
    );
    let cb = decode_hex_32(ssa.ssa_blake3(), "candidate_ssa_blake3")?;
    let ne = |x: &str| !x.trim().is_empty();
    let (cdef_o, lg, ch) = (
        linked.map(|(d, _)| d),
        linked.map(|(_, g)| g),
        s.artifact_layout.is_chunked(),
    );
    let comp_thm = match &s.prog_binding_mode {
        OptionBProgBindingMode::DirectExactDef => None,
        OptionBProgBindingMode::CompanionProgEq { theorem_name: t } => Some(t.as_str()),
    };
    let eq_art = |h, l| h == ab && l == al;
    let v = validate_consumer_statement_binding(&CoreStatementBindingInput {
        theorem_name_nonempty: ne(thm),
        artifact_def_name_nonempty: ne(ad),
        prog_def_name_nonempty: ne(pd),
        entry_pre_def_name_nonempty: ne(epd),
        nonvacuous_theorem_name_nonempty: ne(s.nonvacuous_theorem_name),
        prog_binding_mode: if comp_thm.is_some() {
            CoreProgBindingMode::CompanionProgEq
        } else {
            CoreProgBindingMode::DirectExactDef
        },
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
        has_behavioral_spec: s.behavioral_spec.is_some(),
    })
    .map_err(map_stmt_err)?;
    let mut defs = vec![
        bd(ad, ch, ab, al),
        df(
            epd,
            false,
            store_world_entry_pre_to_optb_ast(ssa.entry_pre())?,
        ),
        match comp_thm {
            None => df(pd, false, store_world_prog_to_optb_ast(ssa)?),
            Some(t) => df(t, true, build_store_world_prog_eq_companion_ast(pd, ssa)?),
        },
        df(
            s.nonvacuous_theorem_name,
            true,
            build_store_world_nonvacuous_companion_ast(epd, ms),
        ),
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
            if let Some((sn, sty)) = comp {
                defs.push(df(sn, true, sty));
            }
            defs.push(df(id, false, ast));
        }
    }
    let tr = sw_stmt_inner(pd, epd, cdef_o.unwrap_or(ad), ad, s.artifact_layout, ms, lg);
    let (ast, depth) = match s.behavioral_spec {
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
    Ok(ConsumerBuiltObligation {
        binding: Bind {
            spec_id: s.spec_id,
            contract_id: s.contract_id,
            abi_id: s.abi_id,
            candidate_ssa_blake3: cb,
            artifact_blake3: ab,
            theorem_name: thm.into(),
            expected_defs: defs,
        },
        expected_theorem_ast: ast,
        depth,
        max_stack_bytes: ms,
    })
}
