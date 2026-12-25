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

type EntryPre = StoreWorldEntryPre;
type Prog = StoreWorldSsaProgram;
type SwStmt = StoreWorldStmt;
type Wte = WritableTableExtent;
type Pbm = CoreProgBindingMode;
type BindIn = CoreStatementBindingInput;
type CoreErr = OptBStmtCoreError;
type PbmOpt = OptionBProgBindingMode;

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
const EVAL_SW: &str = "evalStoreWorldProg";
type Lay = ArtifactByteListLayout;
type Spec<'a> = ConsumerStoreWorldSpec<'a>;
type Obl = ConsumerBuiltObligation;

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
    pub parsed_ssa: &'a Prog,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub artifact_len: usize,
    pub artifact_layout: Lay,
    pub theorem_name: &'a str,
    pub artifact_def_name: &'a str,
    pub prog_def_name: &'a str,
    pub entry_pre_def_name: &'a str,
    pub max_stack_bytes: u64,
    pub prog_binding_mode: PbmOpt,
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
impl Obl {
    getters!(ref binding: Bind; ref expected_theorem_ast: Ast;);
    pub const fn authority(&self) -> Auth {
        Auth::ConsumerGenerated
    }
    pub(super) const fn depth(&self) -> VD {
        self.depth
    }
}

macro_rules! app {
    ($h:expr $(, $a:expr)* $(,)?) => { Ast::app_chain($h, vec![$($a),*]) };
}
macro_rules! ca {
    ($h:expr $(, $a:expr)* $(,)?) => { app!(c($h) $(, $a)*) };
}
macro_rules! swa {
    ($h:expr $(, $a:expr)* $(,)?) => { app!(sw($h) $(, $a)*) };
}
macro_rules! cla {
    ($h:expr $(, $a:expr)* $(,)?) => { app!(cl($h) $(, $a)*) };
}
macro_rules! sws {
    ($k:expr $(, $a:expr)* $(,)?) => { swa!(concat!("StoreWorldStmt.", $k) $(, $a)*) };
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
    ca!("OfNat.ofNat", nat(), d.clone(), ca!("instOfNatNat", d))
}
fn nu(v: usize) -> Ast {
    n(v as u64)
}
fn b64() -> Ast {
    ca!("BitVec", n(64))
}
fn bvo(v: u64) -> Ast {
    ca!("BitVec.ofNat", n(64), n(v))
}
fn prod(a: Ast, b: Ast) -> Ast {
    ca!("Prod", a, b)
}
fn and(a: Ast, b: Ast) -> Ast {
    ca!("And", a, b)
}
fn bc(b: bool) -> Ast {
    c(if b { "Bool.true" } else { "Bool.false" })
}
fn pf(pfx: &str, f: &str, d: u64) -> Ast {
    app!(q(pfx, f), bv(d))
}
fn xd(nm: impl Into<String>, ast: Ast) -> Def {
    Def::new(nm, Val::ExactDefValueAst(ast))
}
fn cd(nm: impl Into<String>, ast: Ast) -> Def {
    Def::new(nm, Val::CompanionTheoremAst(ast))
}
fn bd(nm: impl Into<String>, ch: bool, b3: [u8; 32], len: usize) -> Def {
    Def::new(
        nm,
        Val::ByteListMatchingBlake3 {
            is_chunked_list: ch,
            expected_blake3: b3,
            expected_len: len,
        },
    )
}
fn ls(ty: &Ast, xs: impl IntoIterator<Item = Ast>) -> Ast {
    let mut v: Vec<_> = xs.into_iter().collect();
    v.reverse();
    v.into_iter().fold(ca!("List.nil", ty.clone()), |acc, e| {
        ca!("List.cons", ty.clone(), e, acc)
    })
}
fn fa(ty: Ast, body: Ast) -> Ast {
    Ast::ForallE {
        ty: Box::new(ty),
        body: Box::new(body),
    }
}
fn ex(ty: Ast, body: Ast) -> Ast {
    ca!(
        "Exists",
        ty.clone(),
        Ast::Lam {
            ty: Box::new(ty),
            body: Box::new(body)
        }
    )
}
fn eq(ty: Ast, l: Ast, r: Ast) -> Ast {
    ca!("Eq", ty, l, r)
}
fn is_true(x: Ast) -> Ast {
    eq(c("Bool"), x, c("Bool.true"))
}
fn le(l: Ast, r: Ast) -> Ast {
    ca!("LE.le", nat(), c("instLENat"), l, r)
}
fn ands(xs: Vec<Ast>) -> Ast {
    let mut it = xs.into_iter().rev();
    it.next()
        .map_or_else(|| c("True"), |f| it.fold(f, |acc, i| and(i, acc)))
}
fn mr() -> Ast {
    ca!("List", c("NobleMemSem.MemRange"))
}
fn hbin(op: &str, ty: Ast, inst: Ast, l: Ast, r: Ast) -> Ast {
    app!(
        c(&format!("H{op}.h{op}")),
        ty.clone(),
        ty.clone(),
        ty.clone(),
        app!(c(&format!("instH{op}")), ty, inst),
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
            ca!("BitVec.toNat", n(64), rsp),
            n(16),
        ),
        n(8),
    )
}

pub fn store_world_stmt_to_optb_ast(stmt: &SwStmt) -> RRes<Ast> {
    let (rec, sk) = (store_world_stmt_to_optb_ast, |k| {
        sw(&format!("StoreWorldStmt.{k}"))
    });
    let mem = |k, rc: &MemRegionClass, ld: bool, w: &str, a, b, d| {
        let wt = if ld {
            cl(&format!("LoadWidth{w}"))
        } else {
            sw(&format!("StoreWidth{w}"))
        };
        app!(
            sk(k),
            sw(&format!("MemRegionClass{}", rc.lean_ctor())),
            wt,
            nu(a),
            nu(b),
            nu(d)
        )
    };
    let call = |k, d, i, h: &Blake3Hex, a: &[usize]| {
        app!(
            sk(k),
            nu(d),
            nu(i),
            Ast::StrVal(h.as_str().into()),
            ls(&nat(), a.iter().copied().map(nu))
        )
    };
    use SwStmt as S;
    Ok(match stmt {
        S::Nop => sw("StoreWorldStmt.nop"),
        S::Copy { dst: a, src: b } => sws!("copy", nu(*a), nu(*b)),
        S::SetConst { dst: a, imm: b } => sws!("setConst", nu(*a), bvo(*b)),
        S::BinOp {
            op,
            dst: a,
            lhs: b,
            rhs: d,
        } => sws!(
            "binOp",
            cl(&format!("ScalarBinOp{}", op.lean_ctor())),
            nu(*a),
            nu(*b),
            nu(*d)
        ),
        S::Load {
            rc,
            width: w,
            dst: a,
            base: b,
            idx: d,
        } => mem("load", rc, true, w.lean_ctor(), *a, *b, *d),
        S::LoadBE {
            rc,
            width: w,
            dst: a,
            base: b,
            idx: d,
        } => mem("loadBE", rc, true, w.lean_ctor(), *a, *b, *d),
        S::Store {
            rc,
            width: w,
            base: a,
            idx: b,
            val: d,
        } => mem("store", rc, false, w.lean_ctor(), *a, *b, *d),
        S::StoreBE {
            rc,
            width: w,
            base: a,
            idx: b,
            val: d,
        } => mem("storeBE", rc, false, w.lean_ctor(), *a, *b, *d),
        S::Call {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => call("call", *d, *i, h, a),
        S::CallSW {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => call("callSW", *d, *i, h, a),
        S::IfNz {
            cond: a,
            then_body: t,
            else_body: e,
        } => sws!("ifNz", nu(*a), rec(t)?, rec(e)?),
        S::ForLoop {
            count_slot: a,
            iter_slot: b,
            body: d,
        } => sws!("forLoop", nu(*a), nu(*b), rec(d)?),
        S::Pair(a, b) => sws!("pair", rec(a)?, rec(b)?),
        S::BreakIf { cond_slot } => {
            return Err(dn(
                "E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW",
                format!("BreakIf ({cond_slot})"),
            ));
        }
    })
}

pub fn store_world_prog_to_optb_ast(prog: &Prog) -> RRes<Ast> {
    Ok(swa!(
        "StoreWorldProg.mk",
        nu(prog.num_slots()),
        nu(prog.frame_bytes()),
        store_world_stmt_to_optb_ast(prog.body())?,
        nu(prog.ret_slot()),
        bc(prog.entry_pre().has_world_token)
    ))
}

pub fn store_world_entry_pre_to_optb_ast(pre: &EntryPre) -> RRes<Ast> {
    let EntryPre {
        readable_const: rc,
        writable_const: wc,
        readable_slices: rs,
        writable_tables: wt,
        arg_bounds: ab,
        has_world_token: hw,
    } = pre;
    let pty = prod(nat(), nat());
    let tty = prod(nat(), pty.clone());
    let none = ca!("Option.none", nat());
    let p2 = |a, b| ca!("Prod.mk", nat(), nat(), a, b);
    let p3 = |a, b, d| ca!("Prod.mk", nat(), pty.clone(), a, p2(b, d));
    let pl = |xs: &[(usize, u64)]| ls(&pty, xs.iter().map(|&(a, b)| p2(nu(a), n(b))));
    let wts = wt
        .iter()
        .map(|t| {
            let Wte {
                ptr_arg: p,
                cap_arg: ca,
                elem_stride: _,
                max_cap: mc,
            } = *t;
            let sh = t
                .stride_shift()
                .map_err(|e| dn("E_OPTB_INVALID_ENTRY_PRE", e.to_string()))?;
            Ok(cla!(
                "TableExtentSpec.mk",
                nu(p),
                nu(ca),
                nu(sh),
                n(mc),
                none.clone(),
                none.clone()
            ))
        })
        .collect::<RRes<Vec<_>>>()?;
    Ok(swa!(
        "StoreWorldEntryPre.mk",
        pl(rc),
        pl(wc),
        ls(&tty, rs.iter().map(|&(a, b, d)| p3(nu(a), nu(b), n(d)))),
        ls(&cl("TableExtentSpec"), wts),
        ls(&tty, ab.iter().map(|&(a, lo, hi)| p3(nu(a), n(lo), n(hi)))),
        bc(*hw)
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

fn ltab(g: Option<&Lg>) -> (Ast, Ast, bool) {
    let d = g.map_or(&[][..], Lg::direct_callees);
    (
        ls(
            &cl("LinkedCallee"),
            d.iter().map(|x| c(x.lean_linked_callee_ident())),
        ),
        ls(
            &cl("LinkEntry"),
            d.iter()
                .map(|x| cla!("LinkedCallee.toLinkEntry", c(x.lean_linked_callee_ident()))),
        ),
        !d.is_empty(),
    )
}
fn chk(def: &str, ch: bool) -> Ast {
    if ch {
        c(def)
    } else {
        ls(&ca!("List", c("UInt8")), [c(def)])
    }
}

fn sw_stmt_inner(p: &str, e: &str, ca: &str, a: &str, l: Lay, ms: u64, g: Option<&Lg>) -> Ast {
    let (cs, lks, lk) = ltab(g);
    let (d, id, ch) = (u64::from(lk), 11 + u64::from(lk), l.is_chunked());
    let (fi, fc, e6, bvd) = (
        |f, k| pf(INIT_S, f, k),
        |f, k| pf(CALL_S, f, k),
        |x, y| eq(b64(), x, y),
        |k| bv(k + d),
    );
    let bnd = |nm, i| le(bv(i), app!(sw(nm), c(p), lks.clone(), bv(id)));
    let ae = if ch {
        ca!("List.flatten", c("UInt8"), c(a))
    } else {
        c(a)
    };
    let vc = is_true(swa!(
        "validateStoreWorldLinked",
        c(p),
        cs.clone(),
        chk(ca, ch),
        chk(a, ch)
    ));
    let mut ea = vec![ae, cs, bvd(2), bvd(1)];
    if lk {
        ea.push(bv(1));
    }
    ea.extend([
        cla!("initCallLinkState", bv(id), bvd(10), bvd(9), bvd(8)),
        bv(0),
    ]);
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
    ];
    if lk {
        b.push(bnd("swInclusiveStepBound", 1));
    }
    b.extend([
        is_true(fc("halted", 0)),
        e6(fc("rax", 0), ca!("Prod.fst", b64(), c(MEM), bvd(3))),
        fa(
            b64(),
            eq(
                c("UInt8"),
                app!(fc("mem", 1), bv(0)),
                app!(ca!("Prod.snd", b64(), c(MEM), bvd(4)), bv(0)),
            ),
        ),
        ca!(
            "NobleMemSem.memFramePreserved",
            fi("mem0", id),
            fc("mem", 0),
            bvd(10)
        ),
    ]);
    for (r, ir) in [
        ("rbx", "rbx0"),
        ("rbp", "rbp0"),
        ("r12", "r12_0"),
        ("r13", "r13_0"),
        ("r14", "r14_0"),
        ("r15", "r15_0"),
    ] {
        b.push(e6(fc(r, 0), fi(ir, id)));
    }
    b.extend([
        e6(
            fc("rsp", 0),
            hbin(
                "Add",
                b64(),
                ca!("BitVec.instAdd", n(64)),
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
        ty: Box::new(prod(b64(), c(MEM))),
        val: Box::new(Ast::app_chain(sw(EVAL_SW), ev)),
        body: Box::new(fa(
            fa(nat(), cl("CallerSavedHavoc")),
            ex(nat(), if lk { ex(nat(), post) } else { post }),
        )),
    };
    and(
        vc,
        [
            c(INIT_S),
            mr(),
            nat(),
            c(MEM),
            rsp8(fi("rsp0", 3)),
            le(n(ms), bv(2)),
            cla!(
                "StackMemDisjoint",
                fi("rsp0", 5),
                bv(3),
                fi("readable", 5),
                bv(4)
            ),
            swa!("SWEntryPreSat", c(e), bv(6), bv(5)),
        ]
        .into_iter()
        .rev()
        .fold(let_s, |acc, ty| fa(ty, acc)),
    )
}

pub fn build_regalloc_linked_stmt_ast(_p: &str, _pl: &str, _a: &str, _l: Lay) -> RRes<Ast> {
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

fn ueq(prog: &str, rhs: Ast, links: Ast) -> Ast {
    let ap = |f| Ast::app_chain(f, (0..5).rev().map(bv).collect());
    (0..4).fold(
        fa(
            c(MEM),
            eq(
                prod(b64(), c(MEM)),
                ap(swa!(EVAL_SW, c(prog), links)),
                ap(rhs),
            ),
        ),
        |b, _| fa(b64(), b),
    )
}

pub fn build_store_world_prog_eq_companion_ast(prog: &str, parsed: &Prog) -> RRes<Ast> {
    let (p, nil) = (
        store_world_prog_to_optb_ast(parsed)?,
        ca!("List.nil", cl("LinkEntry")),
    );
    Ok(and(
        ueq(prog, swa!(EVAL_SW, p.clone(), nil.clone()), nil.clone()),
        fa(
            c(INIT_S),
            eq(
                nat(),
                swa!("swStepBound", c(prog), nil.clone(), bv(0)),
                swa!("swStepBound", p, nil, bv(0)),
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
                cla!(
                    "StackMemDisjoint",
                    fi("rsp0", 1),
                    n(ms),
                    fi("readable", 1),
                    bv(0)
                ),
                swa!("SWEntryPreSat", c(pre), bv(1), bv(0)),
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

fn builtin_callee_ast(lc: &Rlc, bdef: &str) -> RRes<(Ast, Option<(String, Ast)>)> {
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
    use Bck as K;
    let id = lc.lean_linked_callee_ident();
    let (ct, ex, pk, sd, comp) = match lc.kind() {
        K::Fnv1aHashU8 => std("fnv1aHashU8", "Fnv1a", "fnv1a_hash_u8"),
        K::Rfc1071CksumU8 => std("rfc1071CksumU8", "Cksum", "rfc1071_cksum_u8"),
        K::BytesEqAvx512 => std("bytesEqAvx512", "BytesEq", "bytes_eq_avx512"),
        K::RespIndexLfAvx512 => std("respIndexLfAvx512", "RespIndex", "resp_index_lf_avx512"),
        K::RespCtrlScanAvx2 => {
            let (ns, sn) = ("X86_64ContractSwapSem", format!("{id}.sound"));
            let (ct, ex) = (q(ns, "byteClassScannerContract"), q(ns, "execK1Avx2Callee"));
            (
                ct.clone(),
                ex.clone(),
                q(ns, "execK1Avx2PeakStack"),
                c(&sn),
                Some((sn, cla!("CalleeSound", ex, c(bdef), app!(ct, h.clone())))),
            )
        }
        K::MemEqU8 => return Err(dn(E_OPTB_UNSUPPORTED_CALLEE_KIND, "MemEqU8")),
        K::StoreWorldCallee => return Err(dn(E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED, id)),
    };
    Ok((
        cla!(
            "LinkedCallee.mk",
            n(lc.target_offset()),
            app!(ct, h),
            c(bdef),
            ex,
            pk,
            sd
        ),
        comp,
    ))
}

fn build_obl_inner(spec: &Spec<'_>, linked: Option<(&str, &Lg)>) -> RRes<Obl> {
    let Spec {
        parsed_ssa: ssa,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: ab,
        artifact_len: al,
        artifact_layout: lay,
        theorem_name: thm,
        artifact_def_name: ad,
        prog_def_name: pd,
        entry_pre_def_name: epd,
        max_stack_bytes: ms,
        ref prog_binding_mode,
        nonvacuous_theorem_name: nv,
        behavioral_spec: bs,
    } = *spec;
    let cb = decode_hex_32(ssa.ssa_blake3(), "candidate_ssa_blake3")?;
    let ne = |s: &str| !s.trim().is_empty();
    let (cdef_o, lg, ch) = (
        linked.map(|(d, _)| d),
        linked.map(|(_, g)| g),
        lay.is_chunked(),
    );
    let comp_thm = match prog_binding_mode {
        PbmOpt::DirectExactDef => None,
        PbmOpt::CompanionProgEq { theorem_name: t } => Some(t.as_str()),
    };
    let eq_art = |h, l| h == ab && l == al;
    let verdict = validate_consumer_statement_binding(&BindIn {
        theorem_name_nonempty: ne(thm),
        artifact_def_name_nonempty: ne(ad),
        prog_def_name_nonempty: ne(pd),
        entry_pre_def_name_nonempty: ne(epd),
        nonvacuous_theorem_name_nonempty: ne(nv),
        prog_binding_mode: if comp_thm.is_some() {
            Pbm::CompanionProgEq
        } else {
            Pbm::DirectExactDef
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
        has_behavioral_spec: bs.is_some(),
    })
    .map_err(map_stmt_err)?;
    let mut defs = vec![
        bd(ad, ch, ab, al),
        xd(epd, store_world_entry_pre_to_optb_ast(ssa.entry_pre())?),
        match comp_thm {
            None => xd(pd, store_world_prog_to_optb_ast(ssa)?),
            Some(t) => cd(t, build_store_world_prog_eq_companion_ast(pd, ssa)?),
        },
        cd(nv, build_store_world_nonvacuous_companion_ast(epd, ms)),
    ];
    if let Some((cdef, g)) = linked {
        if verdict.requires_caller_def {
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
                defs.push(cd(sn, sty));
            }
            defs.push(xd(id, ast));
        }
    }
    let tr = sw_stmt_inner(pd, epd, cdef_o.unwrap_or(ad), ad, lay, ms, lg);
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
    Ok(Obl {
        binding: Bind {
            spec_id,
            contract_id,
            abi_id,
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
