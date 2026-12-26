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
use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::stmt_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::stmt_pub::*;
use noble_ssa_ast::*;
use noble_verify_core::linked_admission::ValidatedLinkedGraph as Lg;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type Spec<'a> = ConsumerStoreWorldSpec<'a>;
ta!(
    S = String,
    B3 = [u8; 32],
    Prog = StoreWorldSsaProgram,
    Lay = ArtifactByteListLayout,
    Obl = ConsumerBuiltObligation,
    Pbm = OptionBProgBindingMode
);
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
        S::from_utf8(fmt_bspec(&self.expected_ast_blake3).to_vec()).unwrap_or_default()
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
fn me(e: Sce) -> Den {
    dn(e.error_code(), format!("{e:?}"))
}
fn ce(e: Cce) -> Den {
    dn(e.error_code(), format!("{e:?}"))
}
fn c(s: &str) -> Ast {
    Ast::Const(s.into())
}
fn sy(i: u8) -> Ast {
    c(ssym(i))
}
fn ap(h: Ast, a: V<Ast>) -> Ast {
    Ast::app_chain(h, a)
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
fn run_ops(ops: &[Op], ds: &[&str], da: &[Ast]) -> Ast {
    let (mut s, bx) = (V::with_capacity(32), Box::new);
    let pop = |v: &mut V<Ast>| v.pop().unwrap_or_else(|| sy(SYM_TRUE));
    for &op in ops {
        let x = match op {
            Op::Nop => continue,
            Op::Sym(i) => sy(i),
            Op::DynConst(i) => c(ds[i as usize]),
            Op::DynStr(i) => Ast::StrVal(ds[i as usize].into()),
            Op::Slot(i) => da[i as usize].clone(),
            Op::BVar(k) => Ast::BVar(k),
            Op::Nat(v) => {
                let d = Ast::NatVal(v.to_string());
                ap(
                    sy(SYM_OF_NAT),
                    vec![sy(SYM_NAT), d.clone(), ap(sy(SYM_INST_OF_NAT_NAT), vec![d])],
                )
            }
            Op::App(k) => {
                let a = s.split_off(s.len().saturating_sub(k as usize));
                ap(pop(&mut s), a)
            }
            Op::Bind(k) if k == AST_BIND_LET => {
                let (b, v, t) = (pop(&mut s), pop(&mut s), pop(&mut s));
                Ast::LetE {
                    ty: bx(t),
                    val: bx(v),
                    body: bx(b),
                }
            }
            Op::Bind(k) => {
                let (b, t) = (pop(&mut s), pop(&mut s));
                if k == AST_BIND_EXISTS {
                    ap(
                        sy(SYM_EXISTS),
                        vec![
                            t.clone(),
                            Ast::Lam {
                                ty: bx(t),
                                body: bx(b),
                            },
                        ],
                    )
                } else {
                    Ast::ForallE {
                        ty: bx(t),
                        body: bx(b),
                    }
                }
            }
            Op::AndN(k) => {
                let mut it = s.drain(s.len().saturating_sub(k as usize)..).rev();
                it.next().map_or_else(
                    || sy(SYM_TRUE),
                    |f| it.fold(f, |a, i| ap(sy(SYM_AND), vec![i, a])),
                )
            }
        };
        s.push(x);
    }
    pop(&mut s)
}
fn emit(f: impl FnOnce(&mut [Op]) -> Result<usize, Sce>, ds: &[&str], da: &[Ast]) -> RRes<Ast> {
    let mut b = [Op::Nop; OPS_CAP];
    let k = f(&mut b).map_err(me)?;
    Ok(run_ops(&b[..k], ds, da))
}
fn e0(f: impl FnOnce(&mut [Op]) -> Result<usize, Sce>) -> RRes<Ast> {
    emit(f, &[], &[])
}
fn ltab(g: O<&Lg>) -> ([Ast; 2], bool) {
    let ds: V<_> = g
        .map_or(&[][..], Lg::direct_callees)
        .iter()
        .map(|x| x.lean_linked_callee_ident())
        .collect();
    let mk = |w| {
        let mut b = [Op::Nop; OPS_CAP];
        e_ltab(ds.len(), w, &mut b).map_or_else(|_| sy(SYM_TRUE), |k| run_ops(&b[..k], &ds, &[]))
    };
    ([mk(false), mk(true)], !ds.is_empty())
}
fn sw_ast(p: &str, e: &str, ca: &str, a: &str, l: Lay, s: u64, g: O<&Lg>) -> Ast {
    let (da, lk) = ltab(g);
    emit(
        |b| e_snd(l.is_chunked(), lk, false, s, b),
        &[p, e, ca, a],
        &da,
    )
    .unwrap_or_else(|_| c("False"))
}
pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> RRes<Ast> {
    let (r, br) = (store_world_stmt_to_optb_ast, |t, a, b, da: &[Ast]| {
        emit(|o| e_ctl(t, a, b, o), &[], da)
    });
    let ld = |be, rc, w, d, b, i| e0(|o| e_ld(be, rc, w, d, b, i, o));
    let st = |be, rc, w, b, i, v| e0(|o| e_st(be, rc, w, b, i, v, o));
    let cl =
        |sw, d, i, h: &Blake3Hex, a: &[usize]| emit(|o| e_cl(sw, d, i, a, o), &[h.as_str()], &[]);
    use StoreWorldStmt as T;
    match *stmt {
        T::Nop => br(0, 0, 0, &[]),
        T::Copy { dst: d, src: s } => br(1, d as u64, s as u64, &[]),
        T::SetConst { dst: d, imm: v } => br(2, d as u64, v, &[]),
        T::BinOp {
            op,
            dst: d,
            lhs: l,
            rhs: rh,
        } => e0(|o| e_bin(op, d, l, rh, o)),
        T::Load {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => ld(false, rc, w, d, b, i),
        T::LoadBE {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => ld(true, rc, w, d, b, i),
        T::Store {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => st(false, rc, w, b, i, v),
        T::StoreBE {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => st(true, rc, w, b, i, v),
        T::Call {
            dst: d,
            callee_idx: i,
            ref callee_hash,
            ref args,
        } => cl(false, d, i, callee_hash, args),
        T::CallSW {
            dst: d,
            callee_idx: i,
            ref callee_hash,
            ref args,
        } => cl(true, d, i, callee_hash, args),
        T::IfNz {
            cond: c,
            ref then_body,
            ref else_body,
        } => br(10, c as u64, 0, &[r(then_body)?, r(else_body)?]),
        T::ForLoop {
            count_slot: n,
            iter_slot: i,
            ref body,
        } => br(11, n as u64, i as u64, &[r(body)?]),
        T::Pair(ref a, ref b) => br(12, 0, 0, &[r(a)?, r(b)?]),
        T::BreakIf { cond_slot: _ } => br(13, 0, 0, &[]),
    }
}
pub fn store_world_prog_to_optb_ast(p: &Prog) -> RRes<Ast> {
    let body = store_world_stmt_to_optb_ast(p.body())?;
    emit(
        |b| {
            e_prg(
                p.num_slots() as u64,
                p.frame_bytes() as u64,
                p.ret_slot() as u64,
                p.entry_pre().has_world_token,
                b,
            )
        },
        &[],
        &[body],
    )
}
pub fn store_world_entry_pre_to_optb_ast(p: &StoreWorldEntryPre) -> RRes<Ast> {
    let wt: V<_> = p
        .writable_tables
        .iter()
        .map(|t| (t.ptr_arg, t.cap_arg, t.elem_stride, t.max_cap))
        .collect();
    e0(|b| {
        e_pre(
            &p.readable_const,
            &p.writable_const,
            &p.readable_slices,
            &wt,
            &p.arg_bounds,
            p.has_world_token,
            b,
        )
    })
}
pub fn build_store_world_pcc_sound_stmt_ast(p: &str, e: &str, a: &str, l: Lay, s: u64) -> Ast {
    sw_ast(p, e, a, a, l, s, None)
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
    sw_ast(p, e, ca, a, l, s, Some(g))
}
pub fn build_regalloc_linked_stmt_ast(_: &str, _: &str, _: &str, _: Lay) -> RRes<Ast> {
    validate_option_b_theorem_shape(Sh::RegAllocLinked).map_err(|e| me(map_se(e)))?;
    Err(me(Sce::RegAllocLinkedQuarantined))
}
pub fn build_store_world_prog_eq_companion_ast(prog: &str, parsed: &Prog) -> RRes<Ast> {
    emit(e_peq, &[prog], &[store_world_prog_to_optb_ast(parsed)?])
}
pub fn build_store_world_nonvacuous_companion_ast(pre: &str, ms: u64) -> Ast {
    emit(|b| e_nv(ms, b), &[pre], &[]).unwrap_or_else(|_| c("False"))
}
pub fn build_consumer_store_world_obligation(spec: &Spec<'_>) -> RRes<Obl> {
    build_obl_inner(spec, None)
}
pub fn build_consumer_linked_store_world_obligation(spec: &Spec<'_>, c: &str, g: &Lg) -> RRes<Obl> {
    build_obl_inner(spec, Some((c, g)))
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
    let (cb, (co, lg)) = (decode_hex_32(ps.ssa_blake3(), "ssa")?, linked.unzip());
    let ct = match pbm_i {
        Pbm::DirectExactDef => None,
        Pbm::CompanionProgEq { theorem_name: t } => Some(t.as_str()),
    };
    let w: Sbw = v_stmt_p(
        [tn, ad, pd, ed, nv, ct.unwrap_or(""), co.unwrap_or("")].map(str::as_bytes),
        [al, lg.map_or(0, |g| g.direct_callees().len())],
        [ms, lg.map_or(0, Lg::composed_stack_bytes)],
        [
            lay.is_chunked(),
            ct.is_some(),
            linked.is_some(),
            co == Some(ad),
            lg.is_none_or(|g| g.caller_ssa_blake3() == cb),
            lg.is_none_or(|g| (g.linked_image_blake3(), g.linked_image_len()) == (ab, al)),
            lg.is_none_or(|g| (g.caller_code_blake3(), g.caller_code_len()) == (ab, al)),
            bs.is_some(),
        ],
    )
    .map_err(ce)?;
    let (ch, msw) = (w.is_chunked(), w.max_stack_bytes());
    let mut defs = vec![
        bd(ad, ch, ab, w.artifact_len()),
        df(
            ed,
            false,
            store_world_entry_pre_to_optb_ast(ps.entry_pre())?,
        ),
        match ct {
            None => df(pd, false, store_world_prog_to_optb_ast(ps)?),
            Some(t) => df(t, true, build_store_world_prog_eq_companion_ast(pd, ps)?),
        },
        df(nv, true, emit(|b| e_nv(msw, b), &[ed], &[])?),
    ];
    if let Some((cdef, g)) = linked {
        if w.requires_caller_def() {
            defs.push(bd(cdef, ch, g.caller_code_blake3(), g.caller_code_len()));
        }
        let mut ops = [Op::Nop; OPS_CAP];
        for lc in g.direct_callees() {
            let (id, pb) = (lc.lean_linked_callee_ident(), lc.placed_bytes_blake3());
            let pl = v_callee_emit(
                id.as_bytes(),
                lc.kind().canonical_tag(),
                lc.target_offset(),
                lc.placed_bytes().len(),
                &mut ops,
            )
            .map_err(ce)?;
            let (bdef, h, sn) = (format!("{id}.bytes"), hex32(&pb), format!("{id}.sound"));
            defs.push(bd(&bdef, false, pb, pl.placed_bytes_len));
            if pl.needs_sound_companion {
                defs.push(df(&sn, true, emit(e_k1, &[&h, &bdef], &[])?));
            }
            defs.push(df(
                id,
                false,
                run_ops(&ops[..pl.op_count], &[&h, &bdef, &sn], &[]),
            ));
        }
    }
    let (da, has_c) = ltab(lg);
    let snm = bs.map(|pin| {
        let nm = pin.definition_name();
        defs.push(Def::new(
            nm.clone(),
            Val::BehavioralSpecAstDigest {
                expected_ast_blake3: pin.expected_ast_blake3,
            },
        ));
        nm
    });
    let ast = emit(
        |b| e_snd(ch, has_c, w.is_spec_verified(), msw, b),
        &[pd, ed, co.unwrap_or(ad), ad, snm.as_deref().unwrap_or("")],
        &da,
    )?;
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
        if w.depth_tag() == DEPTH_SV {
            VD::SpecVerified
        } else {
            VD::CompilationVerified
        },
        msw,
    ))
}
