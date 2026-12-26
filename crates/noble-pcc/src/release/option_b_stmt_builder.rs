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
pub use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::{
    E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED, E_OPTB_UNSUPPORTED_CALLEE_KIND,
    E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
};
use noble_pcc_elf_core::{
    optb_stmt_core::CoreProgBindingMode as Cpm,
    tcb_parsers::stmt_stage_core::{
        ConsumerStmtSpecFlags as Fl, CoreOptionBTheoremShape as Sh, StmtAstOp as Op,
        StmtStageCoreError as Sce, *,
    },
};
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
fn me(e: Sce) -> Den {
    dn(e.error_code(), format!("{e:?}"))
}
fn c(s: &str) -> Ast {
    Ast::Const(s.into())
}
fn sy(i: u8) -> Ast {
    c(stmt_sym_str(i))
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
fn e0(f: impl FnOnce(&mut [Op]) -> Result<usize, Sce>) -> RRes<Ast> {
    emit(f, &[], &[])
}
fn emit(f: impl FnOnce(&mut [Op]) -> Result<usize, Sce>, ds: &[&str], da: &[Ast]) -> RRes<Ast> {
    let mut b = [Op::Nop; STMT_MAX_AST_OPS];
    let k = f(&mut b).map_err(me)?;
    let (mut s, bx) = (V::with_capacity(32), Box::new);
    let pop = |v: &mut V<Ast>| v.pop().unwrap_or_else(|| sy(SYM_TRUE));
    for &op in &b[..k] {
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
                let args = s.split_off(s.len().saturating_sub(k as usize));
                ap(pop(&mut s), args)
            }
            Op::Bind(k) if k == AST_BIND_LET => {
                let (bd, vl, ty) = (pop(&mut s), pop(&mut s), pop(&mut s));
                Ast::LetE {
                    ty: bx(ty),
                    val: bx(vl),
                    body: bx(bd),
                }
            }
            Op::Bind(k) => {
                let (bd, ty) = (pop(&mut s), pop(&mut s));
                if k == AST_BIND_EXISTS {
                    ap(
                        sy(SYM_EXISTS),
                        vec![
                            ty.clone(),
                            Ast::Lam {
                                ty: bx(ty),
                                body: bx(bd),
                            },
                        ],
                    )
                } else {
                    Ast::ForallE {
                        ty: bx(ty),
                        body: bx(bd),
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
    Ok(pop(&mut s))
}
fn ltab(g: O<&Lg>) -> ([Ast; 2], bool) {
    let d = g.map_or(&[][..], Lg::direct_callees);
    let mk = |ty, f: fn(Ast) -> Ast| {
        d.iter()
            .rev()
            .fold(ap(sy(SYM_LIST_NIL), vec![sy(ty)]), |a, x| {
                ap(
                    sy(SYM_LIST_CONS),
                    vec![sy(ty), f(c(x.lean_linked_callee_ident())), a],
                )
            })
    };
    (
        [
            mk(SYM_LINKED_CALLEE, |i| i),
            mk(SYM_LINK_ENTRY, |i| {
                ap(sy(SYM_LINKED_CALLEE_TO_ENTRY), vec![i])
            }),
        ],
        !d.is_empty(),
    )
}
fn sw_ast(p: &str, e: &str, ca: &str, a: &str, l: Lay, s: u64, g: O<&Lg>) -> Ast {
    let (da, lk) = ltab(g);
    emit(
        |b| emit_sw_pcc_sound_stmt_ops(l.is_chunked(), lk, false, s, b),
        &[p, e, ca, a],
        &da,
    )
    .unwrap_or_else(|_| c("False"))
}
pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> RRes<Ast> {
    let (r, br) = (store_world_stmt_to_optb_ast, |t, a, b, da: &[Ast]| {
        emit(|o| emit_sw_stmt_ctrl_ops(t, a, b, o), &[], da)
    });
    let ld = |be, rc, w, d, b, i| e0(|o| emit_sw_stmt_load_ops(be, rc, w, d, b, i, o));
    let st = |be, rc, w, b, i, v| e0(|o| emit_sw_stmt_store_ops(be, rc, w, b, i, v, o));
    let cl = |sw, d, i, h: &Blake3Hex, a: &[usize]| {
        emit(
            |o| emit_sw_stmt_call_ops(sw, d, i, a, o),
            &[h.as_str()],
            &[],
        )
    };
    use StoreWorldStmt as T;
    match *stmt {
        T::Nop => br(0, 0, 0, &[]),
        T::Copy { dst, src } => br(1, dst as u64, src as u64, &[]),
        T::SetConst { dst, imm } => br(2, dst as u64, imm, &[]),
        T::BinOp { op, dst, lhs, rhs } => e0(|o| emit_sw_stmt_binop_ops(op, dst, lhs, rhs, o)),
        T::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => ld(false, rc, width, dst, base, idx),
        T::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => ld(true, rc, width, dst, base, idx),
        T::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => st(false, rc, width, base, idx, val),
        T::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => st(true, rc, width, base, idx, val),
        T::Call {
            dst,
            callee_idx,
            ref callee_hash,
            ref args,
        } => cl(false, dst, callee_idx, callee_hash, args),
        T::CallSW {
            dst,
            callee_idx,
            ref callee_hash,
            ref args,
        } => cl(true, dst, callee_idx, callee_hash, args),
        T::IfNz {
            cond,
            ref then_body,
            ref else_body,
        } => br(10, cond as u64, 0, &[r(then_body)?, r(else_body)?]),
        T::ForLoop {
            count_slot,
            iter_slot,
            ref body,
        } => br(11, count_slot as u64, iter_slot as u64, &[r(body)?]),
        T::Pair(ref a, ref b) => br(12, 0, 0, &[r(a)?, r(b)?]),
        T::BreakIf { cond_slot: _ } => br(13, 0, 0, &[]),
    }
}
pub fn store_world_prog_to_optb_ast(p: &Prog) -> RRes<Ast> {
    let body = store_world_stmt_to_optb_ast(p.body())?;
    emit(
        |b| {
            emit_sw_prog_ops(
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
pub fn store_world_entry_pre_to_optb_ast(pre: &StoreWorldEntryPre) -> RRes<Ast> {
    let wt: V<_> = pre
        .writable_tables
        .iter()
        .map(|t| (t.ptr_arg, t.cap_arg, t.elem_stride, t.max_cap))
        .collect();
    e0(|b| {
        emit_sw_entry_pre_ops(
            &pre.readable_const,
            &pre.writable_const,
            &pre.readable_slices,
            &wt,
            &pre.arg_bounds,
            pre.has_world_token,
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
    validate_option_b_theorem_shape(Sh::RegAllocLinked)
        .map_err(|e| me(map_optb_stmt_core_error(e)))?;
    Err(me(Sce::RegAllocLinkedQuarantined))
}
pub fn build_store_world_prog_eq_companion_ast(prog: &str, parsed: &Prog) -> RRes<Ast> {
    emit(
        emit_sw_prog_eq_companion_ops,
        &[prog],
        &[store_world_prog_to_optb_ast(parsed)?],
    )
}
pub fn build_store_world_nonvacuous_companion_ast(pre: &str, ms: u64) -> Ast {
    emit(|b| emit_sw_nonvacuous_companion_ops(ms, b), &[pre], &[]).unwrap_or_else(|_| c("False"))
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
    let (ct, pbm) = match pbm_i {
        Pbm::DirectExactDef => (None, Cpm::DirectExactDef),
        Pbm::CompanionProgEq { theorem_name: t } => (Some(t.as_str()), Cpm::CompanionProgEq),
    };
    let eq_a = |h, l| h == ab && l == al;
    let fl = Fl::new_raw(
        al,
        ms,
        lay.is_chunked(),
        pbm,
        linked.is_some(),
        co == Some(ad),
        lg.map_or(0, |g| g.direct_callees().len()),
        lg.is_none_or(|g| g.caller_ssa_blake3() == cb),
        lg.is_none_or(|g| eq_a(g.linked_image_blake3(), g.linked_image_len())),
        lg.is_none_or(|g| eq_a(g.caller_code_blake3(), g.caller_code_len())),
        lg.map_or(0, Lg::composed_stack_bytes),
        bs.is_some(),
    );
    let ids = [tn, ad, pd, ed, nv, ct.unwrap_or(""), co.unwrap_or("")].map(str::as_bytes);
    let w = verify_consumer_stmt_spec_witness_arr(&ids, &fl).map_err(me)?;
    let (ch, msw) = (w.is_chunked(), w.max_stack_bytes());
    let mut defs = vec![
        bd(ad, ch, ab, al),
        df(
            ed,
            false,
            store_world_entry_pre_to_optb_ast(ps.entry_pre())?,
        ),
        match ct {
            None => df(pd, false, store_world_prog_to_optb_ast(ps)?),
            Some(t) => df(t, true, build_store_world_prog_eq_companion_ast(pd, ps)?),
        },
        df(
            nv,
            true,
            emit(|b| emit_sw_nonvacuous_companion_ops(msw, b), &[ed], &[])?,
        ),
    ];
    if let Some((cdef, g)) = linked {
        if w.requires_caller_def() {
            defs.push(bd(cdef, ch, g.caller_code_blake3(), g.caller_code_len()));
        }
        for lc in g.direct_callees() {
            let id = lc.lean_linked_callee_ident();
            let cw = verify_linked_callee_stmt_witness(
                id.as_bytes(),
                lc.kind().canonical_tag(),
                lc.target_offset(),
                lc.placed_bytes().len(),
            )
            .map_err(me)?;
            let pb = lc.placed_bytes_blake3();
            let (bdef, h, sn) = (format!("{id}.bytes"), hex32(&pb), format!("{id}.sound"));
            defs.push(bd(bdef.clone(), false, pb, cw.placed_bytes_len()));
            if cw.needs_sound_companion() {
                defs.push(df(
                    sn.clone(),
                    true,
                    emit(emit_k1_sound_companion_ops, &[&h, &bdef], &[])?,
                ));
            }
            defs.push(df(
                id,
                false,
                emit(|b| emit_builtin_callee_ops(&cw, b), &[&h, &bdef, &sn], &[])?,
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
        |b| emit_sw_pcc_sound_stmt_ops(ch, has_c, w.is_spec_verified(), msw, b),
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
        if w.is_spec_verified() {
            VD::SpecVerified
        } else {
            VD::CompilationVerified
        },
        msw,
    ))
}
