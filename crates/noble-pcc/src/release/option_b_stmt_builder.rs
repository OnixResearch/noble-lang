use super::{
    check::decode_hex_32,
    custody::ReleaseDenial,
    dn, hex32,
    option_b_sandbox::{
        OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBStatementAuthority,
        OptionBTargetBinding,
    },
    receipt::VerificationDepth,
    RRes,
};
use alloc::{borrow::ToOwned, boxed::Box, string::String, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::stmt_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::stmt_pub::*;
use noble_ssa_ast::*;
use noble_verify_core::{
    linked_admission::ValidatedLinkedGraph,
    option_b_dag::utf8_lossy_empty,
    ports::{concat_strs, u64_to_decimal_string},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type B3 = [u8; 32];
type Ast = OptionBExprAst;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBProgBindingMode {
    DirectExactDef,
    CompanionProgEq { theorem_name: String },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BehavioralSpecPin {
    pub expected_ast_blake3: B3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BehavioralSpecPin {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn definition_name(&self) -> String {
        let arr = fmt_bspec(&self.expected_ast_blake3);
        utf8_lossy_empty(&arr)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct ConsumerStoreWorldSpec<'a> {
    pub parsed_ssa: &'a StoreWorldSsaProgram,
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub artifact_blake3: B3,
    pub artifact_len: usize,
    pub artifact_layout: ArtifactByteListLayout,
    pub theorem_name: &'a str,
    pub artifact_def_name: &'a str,
    pub prog_def_name: &'a str,
    pub entry_pre_def_name: &'a str,
    pub nonvacuous_theorem_name: &'a str,
    pub max_stack_bytes: u64,
    pub prog_binding_mode: OptionBProgBindingMode,
    pub behavioral_spec: Option<&'a BehavioralSpecPin>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct ConsumerBuiltObligation(OptionBTargetBinding, Ast, VerificationDepth, pub(super) u64);

impl Clone for ConsumerBuiltObligation {
    fn clone(&self) -> Self {
        Self(self.0.clone_binding(), self.1.clone_ast(), self.2, self.3)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ConsumerBuiltObligation {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn binding(&self) -> &OptionBTargetBinding {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn expected_theorem_ast(&self) -> &Ast {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn authority(&self) -> OptionBStatementAuthority {
        OptionBStatementAuthority::ConsumerGenerated
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) const fn depth(&self) -> VerificationDepth {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) const fn max_stack(&self) -> u64 {
        self.3
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn me(e: Sce) -> ReleaseDenial {
    dn(e.error_code(), e.error_code().to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ce(e: Cce) -> ReleaseDenial {
    dn(e.error_code(), e.error_code().to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn c(s: &str) -> Ast {
    Ast::Const(s.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sy(i: u8) -> Ast {
    c(ssym(i))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ap(h: Ast, a: Vec<Ast>) -> Ast {
    Ast::app_chain(h, a)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn df(nm: String, cmp: bool, a: Ast) -> OptionBExpectedDef {
    OptionBExpectedDef::new(
        nm,
        if cmp {
            OptionBExpectedDefValue::CompanionTheoremAst(a)
        } else {
            OptionBExpectedDefValue::ExactDefValueAst(a)
        },
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bd(
    nm: String,
    is_chunked_list: bool,
    expected_blake3: B3,
    expected_len: usize,
) -> OptionBExpectedDef {
    OptionBExpectedDef::new(
        nm,
        OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list,
            expected_blake3,
            expected_len,
        },
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn pop_ast(v: &mut Vec<Ast>) -> Ast {
    match v.pop() {
        Some(a) => a,
        None => sy(SYM_TRUE),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn run_ops(ops: &[Op], ds: &[&str], da: &[Ast]) -> Ast {
    let mut s: Vec<Ast> = Vec::new();
    let mut oi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant oi <= ops@.len(), decreases ops@.len() - oi))]
    while oi < ops.len() {
        let op = ops[oi];
        let mut push_val: Option<Ast> = None;
        match op {
            Op::Nop => {}
            Op::Sym(i) => push_val = Some(sy(i)),
            Op::DynConst(i) => {
                let idx = i as usize;
                let s_val = if idx < ds.len() { ds[idx] } else { "" };
                push_val = Some(c(s_val));
            }
            Op::DynStr(i) => {
                let idx = i as usize;
                let s_val = if idx < ds.len() { ds[idx] } else { "" };
                push_val = Some(Ast::StrVal(s_val.to_owned()));
            }
            Op::Slot(i) => {
                let idx = i as usize;
                let a_val = if idx < da.len() {
                    da[idx].clone_ast()
                } else {
                    sy(SYM_TRUE)
                };
                push_val = Some(a_val);
            }
            Op::BVar(k) => push_val = Some(Ast::BVar(k)),
            Op::Nat(v) => {
                let d = Ast::NatVal(u64_to_decimal_string(v));
                let mut inner: Vec<Ast> = Vec::new();
                inner.push(d.clone_ast());
                let inst = ap(sy(SYM_INST_OF_NAT_NAT), inner);
                let mut outer: Vec<Ast> = Vec::new();
                outer.push(sy(SYM_NAT));
                outer.push(d);
                outer.push(inst);
                push_val = Some(ap(sy(SYM_OF_NAT), outer));
            }
            Op::App(k) => {
                let ku = k as usize;
                let take = if ku <= s.len() { ku } else { s.len() };
                let mut rev: Vec<Ast> = Vec::new();
                let mut ti: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant ti <= take, decreases take - ti))]
                while ti < take {
                    rev.push(pop_ast(&mut s));
                    ti = ti + 1;
                }
                let mut args: Vec<Ast> = Vec::new();
                let mut ri = rev.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(decreases ri))]
                while ri > 0 {
                    ri = ri - 1;
                    args.push(pop_ast(&mut rev));
                }
                let head = pop_ast(&mut s);
                push_val = Some(ap(head, args));
            }
            Op::Bind(k) => {
                if k == AST_BIND_LET {
                    let b = pop_ast(&mut s);
                    let v = pop_ast(&mut s);
                    let t = pop_ast(&mut s);
                    push_val = Some(Ast::LetE {
                        ty: Box::new(t),
                        val: Box::new(v),
                        body: Box::new(b),
                    });
                } else {
                    let b = pop_ast(&mut s);
                    let t = pop_ast(&mut s);
                    if k == AST_BIND_EXISTS {
                        let lam = Ast::Lam {
                            ty: Box::new(t.clone_ast()),
                            body: Box::new(b),
                        };
                        let mut args: Vec<Ast> = Vec::new();
                        args.push(t);
                        args.push(lam);
                        push_val = Some(ap(sy(SYM_EXISTS), args));
                    } else {
                        push_val = Some(Ast::ForallE {
                            ty: Box::new(t),
                            body: Box::new(b),
                        });
                    }
                }
            }
            Op::AndN(k) => {
                let ku = k as usize;
                let take = if ku <= s.len() { ku } else { s.len() };
                if take == 0 {
                    push_val = Some(sy(SYM_TRUE));
                } else {
                    let mut acc = pop_ast(&mut s);
                    let mut ti: usize = 1;
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant 1 <= ti <= take, decreases take - ti))]
                    while ti < take {
                        let lhs = pop_ast(&mut s);
                        let mut pair: Vec<Ast> = Vec::new();
                        pair.push(lhs);
                        pair.push(acc);
                        acc = ap(sy(SYM_AND), pair);
                        ti = ti + 1;
                    }
                    push_val = Some(acc);
                }
            }
        }
        if let Some(x) = push_val {
            s.push(x);
        }
        oi = oi + 1;
    }
    pop_ast(&mut s)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn run_res(res: Result<usize, Sce>, b: &[Op], ds: &[&str], da: &[Ast]) -> RRes<Ast> {
    let k = match res {
        Ok(v) => v,
        Err(e) => return Err(me(e)),
    };
    let end = if k <= b.len() { k } else { b.len() };
    Ok(run_ops(&b[0..end], ds, da))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ltab(g: Option<&ValidatedLinkedGraph>) -> ([Ast; 2], bool) {
    let mut ds: Vec<&str> = Vec::new();
    if let Some(lg) = g {
        let cs = lg.direct_callees();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= cs@.len(), decreases cs@.len() - i))]
        while i < cs.len() {
            ds.push(cs[i].lean_linked_callee_ident());
            i = i + 1;
        }
    }
    let mut b0 = [Op::Nop; OPS_CAP];
    let a0 = match e_ltab(ds.len(), false, &mut b0) {
        Ok(k) if k <= b0.len() => run_ops(&b0[0..k], ds.as_slice(), &[]),
        _ => sy(SYM_TRUE),
    };
    let mut b1 = [Op::Nop; OPS_CAP];
    let a1 = match e_ltab(ds.len(), true, &mut b1) {
        Ok(k) if k <= b1.len() => run_ops(&b1[0..k], ds.as_slice(), &[]),
        _ => sy(SYM_TRUE),
    };
    ([a0, a1], !ds.is_empty())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sw_ast(
    p: &str,
    e: &str,
    ca: &str,
    a: &str,
    l: ArtifactByteListLayout,
    s: u64,
    g: Option<&ValidatedLinkedGraph>,
) -> Ast {
    let (da, lk) = ltab(g);
    let mut b = [Op::Nop; OPS_CAP];
    match e_snd(l.is_chunked(), lk, false, s, &mut b) {
        Ok(k) if k <= b.len() => run_ops(&b[0..k], &[p, e, ca, a], &da),
        _ => c("False"),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases depth))]
fn stmt_to_optb_ast_bounded(stmt: &StoreWorldStmt, depth: usize) -> RRes<Ast> {
    if depth == 0 {
        return Err(dn("E_OPTB_STMT_TOO_DEEP", "depth".to_owned()));
    }
    let next_d = depth - 1;
    let mut o = [Op::Nop; OPS_CAP];
    match stmt {
        StoreWorldStmt::Nop => run_res(e_ctl(0, 0, 0, &mut o), &o, &[], &[]),
        StoreWorldStmt::Copy { dst, src } => {
            run_res(e_ctl(1, *dst as u64, *src as u64, &mut o), &o, &[], &[])
        }
        StoreWorldStmt::SetConst { dst, imm } => {
            run_res(e_ctl(2, *dst as u64, *imm, &mut o), &o, &[], &[])
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            run_res(e_bin(*op, *dst, *lhs, *rhs, &mut o), &o, &[], &[])
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => run_res(
            e_ld(false, *rc, *width, *dst, *base, *idx, &mut o),
            &o,
            &[],
            &[],
        ),
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => run_res(
            e_ld(true, *rc, *width, *dst, *base, *idx, &mut o),
            &o,
            &[],
            &[],
        ),
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => run_res(
            e_st(false, *rc, *width, *base, *idx, *val, &mut o),
            &o,
            &[],
            &[],
        ),
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => run_res(
            e_st(true, *rc, *width, *base, *idx, *val, &mut o),
            &o,
            &[],
            &[],
        ),
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => run_res(
            e_cl(false, *dst, *callee_idx, args.as_slice(), &mut o),
            &o,
            &[callee_hash.as_str()],
            &[],
        ),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => run_res(
            e_cl(true, *dst, *callee_idx, args.as_slice(), &mut o),
            &o,
            &[callee_hash.as_str()],
            &[],
        ),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let ta = stmt_to_optb_ast_bounded(then_body, next_d)?;
            let ea = stmt_to_optb_ast_bounded(else_body, next_d)?;
            run_res(e_ctl(10, *cond as u64, 0, &mut o), &o, &[], &[ta, ea])
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let ba = stmt_to_optb_ast_bounded(body, next_d)?;
            run_res(
                e_ctl(11, *count_slot as u64, *iter_slot as u64, &mut o),
                &o,
                &[],
                &[ba],
            )
        }
        StoreWorldStmt::Pair(a, b) => {
            let aa = stmt_to_optb_ast_bounded(a, next_d)?;
            let ba = stmt_to_optb_ast_bounded(b, next_d)?;
            run_res(e_ctl(12, 0, 0, &mut o), &o, &[], &[aa, ba])
        }
        StoreWorldStmt::BreakIf { cond_slot: _ } => run_res(e_ctl(13, 0, 0, &mut o), &o, &[], &[]),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> RRes<Ast> {
    stmt_to_optb_ast_bounded(stmt, 1024)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn store_world_prog_to_optb_ast(p: &StoreWorldSsaProgram) -> RRes<Ast> {
    let body = store_world_stmt_to_optb_ast(p.body())?;
    let mut b = [Op::Nop; OPS_CAP];
    run_res(
        e_prg(
            p.num_slots() as u64,
            p.frame_bytes() as u64,
            p.ret_slot() as u64,
            p.entry_pre().has_world_token,
            &mut b,
        ),
        &b,
        &[],
        &[body],
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn store_world_entry_pre_to_optb_ast(p: &StoreWorldEntryPre) -> RRes<Ast> {
    let mut wt: Vec<(usize, usize, u64, u64)> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= p.writable_tables@.len(), decreases p.writable_tables@.len() - i))]
    while i < p.writable_tables.len() {
        let t = &p.writable_tables[i];
        wt.push((t.ptr_arg, t.cap_arg, t.elem_stride, t.max_cap));
        i = i + 1;
    }
    let mut b = [Op::Nop; OPS_CAP];
    run_res(
        e_pre(
            p.readable_const.as_slice(),
            p.writable_const.as_slice(),
            p.readable_slices.as_slice(),
            wt.as_slice(),
            p.arg_bounds.as_slice(),
            p.has_world_token,
            &mut b,
        ),
        &b,
        &[],
        &[],
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_store_world_pcc_sound_stmt_ast(
    p: &str,
    e: &str,
    a: &str,
    l: ArtifactByteListLayout,
    s: u64,
) -> Ast {
    sw_ast(p, e, a, a, l, s, None)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_store_world_linked_pcc_sound_stmt_ast(
    p: &str,
    e: &str,
    ca: &str,
    a: &str,
    l: ArtifactByteListLayout,
    s: u64,
    g: &ValidatedLinkedGraph,
) -> Ast {
    sw_ast(p, e, ca, a, l, s, Some(g))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_regalloc_linked_stmt_ast(
    _a: &str,
    _b: &str,
    _c: &str,
    _l: ArtifactByteListLayout,
) -> RRes<Ast> {
    match validate_option_b_theorem_shape(Sh::RegAllocLinked) {
        Ok(()) => {}
        Err(e) => return Err(me(map_se(e))),
    }
    Err(me(Sce::RegAllocLinkedQuarantined))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_store_world_prog_eq_companion_ast(
    prog: &str,
    parsed: &StoreWorldSsaProgram,
) -> RRes<Ast> {
    let pa = store_world_prog_to_optb_ast(parsed)?;
    let mut b = [Op::Nop; OPS_CAP];
    run_res(e_peq(&mut b), &b, &[prog], &[pa])
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_store_world_nonvacuous_companion_ast(pre: &str, ms: u64) -> Ast {
    let mut b = [Op::Nop; OPS_CAP];
    match e_nv(ms, &mut b) {
        Ok(k) if k <= b.len() => run_ops(&b[0..k], &[pre], &[]),
        _ => c("False"),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_consumer_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
) -> RRes<ConsumerBuiltObligation> {
    build_obl_inner(spec, None)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_consumer_linked_store_world_obligation(
    spec: &ConsumerStoreWorldSpec<'_>,
    c_def: &str,
    g: &ValidatedLinkedGraph,
) -> RRes<ConsumerBuiltObligation> {
    build_obl_inner(spec, Some((c_def, g)))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn build_obl_inner(
    s: &ConsumerStoreWorldSpec<'_>,
    linked: Option<(&str, &ValidatedLinkedGraph)>,
) -> RRes<ConsumerBuiltObligation> {
    let ConsumerStoreWorldSpec {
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
    let cb = decode_hex_32(ps.ssa_blake3(), "ssa")?;
    let (co, lg) = match linked {
        Some((x, y)) => (Some(x), Some(y)),
        None => (None, None),
    };
    let ct = match pbm_i {
        OptionBProgBindingMode::DirectExactDef => None,
        OptionBProgBindingMode::CompanionProgEq { theorem_name: t } => Some(t.as_str()),
    };
    let (lg_len, lg_stack, lg_ssa_ok, lg_img_ok, lg_cc_ok) = match lg {
        Some(g) => (
            g.direct_callees().len(),
            g.composed_stack_bytes(),
            noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&g.caller_ssa_blake3(), &cb),
            noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&g.linked_image_blake3(), &ab)
                && g.linked_image_len() == al,
            noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&g.caller_code_blake3(), &ab)
                && g.caller_code_len() == al,
        ),
        None => (0usize, 0u64, true, true, true),
    };
    let co_eq_ad = match co {
        Some(x) => x == ad,
        None => false,
    };
    let ct_str = match ct {
        Some(x) => x,
        None => "",
    };
    let co_str = match co {
        Some(x) => x,
        None => "",
    };
    let w: Sbw = match v_stmt_p(
        [
            tn.as_bytes(),
            ad.as_bytes(),
            pd.as_bytes(),
            ed.as_bytes(),
            nv.as_bytes(),
            ct_str.as_bytes(),
            co_str.as_bytes(),
        ],
        [al, lg_len],
        [ms, lg_stack],
        [
            lay.is_chunked(),
            ct.is_some(),
            linked.is_some(),
            co_eq_ad,
            lg_ssa_ok,
            lg_img_ok,
            lg_cc_ok,
            bs.is_some(),
        ],
    ) {
        Ok(v) => v,
        Err(e) => return Err(ce(e)),
    };
    let ch = w.is_chunked();
    let msw = w.max_stack_bytes();
    let mut defs: Vec<OptionBExpectedDef> = Vec::new();
    defs.push(bd(ad.to_owned(), ch, ab, w.artifact_len()));
    defs.push(df(
        ed.to_owned(),
        false,
        store_world_entry_pre_to_optb_ast(ps.entry_pre())?,
    ));
    match ct {
        None => defs.push(df(pd.to_owned(), false, store_world_prog_to_optb_ast(ps)?)),
        Some(t) => defs.push(df(
            t.to_owned(),
            true,
            build_store_world_prog_eq_companion_ast(pd, ps)?,
        )),
    }
    let mut nv_buf = [Op::Nop; OPS_CAP];
    let nv_ast = run_res(e_nv(msw, &mut nv_buf), &nv_buf, &[ed], &[])?;
    defs.push(df(nv.to_owned(), true, nv_ast));
    if let Some((cdef, g)) = linked {
        if w.requires_caller_def() {
            defs.push(bd(
                cdef.to_owned(),
                ch,
                g.caller_code_blake3(),
                g.caller_code_len(),
            ));
        }
        let mut ops = [Op::Nop; OPS_CAP];
        let cs = g.direct_callees();
        let mut ci: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= cs@.len(), decreases cs@.len() - ci))]
        while ci < cs.len() {
            let lc = &cs[ci];
            let id = lc.lean_linked_callee_ident();
            let pb = lc.placed_bytes_blake3();
            let pl = match v_callee_emit(
                id.as_bytes(),
                lc.kind().canonical_tag(),
                lc.target_offset(),
                lc.placed_bytes().len(),
                &mut ops,
            ) {
                Ok(v) => v,
                Err(e) => return Err(ce(e)),
            };
            let bdef = concat_strs(&[id, ".bytes"]);
            let h = hex32(&pb);
            let sn = concat_strs(&[id, ".sound"]);
            defs.push(bd(bdef.clone(), false, pb, pl.placed_bytes_len));
            if pl.needs_sound_companion {
                let mut k1_buf = [Op::Nop; OPS_CAP];
                let k1_ast = run_res(
                    e_k1(&mut k1_buf),
                    &k1_buf,
                    &[h.as_str(), bdef.as_str()],
                    &[],
                )?;
                defs.push(df(sn.clone(), true, k1_ast));
            }
            let op_end = if pl.op_count <= ops.len() {
                pl.op_count
            } else {
                ops.len()
            };
            defs.push(df(
                id.to_owned(),
                false,
                run_ops(
                    &ops[0..op_end],
                    &[h.as_str(), bdef.as_str(), sn.as_str()],
                    &[],
                ),
            ));
            ci = ci + 1;
        }
    }
    let (da, has_c) = ltab(lg);
    let snm: Option<String> = match bs {
        Some(pin) => {
            let nm = pin.definition_name();
            defs.push(OptionBExpectedDef::new(
                nm.clone(),
                OptionBExpectedDefValue::BehavioralSpecAstDigest {
                    expected_ast_blake3: pin.expected_ast_blake3,
                },
            ));
            Some(nm)
        }
        None => None,
    };
    let snm_ref = match &snm {
        Some(x) => x.as_str(),
        None => "",
    };
    let co_or_ad = match co {
        Some(x) => x,
        None => ad,
    };
    let mut snd_buf = [Op::Nop; OPS_CAP];
    let ast = run_res(
        e_snd(ch, has_c, w.is_spec_verified(), msw, &mut snd_buf),
        &snd_buf,
        &[pd, ed, co_or_ad, ad, snm_ref],
        &da,
    )?;
    let depth = if w.depth_tag() == DEPTH_SV {
        VerificationDepth::SpecVerified
    } else {
        VerificationDepth::CompilationVerified
    };
    Ok(ConsumerBuiltObligation(
        OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3: cb,
            artifact_blake3: ab,
            theorem_name: tn.to_owned(),
            expected_defs: defs,
        },
        ast,
        depth,
        msw,
    ))
}
