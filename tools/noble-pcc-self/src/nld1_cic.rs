use alloc::borrow::ToOwned;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::{format, vec, vec::Vec};

use noble_pcc_elf_core::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use noble_pcc_elf_core::lean_kernel_ind_core::driver::{
    CicExprKind, CicExprNode, DriverDeclKind, DriverLimits, VerifiedDeltaReceipt,
};
use noble_pcc_elf_core::lean_kernel_level_core::{level_node_zero, LevelNode, LevelNodeKind};
use noble_pcc_elf_core::nld1_nfat_core::MAX_NLD1_WIRE_BYTES;
use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::{
    DecodedNld1ExprEntry, DeltaNameEntry,
};
use noble_pcc_elf_core::tcb_parsers::pcc_self_cic_core::{
    self as cic, PccCodeDecodeHost, PccExprArena, PccLetFrame, PccLowerHost, PccSelfCicError,
    PccSelfDeclStep, PccSelfRawDecl, PccSelfRawExpr,
};
use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::Nld1StreamDecoder;

use crate::types::{deny, AdmitError, AdmitErrorKind, ExpectedStatement, MinimalBaseCheckpoint};

pub const GENESIS_MEANING_CLOSURE_DOMAIN: &[u8] = b"noble-genesis-meaning-closure/v1";

pub struct DecodedNld1 {
    pub base_closure_blake3: [u8; 32],
    pub base_decl_count: u32,
    strings: Vec<String>,
    names_rendered: Vec<String>,
    name_tags: Vec<u8>,
    levels: Vec<LevelNode>,
    exprs: Vec<PccSelfRawExpr>,
    const_us: Vec<u32>,
    decl_lps: Vec<u32>,
    decls: Vec<PccSelfRawDecl>,
}

struct CodeDecodeHost<'a> {
    strings: &'a [String],
    frames: Vec<PccLetFrame>,
    work: Vec<(u32, u32, bool)>,
    out: Vec<u8>,
}
impl PccCodeDecodeHost for CodeDecodeHost<'_> {
    fn str_bytes(&self, str_idx: u32) -> &[u8] {
        self.strings[str_idx as usize].as_bytes()
    }
    fn push_let_frame(&mut self, frame: PccLetFrame) -> Result<u32, PccSelfCicError> {
        let id = u32::try_from(self.frames.len()).map_err(|_| PccSelfCicError::CodeByteInvalid)?;
        self.frames.push(frame);
        Ok(id)
    }
    fn get_let_frame(&self, idx: u32) -> Option<PccLetFrame> {
        self.frames.get(idx as usize).copied()
    }
    fn push_work(&mut self, eid: u32, env: u32, chunked: bool) {
        self.work.push((eid, env, chunked));
    }
    fn pop_work(&mut self) -> Option<(u32, u32, bool)> {
        self.work.pop()
    }
    fn push_out_byte(&mut self, b: u8) {
        self.out.push(b);
    }
    fn out_len(&self) -> usize {
        self.out.len()
    }
}

struct LowerCtx<'a> {
    names_rendered: &'a [String],
    name_to_id: &'a BTreeMap<String, u32>,
    base_levels: &'a [LevelNode],
    decl_type_by_id: BTreeMap<u32, u32>,
    sort_cache: BTreeMap<u32, u32>,
    intern: BTreeMap<(u8, u32, u32, u32), u32>,
    delta_levels: Vec<LevelNode>,
    exprs: Vec<CicExprNode>,
    max_total_exprs: usize,
    map_eid: Vec<Option<u32>>,
    work: Vec<(u32, bool)>,
}
impl PccExprArena for LowerCtx<'_> {
    fn expr_slice(&self) -> &[CicExprNode] {
        &self.exprs
    }
    fn expr_get(&self, idx: usize) -> Option<CicExprNode> {
        self.exprs.get(idx).copied()
    }
    fn expr_push(&mut self, node: CicExprNode) -> Result<u32, PccSelfCicError> {
        if self.exprs.len() >= self.max_total_exprs {
            return Err(PccSelfCicError::LowerFailed);
        }
        let id = u32::try_from(self.exprs.len()).map_err(|_| PccSelfCicError::LowerFailed)?;
        self.exprs.push(node);
        Ok(id)
    }
}
impl PccLowerHost for LowerCtx<'_> {
    fn expr_slice(&self) -> &[CicExprNode] {
        &self.exprs
    }
    fn expr_push_raw(&mut self, node: CicExprNode) -> Result<u32, PccSelfCicError> {
        self.expr_push(node)
    }
    fn intern_or_push(&mut self, node: CicExprNode) -> Result<u32, PccSelfCicError> {
        let key = (node.kind as u8, node.a, node.b, node.c);
        if let Some(&id) = self.intern.get(&key) {
            return Ok(id);
        }
        let id = self.expr_push(node)?;
        self.intern.insert(key, id);
        Ok(id)
    }
    fn delta_lvls_len(&self) -> Result<u32, PccSelfCicError> {
        u32::try_from(self.delta_levels.len()).map_err(|_| PccSelfCicError::LowerFailed)
    }
    fn level_get(&self, lvl_id: u32) -> Option<LevelNode> {
        let idx = lvl_id as usize;
        if idx < self.base_levels.len() {
            Some(self.base_levels[idx])
        } else {
            self.delta_levels.get(idx - self.base_levels.len()).copied()
        }
    }
    fn find_succ_lvl(&self, inner: u32) -> Option<u32> {
        cic::pcc_self_find_succ_lvl(self.base_levels, &self.delta_levels, inner)
    }
    fn push_delta_lvl(&mut self, node: LevelNode) -> Result<u32, PccSelfCicError> {
        let total = self
            .base_levels
            .len()
            .checked_add(self.delta_levels.len())
            .ok_or(PccSelfCicError::LowerFailed)?;
        let id = u32::try_from(total).map_err(|_| PccSelfCicError::LowerFailed)?;
        self.delta_levels.push(node);
        Ok(id)
    }
    fn sort_cache_get(&self, lvl_id: u32) -> Option<u32> {
        self.sort_cache.get(&lvl_id).copied()
    }
    fn sort_cache_set(&mut self, lvl_id: u32, expr_id: u32) {
        self.sort_cache.insert(lvl_id, expr_id);
    }
    fn map_eid_get(&self, eid: u32) -> Option<u32> {
        self.map_eid.get(eid as usize).copied().flatten()
    }
    fn map_eid_set(&mut self, eid: u32, id: u32) {
        self.map_eid[eid as usize] = Some(id);
    }
    fn lookup_const(&self, name_idx: u32) -> Option<(u32, u32)> {
        let cid = *self
            .name_to_id
            .get(&self.names_rendered[name_idx as usize])?;
        Some((cid, *self.decl_type_by_id.get(&cid)?))
    }
    fn lookup_proj_tid(&self, name_idx: u32) -> Option<u32> {
        self.name_to_id
            .get(&self.names_rendered[name_idx as usize])
            .copied()
    }
    fn push_lower_work(&mut self, eid: u32, ready: bool) {
        self.work.push((eid, ready));
    }
    fn pop_lower_work(&mut self) -> Option<(u32, bool)> {
        self.work.pop()
    }
}

fn pt(msg: impl Into<String>) -> AdmitError {
    AdmitError::new(AdmitErrorKind::ProofTampered, msg)
}
fn rf(msg: impl Into<String>) -> AdmitError {
    AdmitError::new(AdmitErrorKind::ReplayFailed, msg)
}
fn cb(msg: impl Into<String>) -> AdmitError {
    AdmitError::new(AdmitErrorKind::CodeBindingMismatch, msg)
}

pub fn verify_nld1_permitted_axioms(decoded: &DecodedNld1) -> Result<u8, AdmitError> {
    let mut mask = 0u8;
    for d in &decoded.decls {
        let name = decoded.names_rendered[d.name_idx as usize].as_str();
        mask |= cic::pcc_self_validate_delta_decl_policy(
            *d,
            name.as_bytes(),
            decoded.name_tags[d.name_idx as usize],
            &decoded.decl_lps,
            &decoded.levels,
            &decoded.exprs,
            &decoded.const_us,
            &decoded.name_tags,
            (true, true, true, true, true),
            false,
        )
        .map_err(|why| rf(format!("axiom `{name}`: {why}")))?;
    }
    Ok(mask)
}

fn check_decl_acyclic(
    decls: &[PccSelfRawDecl],
    exprs: &[PccSelfRawExpr],
    names_rendered: &[String],
    name_hashes: &[[u8; 32]],
) -> Result<(), AdmitError> {
    let n = decls.len();
    let name_map: BTreeMap<[u8; 32], usize> = decls
        .iter()
        .enumerate()
        .map(|(i, d)| (name_hashes[d.name_idx as usize], i))
        .collect();
    let (mut adj_offsets, mut adj_edges) = (Vec::with_capacity(n + 1), Vec::new());
    adj_offsets.push(0);
    for (d_idx, d) in decls.iter().enumerate() {
        if cic::pcc_self_is_value_decl_kind(d.kind) {
            let mut stack = vec![d.type_expr];
            if let Some(v) = d.value_expr {
                stack.push(v);
            }
            let mut seen = vec![false; exprs.len()];
            while let Some(e) = stack.pop() {
                if core::mem::replace(&mut seen[e as usize], true) {
                    continue;
                }
                if let PccSelfRawExpr::Const {
                    name,
                    us_start: _,
                    us_len: _,
                } = exprs[e as usize]
                {
                    let rendered = names_rendered[name as usize].as_str();
                    if cic::pcc_self_is_forbidden_native(rendered.as_bytes()) {
                        return Err(rf(format!("forbidden `{rendered}`")));
                    }
                    if let Some(&tgt) = name_map.get(&name_hashes[name as usize]) {
                        if cic::pcc_self_is_value_decl_kind(decls[tgt].kind) {
                            if tgt == d_idx {
                                return Err(rf("self-referential NLD1 cycle"));
                            }
                            adj_edges.push(tgt);
                        }
                    }
                }
                let (ch, cnt) = cic::pcc_self_expr_children(exprs[e as usize]);
                stack.extend_from_slice(&ch[..cnt]);
            }
        }
        adj_offsets.push(adj_edges.len());
    }
    let (mut colors, mut dfs_u, mut dfs_ei) = (vec![0u8; n], vec![0usize; n], vec![0usize; n]);
    cic::pcc_self_check_csr_acyclic(
        n,
        &adj_offsets,
        &adj_edges,
        &mut colors,
        &mut dfs_u,
        &mut dfs_ei,
    )
    .map_err(|_| rf("NLD1 decl cycle"))
}

pub fn decode_nld1_wire(wire: &[u8]) -> Result<DecodedNld1, AdmitError> {
    let mut dec = Nld1StreamDecoder::open(wire, MAX_NLD1_WIRE_BYTES)
        .map_err(|e| pt(format!("NLD1 hdr: {e:?}")))?;
    let (sl, nl, ll, el, dc) = dec.lens();
    let (mut strings, mut spans) = (
        Vec::with_capacity(dec.cap(sl)),
        Vec::with_capacity(dec.cap(sl)),
    );
    for _ in 0..sl {
        let (sp, sb) = dec
            .next_str_bytes()
            .map_err(|e| pt(format!("str: {e:?}")))?;
        strings.push(
            core::str::from_utf8(sb)
                .map_err(|_| pt("bad UTF-8"))?
                .to_owned(),
        );
        spans.push(sp);
    }
    dec.mark(0);

    let mut depths = Vec::<u16>::with_capacity(dec.cap(nl));
    let (mut names_rendered, mut name_tags, mut name_hashes) =
        (vec![String::new()], vec![0u8], vec![[0u8; 32]]);
    let mut total_name_bytes: usize = 0;
    for i in 1..=nl {
        let (entry, dep) = dec
            .next_name(i, &spans, &depths)
            .map_err(|e| pt(format!("{e:?}")))?;
        depths.push(dep);
        let (plen, slen) = match entry {
            DeltaNameEntry::Str { parent, str_idx } => (
                names_rendered[parent as usize].len(),
                strings[str_idx as usize].len(),
            ),
            DeltaNameEntry::Num { parent, val: _ } => (names_rendered[parent as usize].len(), 0),
        };
        total_name_bytes =
            cic::pcc_self_check_rendered_name_cap(entry, plen, slen, total_name_bytes)
                .map_err(|_| pt("rendered name cap"))?;
        let rendered = match entry {
            DeltaNameEntry::Str { parent, str_idx } if parent == 0 => {
                strings[str_idx as usize].clone()
            }
            DeltaNameEntry::Str { parent, str_idx } => {
                format!(
                    "{}.{}",
                    names_rendered[parent as usize], strings[str_idx as usize]
                )
            }
            DeltaNameEntry::Num { parent, val } if parent == 0 => format!("#{val}"),
            DeltaNameEntry::Num { parent, val } => {
                format!("{}.#{val}", names_rendered[parent as usize])
            }
        };
        name_tags.push(cic::pcc_self_classify_known_name(rendered.as_bytes()));
        name_hashes.push(blake3_hash_256(rendered.as_bytes()));
        names_rendered.push(rendered);
    }
    dec.mark(1);

    depths.clear();
    let mut levels = Vec::with_capacity(dec.cap(ll));
    for i in 1..=ll {
        let (lv, dep) = dec
            .next_level(i, &depths)
            .map_err(|e| pt(format!("{e:?}")))?;
        depths.push(dep);
        levels.push(cic::pcc_self_convert_delta_level(lv));
    }
    dec.mark(2);

    depths.clear();
    let (mut exprs, mut const_us) = (Vec::with_capacity(dec.cap(el)), Vec::new());
    for i in 1..=el {
        let (raw, dep) = dec
            .next_expr(i, &spans, &depths)
            .map_err(|e| pt(format!("{e:?}")))?;
        depths.push(dep);
        let ulen = match raw {
            DecodedNld1ExprEntry::ConstHeader(_, n) => n,
            _ => 0,
        };
        let (us_start, _, new_len) =
            cic::pcc_self_checked_span_u32(const_us.len(), ulen).map_err(|_| pt("const_us ovf"))?;
        if ulen > 0 {
            const_us.resize(new_len, 0u32);
            dec.read_idxs(ulen, 0, ll, false, &mut const_us[us_start as usize..])
                .map_err(|e| pt(format!("const lvls: {e:?}")))?;
        }
        exprs.push(cic::pcc_self_convert_nld1_expr(raw, us_start).ok_or_else(|| pt("expr ovf"))?);
    }
    dec.mark(3);

    let (mut decls, mut decl_lps, mut seen_decls) =
        (Vec::with_capacity(dec.cap(dc)), Vec::new(), BTreeSet::new());
    for _ in 0..dc {
        let (kt, ekind, name_idx, lp_len) =
            dec.next_decl_head().map_err(|e| pt(format!("{e:?}")))?;
        if !seen_decls.insert(name_hashes[name_idx as usize]) {
            return Err(pt("duplicate decl"));
        }
        let (lp_start_u32, lp_len_u32, new_lps) =
            cic::pcc_self_checked_span_u32(decl_lps.len(), lp_len)
                .map_err(|_| pt("decl_lps ovf"))?;
        decl_lps.resize(new_lps, 0u32);
        dec.read_idxs(lp_len, 1, nl, false, &mut decl_lps[lp_start_u32 as usize..])
            .map_err(|e| pt(format!("lps: {e:?}")))?;
        let drec = cic::pcc_self_decode_decl_record(
            &mut dec,
            kt,
            ekind,
            name_idx,
            lp_start_u32,
            lp_len_u32,
            nl,
        )
        .map_err(|e| match e {
            PccSelfCicError::UnpinnedNested => rf("unpinned num_nested != 0"),
            _ => pt("decl tail"),
        })?;
        decls.push(drec);
    }
    let w = dec
        .finish(true)
        .map_err(|e| pt(format!("trailing bytes: {e:?}")))?;
    check_decl_acyclic(&decls, &exprs, &names_rendered, &name_hashes)?;
    Ok(DecodedNld1 {
        base_closure_blake3: w.base_closure_blake3(),
        base_decl_count: w.base_decl_count(),
        strings,
        names_rendered,
        name_tags,
        levels,
        exprs,
        const_us,
        decl_lps,
        decls,
    })
}

fn tbl_bytes(tbl: &[String], idx: u32) -> Result<&[u8], AdmitError> {
    tbl.get(idx as usize)
        .map(String::as_bytes)
        .ok_or_else(|| pt("table index OOB"))
}

pub fn compute_canonical_expr_blake3(
    decoded: &DecodedNld1,
    eid: u32,
) -> Result<[u8; 32], AdmitError> {
    if (eid as usize) >= decoded.exprs.len() {
        return Err(pt("canonical expr index OOB"));
    }
    let mut lm = Vec::with_capacity(decoded.levels.len() + 1);
    lm.push(blake3_hash_256(b"noble-pcc-self-lvl/v1\0\0"));
    for &n in &decoded.levels {
        let pb = if matches!(n.kind, LevelNodeKind::Param) {
            tbl_bytes(&decoded.names_rendered, n.a)?
        } else {
            &[]
        };
        lm.push(cic::pcc_self_hash_level_node(n, pb, &lm).map_err(|_| pt("level hash OOB"))?);
    }
    let mut em: Vec<[u8; 32]> = Vec::with_capacity(eid as usize + 1);
    for &ex in &decoded.exprs[..=eid as usize] {
        let nb = cic::pcc_self_expr_name_idx(ex)
            .map_or(Ok(&[][..]), |ni| tbl_bytes(&decoded.names_rendered, ni))?;
        let sb = cic::pcc_self_expr_str_idx(ex)
            .map_or(Ok(&[][..]), |si| tbl_bytes(&decoded.strings, si))?;
        em.push(
            cic::pcc_self_hash_expr_node(ex, &decoded.const_us, nb, sb, &lm, &em)
                .map_err(|_| pt("expr hash OOB"))?,
        );
    }
    Ok(em[eid as usize])
}

/// Extracts `(decoded_code_bytes, thm_references_code_def, meaning_closure_blake3)` from a
/// decoded `NLD1` delta for `(target_root, code_def_name)`.
pub fn extract_genesis_code_binding(
    base: &MinimalBaseCheckpoint,
    decoded: &DecodedNld1,
    target_root: &str,
    code_def_name: &str,
) -> Result<(Vec<u8>, bool, [u8; 32]), AdmitError> {
    let delta_by_name: BTreeMap<&str, &PccSelfRawDecl> = decoded
        .decls
        .iter()
        .map(|d| (decoded.names_rendered[d.name_idx as usize].as_str(), d))
        .collect();
    let base_only: Vec<bool> = decoded
        .names_rendered
        .iter()
        .map(|s| base.base_decl_names.contains_key(s) && !delta_by_name.contains_key(s.as_str()))
        .collect();
    let code_decl = *delta_by_name
        .get(code_def_name)
        .ok_or_else(|| cb(format!("code def `{code_def_name}` absent")))?;
    let (val_eid, chunked) = cic::pcc_self_classify_code_def(
        *code_decl,
        &decoded.exprs,
        &decoded.const_us,
        &decoded.name_tags,
        &base_only,
    )
    .map_err(|_| cb(format!("invalid code def `{code_def_name}`")))?;
    let mut dhost = CodeDecodeHost {
        strings: &decoded.strings,
        frames: Vec::new(),
        work: Vec::new(),
        out: Vec::new(),
    };
    cic::pcc_self_decode_code_def_core(
        &mut dhost,
        &decoded.exprs,
        &decoded.const_us,
        &decoded.name_tags,
        &base_only,
        val_eid,
        chunked,
    )
    .map_err(|e| cb(format!("code def decode: {e:?}")))?;
    let target_decl = *delta_by_name
        .get(target_root)
        .ok_or_else(|| rf(format!("target_root `{target_root}` absent")))?;

    let mut closure = BTreeSet::<&str>::new();
    let mut code_referenced = false;
    let mut pending_exprs = vec![target_decl.type_expr];
    let mut pending_decls = Vec::<&str>::new();
    let mut seen_expr = vec![false; decoded.exprs.len()];
    loop {
        while let Some(root_e) = pending_exprs.pop() {
            let mut estack = vec![root_e];
            while let Some(e) = estack.pop() {
                if core::mem::replace(&mut seen_expr[e as usize], true) {
                    continue;
                }
                if let Some(ni) = cic::pcc_self_expr_name_idx(decoded.exprs[e as usize]) {
                    pending_decls.push(decoded.names_rendered[ni as usize].as_str());
                }
                let (ch, cnt) = cic::pcc_self_expr_children(decoded.exprs[e as usize]);
                estack.extend_from_slice(&ch[..cnt]);
            }
        }
        let Some(dname) = pending_decls.pop() else {
            break;
        };
        if dname == code_def_name {
            if !core::mem::replace(&mut code_referenced, true) {
                pending_exprs.push(code_decl.type_expr);
            }
            continue;
        }
        let Some(&decl) = delta_by_name.get(dname) else {
            continue;
        };
        if !closure.insert(dname) {
            continue;
        }
        pending_exprs.push(decl.type_expr);
        if let (DriverDeclKind::Def | DriverDeclKind::Opaque, Some(v)) =
            (decl.kind, decl.value_expr)
        {
            pending_exprs.push(v);
        }
    }

    let mut h = Blake3CoreHasher::new();
    let code_ty_b3 = compute_canonical_expr_blake3(decoded, code_decl.type_expr)?;
    cic::pcc_self_hash_meaning_closure_head(
        &mut h,
        code_def_name.as_bytes(),
        &code_ty_b3,
        closure.len() as u64,
    )
    .map_err(|_| pt("meaning closure head"))?;
    for dname in &closure {
        let decl = delta_by_name[dname];
        let (st, _, end) =
            cic::pcc_self_checked_span_u32(decl.lp_start as usize, decl.lp_len as usize)
                .map_err(|_| pt("lp range overflow"))?;
        let lps = decoded
            .decl_lps
            .get(st as usize..end)
            .ok_or_else(|| pt("lp range OOB"))?;
        cic::pcc_self_hash_meaning_closure_decl_head(
            &mut h,
            decoded.names_rendered[decl.name_idx as usize].as_bytes(),
            decl.kind,
            lps.len() as u64,
        )
        .map_err(|_| pt("meaning closure decl head"))?;
        for &lp in lps {
            cic::pcc_self_hash_lp_bytes(&mut h, decoded.names_rendered[lp as usize].as_bytes())
                .map_err(|_| pt("meaning closure lp"))?;
        }
        let ty_b3 = compute_canonical_expr_blake3(decoded, decl.type_expr)?;
        let val_b3 = match (decl.kind, decl.value_expr) {
            (DriverDeclKind::Def | DriverDeclKind::Opaque, Some(v)) => {
                Some(compute_canonical_expr_blake3(decoded, v)?)
            }
            _ => None,
        };
        cic::pcc_self_hash_meaning_closure_tail(&mut h, &ty_b3, val_b3.as_ref());
    }
    Ok((dhost.out, code_referenced, h.finalize()))
}

pub fn derive_genesis_meaning_closure_blake3(
    base: &MinimalBaseCheckpoint,
    spec_nld1_wire: &[u8],
    target_root: &str,
    code_def_name: &str,
) -> Result<[u8; 32], AdmitError> {
    let decoded = decode_nld1_wire(spec_nld1_wire)?;
    let (_, code_referenced, closure_b3) =
        extract_genesis_code_binding(base, &decoded, target_root, code_def_name)?;
    if !code_referenced {
        return deny(
            AdmitErrorKind::CodeNotReferenced,
            format!("spec target `{target_root}` does not reference `{code_def_name}`"),
        );
    }
    Ok(closure_b3)
}

pub(crate) fn replay_nld1_with_driver_decoded(
    base: &MinimalBaseCheckpoint,
    nld1_wire: &[u8],
    target_root: &str,
    expected_stmt: &ExpectedStatement,
    limits: DriverLimits,
    fuel: u32,
) -> Result<(VerifiedDeltaReceipt, [u8; 32], DecodedNld1), AdmitError> {
    if base.base_decl_names.contains_key(target_root) {
        return deny(
            AdmitErrorKind::MissingEmbeddedNld1,
            "target_root already in base checkpoint",
        );
    }
    let decoded = decode_nld1_wire(nld1_wire)?;
    let base_lvl_len =
        u32::try_from(base.base_levels.len()).map_err(|_| rf("base levels overflow"))?;
    let mut delta_levels = vec![level_node_zero(); decoded.levels.len()];
    cic::pcc_self_remap_delta_levels(&decoded.levels, base_lvl_len, &mut delta_levels)
        .map_err(|_| rf("delta level remap overflow"))?;
    let mut name_to_id = base.base_decl_names.clone();
    let mut next_id = base
        .base_decl_names
        .values()
        .copied()
        .max()
        .unwrap_or(0)
        .checked_add(1)
        .ok_or_else(|| rf("decl id overflow"))?;
    let mut delta_ids = Vec::with_capacity(decoded.decls.len());
    for d in &decoded.decls {
        let name = &decoded.names_rendered[d.name_idx as usize];
        if base.base_decl_names.contains_key(name) {
            return Err(rf(format!("delta shadows base `{name}`")));
        }
        name_to_id.insert(name.clone(), next_id);
        delta_ids.push(next_id);
        next_id = next_id
            .checked_add(1)
            .ok_or_else(|| rf("decl id overflow"))?;
    }
    let target_id = *name_to_id
        .get(target_root)
        .ok_or_else(|| rf("target_root missing"))?;
    let base_expr_len = base.base_exprs.len();
    let max_total_exprs = base_expr_len
        .saturating_add(limits.max_expr_nodes)
        .min(u32::MAX as usize);
    let (mut sort_cache, mut intern) = (BTreeMap::new(), BTreeMap::new());
    for (idx, e) in base.base_exprs.iter().enumerate() {
        let idx_u32 = u32::try_from(idx).map_err(|_| rf("base expr overflow"))?;
        intern.insert((e.kind as u8, e.a, e.b, e.c), idx_u32);
        if matches!(e.kind, CicExprKind::Sort)
            && (e.b as usize) < base.base_exprs.len()
            && e.b != idx_u32
        {
            sort_cache.insert(e.a, idx_u32);
        }
    }
    let decl_type_by_id = base
        .base_env
        .iter()
        .map(|d| (d.name, d.type_expr))
        .collect();
    let mut ctx = LowerCtx {
        names_rendered: &decoded.names_rendered,
        name_to_id: &name_to_id,
        base_levels: &base.base_levels,
        decl_type_by_id,
        sort_cache,
        intern,
        delta_levels,
        exprs: base.base_exprs.clone(),
        max_total_exprs,
        map_eid: vec![None; decoded.exprs.len()],
        work: Vec::new(),
    };
    let n = decoded.decls.len();
    let mut env = vec![cic::pcc_self_empty_decl_entry(); n];
    env.extend_from_slice(&base.base_env);

    let carriers = cic::pcc_self_has_base_carriers(
        &base.base_env,
        base.base_decl_names.get("Iff").copied(),
        base.base_decl_names.get("Eq").copied(),
        base.base_decl_names.get("Nonempty").copied(),
        base.base_decl_names.get("Quot").copied(),
        base.base_decl_names.get("Quot.mk").copied(),
    );
    let (mut witnesses, mut target_info, mut def_vals) =
        (Vec::with_capacity(n), None, Vec::<(u32, u32)>::new());
    for (idx, (d, &did)) in decoded.decls.iter().zip(delta_ids.iter()).enumerate() {
        let dname = decoded.names_rendered[d.name_idx as usize].as_str();
        let dname_b3 = blake3_hash_256(dname.as_bytes());
        let axiom_bit = cic::pcc_self_validate_delta_decl_policy(
            *d,
            dname.as_bytes(),
            decoded.name_tags[d.name_idx as usize],
            &decoded.decl_lps,
            &decoded.levels,
            &decoded.exprs,
            &decoded.const_us,
            &decoded.name_tags,
            carriers,
            true,
        )
        .map_err(|nm| rf(format!("forged base carrier `{nm}` on `{dname}`")))?;
        let type_id = cic::pcc_self_lower_expr_core(
            &mut ctx,
            &decoded.exprs,
            base_lvl_len,
            base.env_cfg,
            d.type_expr,
        )
        .map_err(|e| rf(format!("lower ty `{dname}`: {e:?}")))?;
        let val_id = match d.value_expr {
            Some(v) => Some(
                cic::pcc_self_lower_expr_core(
                    &mut ctx,
                    &decoded.exprs,
                    base_lvl_len,
                    base.env_cfg,
                    v,
                )
                .map_err(|e| rf(format!("lower val `{dname}`: {e:?}")))?,
            ),
            None => None,
        };
        let entry =
            cic::pcc_self_make_decl_entry(did, d.kind, d.lp_len, type_id, val_id, axiom_bit != 0);
        let witness = match cic::pcc_self_check_decl_or_begin_dep_app(
            &base.base_levels,
            &ctx.delta_levels,
            &ctx.exprs,
            &env[n - idx..],
            base.env_cfg,
            entry,
            dname_b3,
            axiom_bit,
            limits,
            fuel,
        )
        .map_err(|e| rf(format!("decl `{dname}`: {e:?}")))?
        {
            PccSelfDeclStep::Done(w) => w,
            PccSelfDeclStep::NeedDepApp {
                cod,
                arg_id,
                budget,
            } => {
                let mut sb = cic::PCC_MAX_SUBST_UNFOLD_STEPS;
                let cap0 = ctx.exprs.len();
                let (mut md, mut mv) = (vec![0u32; cap0], vec![u32::MAX; cap0]);
                let inst = cic::pcc_self_subst_bvar0_core(
                    &mut ctx, cod, arg_id, 0u32, 256u32, &mut sb, &mut md, &mut mv,
                )
                .map_err(|e| rf(format!("dep subst: {e:?}")))?;
                let cap1 = ctx.exprs.len();
                let (mut um1, mut um2) = (vec![u32::MAX; cap1], vec![u32::MAX; cap1]);
                let (u_inst, u_ty) = cic::pcc_self_dep_app_unfold_pair(
                    &mut ctx, &def_vals, inst, type_id, &mut sb, &mut um1, &mut um2,
                )
                .map_err(|e| rf(format!("dep unfold: {e:?}")))?;
                let raw_val = val_id.ok_or_else(|| rf("dep thm missing value"))?;
                cic::pcc_self_finish_dep_app_thm(
                    &base.base_levels,
                    &ctx.delta_levels,
                    &ctx.exprs,
                    &env[n - idx..],
                    base.env_cfg,
                    type_id,
                    raw_val,
                    u_inst,
                    u_ty,
                    budget,
                    did,
                    dname_b3,
                    fuel,
                )
                .map_err(|e| rf(format!("dep thm fin: {e:?}")))?
            }
        };
        if let (DriverDeclKind::Def, Some(v)) = (d.kind, val_id) {
            def_vals.push((did, v));
        }
        env[n - 1 - idx] = entry;
        ctx.decl_type_by_id.insert(did, type_id);
        if did == target_id {
            target_info = Some((
                matches!(d.kind, DriverDeclKind::Thm),
                d.lp_len == 0,
                d.type_expr,
            ));
        }
        witnesses.push(witness);
    }

    let (is_thm, level_params_empty, raw_ty) = target_info.ok_or_else(|| rf("target absent"))?;
    let stmt_b3 = compute_canonical_expr_blake3(&decoded, raw_ty)?;
    let target_name_b3 = blake3_hash_256(target_root.as_bytes());
    witnesses.reverse();
    let mut sorted_base_ids: Vec<u32> = base.base_decl_names.values().copied().collect();
    sorted_base_ids.sort_unstable();
    delta_ids.sort_unstable();
    let delta_expr_len = ctx.exprs.len().saturating_sub(base_expr_len);
    let receipt = cic::pcc_self_finalize_delta_replay(
        &base.base_levels,
        &ctx.delta_levels,
        &ctx.exprs,
        &base.base_env,
        &env,
        base.env_cfg,
        target_id,
        &target_name_b3,
        is_thm,
        level_params_empty,
        &stmt_b3,
        expected_stmt.canonical_blake3(),
        &base.base_closure_blake3,
        &decoded.base_closure_blake3,
        u64::from(base.base_decl_count),
        u64::from(decoded.base_decl_count),
        &sorted_base_ids,
        &delta_ids,
        base.base_permitted_axiom_mask,
        &witnesses,
        limits,
        fuel,
        base_expr_len,
        delta_expr_len,
    )
    .map_err(|e| rf(format!("finalize replay: {e:?}")))?;
    Ok((receipt, stmt_b3, decoded))
}

pub fn replay_nld1_with_driver(
    base: &MinimalBaseCheckpoint,
    nld1_wire: &[u8],
    target_root: &str,
    expected_stmt: &ExpectedStatement,
    limits: DriverLimits,
    fuel: u32,
) -> Result<(VerifiedDeltaReceipt, [u8; 32]), AdmitError> {
    let (receipt, stmt_b3, _) =
        replay_nld1_with_driver_decoded(base, nld1_wire, target_root, expected_stmt, limits, fuel)?;
    Ok((receipt, stmt_b3))
}
