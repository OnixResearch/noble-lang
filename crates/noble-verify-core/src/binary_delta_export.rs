#![forbid(unsafe_code)]
use crate::{option_b_dag::*, recipe::*};
use core::fmt::{Display, Formatter, Result as Fr};
pub use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::*;
use noble_pcc_elf_core::{
    dag_scc_core::is_valid_delta_str_segment, nld1_nfat_core::NLD1_HEADER_PREFIX_BYTES,
};

define_coded_error!(BinaryDeltaError, k);
use {
    BinaryDeltaError as E, BinaryDeltaExport as Exp, BinaryDeltaHeader as Hdr, DeltaDecl as Ddcl,
    DeltaDeclDetail as Dd, DeltaNameEntry as Dn, DeltaRecRule as Drr, PinnedBaseProfile as Prof,
    ProducerLeanVersion as Ver, SemProfileId as Spid,
};
type R<T = ()> = Result<T, E>;
pub type DeltaRecRule = RecRule<u32>;
pub type DeltaDecl = Decl<u32>;
pub type DeltaDeclDetail = DeclDetail<u32>;

der_eq! {
    #[derive(PartialOrd, Ord)]
    pub enum DeltaExpr {
        BVar(u64),
        Sort(u32),
        Const { name: u32, us: V3 },
        App { fn_expr: u32, arg_expr: u32 },
        Lam { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
        ForallE { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
        LetE { decl_name: u32, ty: u32, val: u32, body: u32, nondep: B },
        NatLit(u32),
        StrLit(u32),
        Proj { type_name: u32, idx: u64, struct_expr: u32 },
    }
    #[derive(PartialOrd, Ord)]
    pub struct SemProfileId(String);
}

sealed_record! {
    pub struct BinaryDeltaExport(
        0 cref header: Hdr,
        1 copy wire_bytes_len: U,
        2 ref strings: V<String> => [String],
        3 ref names: V<Dn> => [Dn],
        4 ref levels: V<DeltaLevel> => [DeltaLevel],
        5 ref exprs: V<DeltaExpr> => [DeltaExpr],
        6 ref decls: V<Ddcl> => [Ddcl],
    )
}
delegate_getters!(BinaryDeltaExport => 0 {
    copy base_closure_blake3: B3,
    copy base_decl_count: u32,
    copy delta_decl_count: u32,
    copy delta_payload_blake3: B3,
});

impl From<BinaryDeltaTableCoreError> for E {
    fn from(e: BinaryDeltaTableCoreError) -> Self {
        Self::ke(e.error_code())
    }
}

impl Exp {
    pub fn display_name(&self, mut idx: u32) -> String {
        let mut ch = V::with_capacity(8);
        for _ in 0..=MAX_DELTA_RECURSION_DEPTH {
            let Some(&e) = idx.checked_sub(1).and_then(|j| self.3.get(j as U)) else {
                break;
            };
            ch.push(e);
            idx = match e {
                Dn::Str { parent, str_idx: _ } | Dn::Num { parent, val: _ } => parent,
            };
        }
        seg_fmt(ch.into_iter().rev().map(|e| match e {
            Dn::Str { parent: _, str_idx } => {
                (1, self.2.get(str_idx as U).map_or("", String::as_str), 0)
            }
            Dn::Num { parent: _, val } => (2, "", val),
        }))
    }
}

pub fn compute_base_closure_blake3(dag: &Dag, base_names: &S<String>) -> R<B3> {
    const EF: &str = E_DELTA_ENCODE_FAILED;
    let n2i: M<String, u32> = dag
        .decl_order()
        .iter()
        .filter_map(|&nm| {
            let d = dag.names().display(nm);
            base_names.contains(&d).then_some((d, nm))
        })
        .collect();
    let (mut lm, mut em) = (M::new(), M::new());
    let mut dh = DH::new(
        dag,
        H::dom(NLD1_BASE_CLOSURE_DIGEST_DOMAIN),
        &mut lm,
        &mut em,
    );
    dh.1.u64(base_names.len() as u64);
    for ns in base_names {
        let d = dag.get_decl(n2i.get(ns).copied().k(EF)?).k(EF)?;
        dh.full(OPTB_BASE_DECL_DIGEST_DOMAIN, d.name, d, Dhm::Nld1Closure)
            .map_err(|e| E::new(EF, e.message))?;
    }
    Ok(dh.finish())
}

pub fn compute_payload_blake3(hdr64: &[u8], pay: &[u8]) -> B3 {
    blake3_slices(&[NLD1_PAYLOAD_DIGEST_DOMAIN.as_bytes(), &[0], hdr64, pay])
}

pub fn is_valid_name_segment(s: &str) -> B {
    is_valid_delta_str_segment(s.as_bytes())
}

fn idxs(b: &[u8], p: &mut U, n: U, lo: u32, hi: u32, ex: B) -> R<V3> {
    let mut out = V::with_capacity(n);
    for _ in 0..n {
        let (v, nx) = decode_nld1_idx(b, *p, lo, hi, ex)?;
        *p = nx;
        out.push(v);
    }
    Ok(out)
}

fn nz_list(b: &[u8], p: &mut U, nl: u32) -> R<V3> {
    let (n, nx) = decode_nld1_list_len(b, *p)?;
    *p = nx;
    idxs(b, p, n, 1, nl, false)
}

fn cap<T>(b: &[u8], p: U, n: u32) -> V<T> {
    V::with_capacity((n as U).min(b.len().saturating_sub(p)))
}

fn decode_tbl<T>(
    b: &[u8],
    p: &mut U,
    n: u32,
    mut step: impl FnMut(U, u32, &[u16]) -> R<(T, u16, U)>,
) -> R<(U, V<T>)> {
    let (st, mut out, mut ds) = (*p, cap(b, *p, n), cap(b, *p, n));
    for i in 1..=n {
        let (v, d, nx) = step(*p, i, &ds)?;
        *p = nx;
        ds.push(d);
        out.push(v);
    }
    Ok((st, out))
}

pub fn decode_binary_delta_export(b: &[u8]) -> R<Exp> {
    decode_binary_delta_export_with_limit(b, MAX_DELTA_WIRE_BYTES)
}

pub fn decode_binary_delta_export_with_limit(b: &[u8], max_b: U) -> R<Exp> {
    use {Dd as D, DecodedNld1ExprEntry as De, DeltaExpr::*, Ek::*};
    let (poff, tlen) = extract_nld1_envelope_bounds(b, max_b)?;
    let calc = compute_payload_blake3(&b[..NLD1_HEADER_PREFIX_BYTES], &b[poff..tlen]);
    let tw = verify_nld1_table_bounds_and_envelope(b, max_b, &calc)?;
    let (sl, nl, ll, el, dc) = tw.table_lens();
    let mut p = tw.header_len();
    let (mut spans, mut strings) = (cap::<Nld1ByteSpan>(b, p, sl), cap::<String>(b, p, sl));
    for _ in 0..sl {
        let (sp, nx) = decode_nld1_string_entry(b, p)?;
        let s = core::str::from_utf8(&b[sp.start..sp.start + sp.len]).k(E_DELTA_INVALID_UTF8)?;
        strings.push(s.to_string());
        spans.push(sp);
        p = nx;
    }
    let (se, names) = decode_tbl(b, &mut p, nl, |q, i, ds| {
        Ok(decode_nld1_name_entry(b, q, i, &spans, ds)?)
    })?;
    let (ne1, levels) = decode_tbl(b, &mut p, ll, |q, i, ds| {
        Ok(decode_nld1_level_entry(b, q, i, nl, ds)?)
    })?;
    let (le, exprs) = decode_tbl(b, &mut p, el, |q, i, ds| {
        let (raw, d, mut nx) = decode_nld1_expr_entry(b, q, i - 1, &spans, nl, ll, ds)?;
        let e = match raw {
            De::BVar(v) => BVar(v),
            De::Sort(l) => Sort(l),
            De::ConstHeader(name, n) => Const {
                name,
                us: idxs(b, &mut nx, n, 0, ll, false)?,
            },
            De::App(fn_expr, arg_expr) => App { fn_expr, arg_expr },
            De::Lam(binder_name, binder_info, ty, body) => Lam {
                binder_name,
                binder_info,
                ty,
                body,
            },
            De::ForallE(binder_name, binder_info, ty, body) => ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            },
            De::LetE(decl_name, ty, val, body, nondep) => LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            },
            De::NatLit(s) => NatLit(s),
            De::StrLit(s) => StrLit(s),
            De::Proj(type_name, idx, struct_expr) => Proj {
                type_name,
                idx,
                struct_expr,
            },
        };
        Ok((e, d, nx))
    })?;
    let (ee, mut decls, mut sn) = (p, cap(b, p, dc), S::new());
    let kinds = [Axiom, Def, Thm, Opaque, Quot, Ind, Ctor, Rec];
    let qks = [Qk::Type, Qk::Ctor, Qk::Lift, Qk::Ind];
    for _ in 0..dc {
        let (kt, name, lp_len, nx) = decode_nld1_decl_prefix(b, p, nl)?;
        p = nx;
        ck!(sn.insert(name), E_DELTA_DUPLICATE_DECL);
        let level_params = idxs(b, &mut p, lp_len, 1, nl, false)?;
        let (type_expr, nx) = decode_nld1_idx(b, p, 0, el, true)?;
        p = nx;
        let kind = kinds[kt as U];
        let (value_expr, detail) = match kind {
            Axiom => (None, D::Axiom),
            Thm | Opaque => {
                let (v, nx) = decode_nld1_idx(b, p, 0, el, true)?;
                p = nx;
                (Some(v), if kind == Thm { D::Thm } else { D::Opaque })
            }
            Def => {
                let (v, ht, h, nx) = decode_nld1_def_tail(b, p, el)?;
                p = nx;
                let hints = match ht {
                    HINT_TAG_OPAQUE => Rh::Opaque,
                    HINT_TAG_ABBREV => Rh::Abbrev,
                    _ => Rh::Regular(h),
                };
                (Some(v), D::Def { hints })
            }
            Quot => {
                let (qt, nx) = decode_nld1_quot_tail(b, p)?;
                p = nx;
                (
                    None,
                    D::Quot {
                        quot_kind: qks[qt as U],
                    },
                )
            }
            Ind => {
                let (num_params, num_indices, al, nx) = decode_nld1_ind_tail_prefix(b, p)?;
                p = nx;
                let all = idxs(b, &mut p, al, 1, nl, false)?;
                let ctors = nz_list(b, &mut p, nl)?;
                let (is_rec, is_reflexive, num_nested, nx) = decode_nld1_ind_tail_suffix(b, p)?;
                p = nx;
                (
                    None,
                    D::Ind {
                        num_params,
                        num_indices,
                        all,
                        ctors,
                        is_rec,
                        is_reflexive,
                        num_nested,
                    },
                )
            }
            Ctor => {
                let (induct, cidx, num_params, num_fields, nx) = decode_nld1_ctor_tail(b, p, nl)?;
                p = nx;
                (
                    None,
                    D::Ctor {
                        induct,
                        cidx,
                        num_params,
                        num_fields,
                    },
                )
            }
            Rec => {
                let all = nz_list(b, &mut p, nl)?;
                let (num_params, num_indices, num_motives, num_minors, k, rlen, nx) =
                    decode_nld1_rec_tail_mid(b, p)?;
                p = nx;
                let mut rules = V::with_capacity(rlen);
                for _ in 0..rlen {
                    let (ctor, nfields, rhs, nx) = decode_nld1_rec_rule(b, p, nl, el)?;
                    p = nx;
                    rules.push(Drr { ctor, nfields, rhs });
                }
                (
                    None,
                    D::Rec {
                        all,
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        rules,
                        k,
                    },
                )
            }
        };
        decls.push(Ddcl {
            name,
            kind,
            level_params,
            type_expr,
            value_expr,
            detail,
        });
    }
    verify_nld1_table_section_exhaustion(&tw, &[se, ne1, le, ee, p])?;
    let dec = Exp(
        tw.to_header(),
        b.len(),
        strings,
        names,
        levels,
        exprs,
        decls,
    );
    let mut sd = S::new();
    ck!(
        dec.6.iter().all(|d| sd.insert(dec.display_name(d.name))),
        E_DELTA_DUPLICATE_DECL
    );
    Ok(dec)
}

sealed_record! {
    #[derive(Copy, PartialOrd, Ord)]
    pub struct ProducerLeanVersion(0 copy major: u16, 1 copy minor: u16, 2 copy patch: u16)
}

impl Ver {
    pub const LEAN_4_35_0: Self = Self(
        MIN_PRODUCER_LEAN_MAJOR,
        MIN_PRODUCER_LEAN_MINOR,
        MIN_PRODUCER_LEAN_PATCH,
    );
    pub fn new(major: u16, minor: u16, patch: u16) -> R<Self> {
        let w = verify_producer_lean_version(major, minor, patch)?;
        Ok(Self(w.major(), w.minor(), w.patch()))
    }
    pub fn parse_strict(raw: &str) -> R<Self> {
        let w = parse_producer_lean_version_strict(raw.as_bytes())?;
        Ok(Self(w.major(), w.minor(), w.patch()))
    }
    pub fn meets_minimum(self, min: Self) -> B {
        producer_version_ge(self.0, self.1, self.2, min.0, min.1, min.2)
    }
}

impl Display for Ver {
    fn fmt(&self, f: &mut Formatter<'_>) -> Fr {
        write!(f, "{}.{}.{}", self.0, self.1, self.2)
    }
}

impl Spid {
    pub fn new(raw: impl Into<String>) -> R<Self> {
        let s = raw.into();
        validate_sem_profile_id(s.as_bytes())?;
        Ok(Self(s))
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl Display for Spid {
    fn fmt(&self, f: &mut Formatter<'_>) -> Fr {
        Display::fmt(&self.0, f)
    }
}

sealed_record! {
    pub struct PinnedBaseProfile(
        0 ref profile_id: Spid,
        1 copy min_producer_version: Ver,
        2 copy base_closure_blake3: B3,
        3 copy base_decl_count: u32,
    )
}

impl Prof {
    pub fn new(id: Spid, ver: Ver, bcb: B3, cnt: u32) -> R<Self> {
        let w = validate_pinned_base_profile(ver.0, ver.1, ver.2, &bcb, cnt)?;
        Ok(Self(id, Ver(w.major(), w.minor(), w.patch()), bcb, cnt))
    }
}

fn entry_desc(p: &Prof, off: U, len: U) -> BaseProfileAllowlistEntryDesc {
    BaseProfileAllowlistEntryDesc::of(off, len, p.1 .0, p.1 .1, p.1 .2, p.2, p.3)
}

sealed_record! {
    pub struct BaseProfileAllowlist(
        0 ref profiles: V<Prof> => [Prof],
        1 copy table_digest_blake3: B3,
    )
}
pub type BaseClosureProfileTable = BaseProfileAllowlist;

impl BaseProfileAllowlist {
    pub fn new(mut ps: V<Prof>) -> R<Self> {
        validate_base_profile_allowlist_len(ps.len())?;
        ps.sort_by(|a, b| a.0.cmp(&b.0));
        let (mut buf, mut ds, mut h) = (
            V::new(),
            V::with_capacity(ps.len()),
            H::dom(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN),
        );
        h.u64(ps.len() as u64);
        for p in &ps {
            let s = p.0.as_str();
            ds.push(entry_desc(p, buf.len(), s.len()));
            buf.extend_from_slice(s.as_bytes());
            h.ls(s).u16(p.1 .0).u16(p.1 .1).u16(p.1 .2).u(&p.2).u32(p.3);
        }
        let _w = verify_base_profile_allowlist(&buf, &ds)?;
        Ok(Self(ps, h.fin()))
    }
    pub fn get_by_profile_id(&self, id: &Spid) -> O<&Prof> {
        self.0
            .binary_search_by(|p| p.0.cmp(id))
            .ok()
            .map(|i| &self.0[i])
    }
    pub fn admit_delta(&self, d: &Exp, ver: Ver) -> R<&Prof> {
        let ds: V<_> = self.0.iter().map(|p| entry_desc(p, 0, 0)).collect();
        let idx = admit_delta_profile_index(
            &ds,
            &d.base_closure_blake3(),
            d.base_decl_count(),
            ver.0,
            ver.1,
            ver.2,
        )?;
        Ok(&self.0[idx])
    }
    pub fn admit_wire_bytes(&self, w: &[u8], ver: Ver) -> R<(Exp, &Prof)> {
        let d = decode_binary_delta_export(w)?;
        let p = self.admit_delta(&d, ver)?;
        Ok((d, p))
    }
}
