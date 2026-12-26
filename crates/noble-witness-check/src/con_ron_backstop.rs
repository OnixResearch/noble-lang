use crate::{npkg_v3::map_v3_err, req_wc, wc_getters, werr, WRes, WitnessCheckError};
use noble_pcc::release::option_b_sandbox::run_pinned_con_ron_ndjson_bytes;
use noble_verify_core::{binary_delta_export::*, npkg_v3_core::*, option_b_dag::*};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
type S = String;
type U = usize;
type O<T> = Option<T>;
type V<T> = Vec<T>;
pub const E_CON_RON_BACKSTOP_NOT_FOUND: &str = "E_CON_RON_BACKSTOP_NOT_FOUND";
pub const E_CON_RON_BACKSTOP_REJECTED: &str = "E_CON_RON_BACKSTOP_REJECTED";
pub const E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED: &str = "E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED";
pub const DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS: u64 = 120_000;
#[derive(Debug)]
pub struct ConRonVerifiedAdmitted<'a> {
    admitted: NpkgV3Admitted<'a>,
    con_ron_sha256: S,
    symbol_con_ron_decls: V<(S, U)>,
}
impl<'a> ConRonVerifiedAdmitted<'a> {
    pub const fn admitted(&self) -> &NpkgV3Admitted<'a> {
        &self.admitted
    }
    pub fn into_admitted(self) -> NpkgV3Admitted<'a> {
        self.admitted
    }
    wc_getters!(str [con_ron_sha256]; slice [symbol_con_ron_decls: (S, U)];);
}
fn rerr(m: impl std::fmt::Display) -> WitnessCheckError {
    werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, m.to_string())
}
fn emit(buf: &mut V<u8>, v: &Value) -> WRes {
    serde_json::to_writer(&mut *buf, v).map_err(rerr)?;
    buf.push(b'\n');
    Ok(())
}
fn gid(tbl: &[u64], i: u32) -> WRes<u64> {
    tbl.get(i as U).copied().ok_or_else(|| rerr("OOB"))
}
macro_rules! jd {
    (s $nm:expr, $lp:expr, $ty:expr $(, $k:literal : $v:expr)*) => {
        json!({ "name": $nm, "levelParams": $lp, "type": $ty, "isUnsafe": false $(, $k: $v)* })
    };
    ($nm:expr, $lp:expr, $ty:expr $(, $k:literal : $v:expr)*) => {
        json!({ "name": $nm, "levelParams": $lp, "type": $ty $(, $k: $v)* })
    };
}
fn find_con_ron_bin(explicit: O<&Path>) -> WRes<PathBuf> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    let mut dirs = vec![];
    let env = |k| {
        std::env::var_os(k)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    dirs.extend(env("NOBLE_LEAN_BIN_DIR"));
    if let Some(p) = env("NOBLE_TOOLCHAIN_DIR") {
        dirs.extend([p.join("bin"), p]);
    }
    if let Some(ps) = std::env::var_os("PATH") {
        dirs.extend(std::env::split_paths(&ps).filter(|p| !p.as_os_str().is_empty()));
    }
    dirs.into_iter()
        .map(|d| d.join("con-ron"))
        .find(|c| c.is_file())
        .ok_or_else(|| werr(E_CON_RON_BACKSTOP_NOT_FOUND, "con-ron"))
}
pub fn reconstruct_ndjson_from_base_and_nld1(base: &[u8], nld1: &[u8]) -> WRes<(V<u8>, U)> {
    use {DeltaDeclDetail as DD, DeltaExpr as DE, DeltaLevel as DL, DeltaNameEntry as DN};
    let dag = ExportDag::parse_ndjson(base, 64 << 20).map_err(rerr)?;
    let delta = decode_binary_delta_export(nld1).map_err(rerr)?;
    let mut mx = [0u64; 3];
    for t in std::str::from_utf8(base)
        .map_err(rerr)?
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
    {
        if let Some(o) = serde_json::from_str::<Value>(t).map_err(rerr)?.as_object() {
            for (k, s) in ["in", "il", "ie"].into_iter().zip(&mut mx) {
                *s = (*s).max(o.get(k).and_then(Value::as_u64).unwrap_or(0));
            }
        }
    }
    let mut out = V::with_capacity(base.len().saturating_add(nld1.len().saturating_mul(4)));
    out.extend_from_slice(base);
    if !out.ends_with(b"\n") {
        out.push(b'\n');
    }
    let (mut nids, mut lids, mut eids) = (
        vec![0u64],
        vec![0u64],
        V::with_capacity(delta.exprs().len()),
    );
    for (o, &e) in delta.names().iter().enumerate() {
        let id = mx[0] + 1 + o as u64;
        let (k, v) = match e {
            DN::Str { parent, str_idx } => {
                let s = delta
                    .strings()
                    .get(str_idx as U)
                    .ok_or_else(|| rerr("str"))?;
                ("str", json!({"pre": gid(&nids, parent)?, "str": s}))
            }
            DN::Num { parent, val } => ("num", json!({"pre": gid(&nids, parent)?, "i": val})),
        };
        emit(&mut out, &json!({"in": id, k: v}))?;
        nids.push(id);
    }
    for (o, &lv) in delta.levels().iter().enumerate() {
        let (id, gl) = (mx[1] + 1 + o as u64, |a| gid(&lids, a));
        let (k, v) = match lv {
            DL::Succ(a) => ("succ", json!(gl(a)?)),
            DL::Max(a, b) => ("max", json!([gl(a)?, gl(b)?])),
            DL::IMax(a, b) => ("imax", json!([gl(a)?, gl(b)?])),
            DL::Param(n) => ("param", json!(gid(&nids, n)?)),
        };
        emit(&mut out, &json!({"il": id, k: v}))?;
        lids.push(id);
    }
    let bi = |c: u8| {
        ["default", "implicit", "strictImplicit", "instImplicit"]
            .get(c as U)
            .copied()
            .unwrap_or("default")
    };
    let (ni, li, si) = (
        |x: u32| nids[x as U],
        |x: u32| lids[x as U],
        |x: u32| delta.strings()[x as U].as_str(),
    );
    for (o, ex) in delta.exprs().iter().enumerate() {
        let (id, ei) = (mx[2] + 1 + o as u64, |x: u32| eids[x as U]);
        let bnd = |n, b, ty, body| json!({"name": ni(n), "type": ei(ty), "body": ei(body), "binderInfo": bi(b)});
        let (k, v) = match *ex {
            DE::BVar(v) => ("bvar", json!(v)),
            DE::Sort(l) => ("sort", json!(li(l))),
            DE::NatLit(s) => ("natVal", json!(si(s))),
            DE::StrLit(s) => ("strVal", json!(si(s))),
            DE::Const { name, ref us } => (
                "const",
                json!({"name": ni(name), "us": us.iter().map(|&u| li(u)).collect::<V<_>>()}),
            ),
            DE::App { fn_expr, arg_expr } => {
                ("app", json!({"fn": ei(fn_expr), "arg": ei(arg_expr)}))
            }
            DE::Lam {
                binder_name: n,
                binder_info: b,
                ty,
                body,
            } => ("lam", bnd(n, b, ty, body)),
            DE::ForallE {
                binder_name: n,
                binder_info: b,
                ty,
                body,
            } => ("forallE", bnd(n, b, ty, body)),
            DE::LetE {
                decl_name: n,
                ty,
                val,
                body,
                nondep,
            } => (
                "letE",
                json!({"name": ni(n), "type": ei(ty), "value": ei(val), "body": ei(body), "nondep": nondep}),
            ),
            DE::Proj {
                type_name: tn,
                idx,
                struct_expr: se,
            } => (
                "proj",
                json!({"typeName": ni(tn), "idx": idx, "struct": ei(se)}),
            ),
        };
        emit(&mut out, &json!({"ie": id, k: v}))?;
        eids.push(id);
    }
    let (ei, mn, decls) = (
        |x: u32| eids[x as U],
        |xs: &[u32]| xs.iter().map(|&p| ni(p)).collect::<V<u64>>(),
        delta.decls(),
    );
    let (mut top, mut em) = (0usize, vec![false; decls.len()]);
    for (idx, d) in decls.iter().enumerate() {
        if em[idx] {
            continue;
        }
        let (nm, lp, ty) = (ni(d.name), mn(&d.level_params), ei(d.type_expr));
        let val = || d.value_expr.map(ei).ok_or_else(|| rerr("val"));
        let (dk, dv) = match &d.detail {
            DD::Axiom => ("axiom", jd!(nm, lp, ty)),
            DD::Def { hints } => {
                use ReducibilityHint as H;
                let h = match hints {
                    H::Opaque => json!("opaque"),
                    H::Abbrev => json!("abbrev"),
                    H::Regular(n) => json!({"regular": n}),
                };
                (
                    "def",
                    jd!(nm, lp, ty, "value": val()?, "hints": h, "safety": "safe", "all": [nm]),
                )
            }
            DD::Thm => ("thm", jd!(nm, lp, ty, "value": val()?, "all": [nm])),
            DD::Opaque => ("opaque", jd!(s nm, lp, ty, "value": val()?, "all": [nm])),
            DD::Quot { quot_kind } => {
                use QuotKind as Q;
                let ks = match quot_kind {
                    Q::Type => "type",
                    Q::Ctor => "ctor",
                    Q::Lift => "lift",
                    Q::Ind => "ind",
                };
                ("quot", jd!(nm, lp, ty, "kind": ks))
            }
            DD::Ind {
                num_params: _,
                num_indices: _,
                all,
                ctors: _,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } => {
                let (mut types, mut ctors, mut recs) = (vec![], vec![], vec![]);
                for (j, o) in decls.iter().enumerate() {
                    if em[j] {
                        continue;
                    }
                    let (onm, olp, oty) = (ni(o.name), mn(&o.level_params), ei(o.type_expr));
                    match &o.detail {
                        DD::Ind {
                            num_params: np,
                            num_indices: ni0,
                            all: oa,
                            ctors: oc,
                            is_rec: ir,
                            is_reflexive: ix,
                            num_nested: nn,
                        } if all.contains(&o.name) => types.push(jd!(
                            s onm, olp, oty, "numParams": np, "numIndices": ni0, "all": mn(oa),
                            "ctors": mn(oc), "numNested": nn, "isRec": ir, "isReflexive": ix
                        )),
                        DD::Ctor {
                            induct,
                            cidx,
                            num_params: np,
                            num_fields: nf,
                        } if all.contains(induct) => ctors.push(jd!(
                            s onm, olp, oty, "induct": ni(*induct), "cidx": cidx,
                            "numParams": np, "numFields": nf
                        )),
                        DD::Rec {
                            all: ra,
                            num_params: np,
                            num_indices: ni0,
                            num_motives: nmv,
                            num_minors: nmn,
                            rules,
                            k,
                        } if ra == all => {
                            let rj: V<_> = rules
                                .iter()
                                .map(|r| json!({"ctor": ni(r.ctor), "nfields": r.nfields, "rhs": ei(r.rhs)}))
                                .collect();
                            recs.push(jd!(
                                s onm, olp, oty, "all": mn(ra), "numParams": np, "numIndices": ni0,
                                "numMotives": nmv, "numMinors": nmn, "rules": rj, "k": k
                            ));
                        }
                        _ => continue,
                    }
                    em[j] = true;
                }
                if types.is_empty() || recs.is_empty() {
                    return Err(rerr("ind"));
                }
                (
                    "inductive",
                    json!({"types": types, "ctors": ctors, "recs": recs}),
                )
            }
            _ => return Err(rerr("orphan")),
        };
        em[idx] = true;
        top += 1;
        emit(&mut out, &json!({dk: dv}))?;
    }
    Ok((out, dag.top_level_decl_count().saturating_add(top)))
}
pub fn replay_ndjson_with_pinned_con_ron(
    raw: &[u8],
    exp: U,
    ov: O<&Path>,
    to_ms: u64,
    lbl: &str,
) -> WRes<(U, S)> {
    run_pinned_con_ron_ndjson_bytes(raw, exp, &find_con_ron_bin(ov)?, to_ms, lbl)
}
pub(crate) fn replay_v3_symbols_with_con_ron(
    s: &NpkgV3StructuralView<'_>,
    base: &[u8],
    ov: O<&Path>,
    to_ms: u64,
) -> WRes<(S, V<(S, U)>)> {
    let (mut ds, mut sha) = (vec![], S::new());
    for (sym, ent) in s.symbols().iter().zip(s.proof_entries().iter()) {
        let lbl = format!("{}@{}", sym.name(), sym.isa());
        let (full, exp) = reconstruct_ndjson_from_base_and_nld1(base, ent.nld1_slice())?;
        let (c, h) = replay_ndjson_with_pinned_con_ron(&full, exp, ov, to_ms, &lbl)?;
        sha = h;
        ds.push((lbl, c));
    }
    req_wc!(!ds.is_empty(), E_CON_RON_BACKSTOP_REJECTED, "empty");
    Ok((sha, ds))
}
pub fn verify_npkg_v3_with_con_ron_backstop<'a>(
    npkg: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    pol: &NpkgV3AdmissionPolicy<'_>,
    base: &[u8],
    ov: O<&Path>,
    to_ms: u64,
) -> WRes<ConRonVerifiedAdmitted<'a>> {
    let admitted = verify_npkg_v3_and_admit(npkg, auth, pol).map_err(map_v3_err)?;
    let (con_ron_sha256, symbol_con_ron_decls) =
        replay_v3_symbols_with_con_ron(admitted.view().structure(), base, ov, to_ms)?;
    Ok(ConRonVerifiedAdmitted {
        admitted,
        con_ron_sha256,
        symbol_con_ron_decls,
    })
}
