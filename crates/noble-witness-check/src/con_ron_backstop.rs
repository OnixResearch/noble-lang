use crate::{npkg_v3::map_v3_err, req_wc, wc_getters, werr, WRes, WitnessCheckError};
use noble_pcc::release::option_b_sandbox::run_pinned_con_ron_ndjson_bytes;
use noble_verify_core::{
    binary_delta_export::{
        decode_binary_delta_export, DeltaDeclDetail, DeltaExpr, DeltaLevel, DeltaNameEntry,
    },
    npkg_v3_core::{
        verify_npkg_v3_and_admit, NpkgV3AdmissionPolicy, NpkgV3Admitted, NpkgV3Auth,
        NpkgV3StructuralView,
    },
    option_b_dag::{ExportDag, QuotKind, ReducibilityHint},
};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
pub const E_CON_RON_BACKSTOP_NOT_FOUND: &str = "E_CON_RON_BACKSTOP_NOT_FOUND";
pub const E_CON_RON_BACKSTOP_REJECTED: &str = "E_CON_RON_BACKSTOP_REJECTED";
pub const E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED: &str = "E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED";
pub const DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS: u64 = 120_000;
#[derive(Debug)]
pub struct ConRonVerifiedAdmitted<'a> {
    admitted: NpkgV3Admitted<'a>,
    con_ron_sha256: String,
    symbol_con_ron_decls: Vec<(String, usize)>,
}
impl<'a> ConRonVerifiedAdmitted<'a> {
    pub const fn admitted(&self) -> &NpkgV3Admitted<'a> {
        &self.admitted
    }
    pub fn into_admitted(self) -> NpkgV3Admitted<'a> {
        self.admitted
    }
    wc_getters!(
        str [con_ron_sha256];
        slice [symbol_con_ron_decls: (String, usize)];
    );
}
fn rerr(m: impl Into<String>) -> WitnessCheckError {
    werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, m)
}
fn emit_json(buf: &mut Vec<u8>, v: &Value) -> WRes {
    serde_json::to_writer(&mut *buf, v).map_err(|e| rerr(format!("JSON: {e}")))?;
    buf.push(b'\n');
    Ok(())
}
fn get_id(tbl: &[u64], i: u32, lbl: &str) -> WRes<u64> {
    tbl.get(i as usize)
        .copied()
        .ok_or_else(|| rerr(format!("{lbl} OOB")))
}
macro_rules! jdecl {
    ($nm:expr, $lps:expr, $ty:expr $(, $k:literal : $v:expr)* $(,)?) => {
        json!({ "name": $nm, "levelParams": $lps, "type": $ty $(, $k: $v)* })
    };
}
fn find_con_ron_bin(explicit: Option<&Path>) -> WRes<PathBuf> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    let env = |k| {
        std::env::var_os(k)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    env("NOBLE_LEAN_BIN_DIR")
        .into_iter()
        .chain(
            env("NOBLE_TOOLCHAIN_DIR")
                .into_iter()
                .flat_map(|p| [p.join("bin"), p]),
        )
        .chain(std::env::var_os("PATH").into_iter().flat_map(|ps| {
            std::env::split_paths(&ps)
                .filter(|p| !p.as_os_str().is_empty())
                .collect::<Vec<_>>()
        }))
        .map(|d| d.join("con-ron"))
        .find(|c| c.is_file())
        .ok_or_else(|| werr(E_CON_RON_BACKSTOP_NOT_FOUND, "pinned `con-ron` not found"))
}
pub fn reconstruct_ndjson_from_base_and_nld1(
    base_ndjson: &[u8],
    nld1_bytes: &[u8],
) -> Result<(Vec<u8>, usize), WitnessCheckError> {
    use {DeltaDeclDetail as DD, DeltaExpr as DE};
    let (dag, delta, mut max_id) = (
        ExportDag::parse_ndjson(base_ndjson, 64 << 20)
            .map_err(|e| rerr(format!("base NDJSON: {e}")))?,
        decode_binary_delta_export(nld1_bytes).map_err(|e| rerr(format!("NLD1: {e}")))?,
        [0u64; 3],
    );
    for t in std::str::from_utf8(base_ndjson)
        .map_err(|e| rerr(format!("UTF-8: {e}")))?
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
    {
        if let Some(o) = serde_json::from_str::<Value>(t)
            .map_err(|e| rerr(format!("JSON: {e}")))?
            .as_object()
        {
            for (k, s) in ["in", "il", "ie"].into_iter().zip(&mut max_id) {
                *s = (*s).max(o.get(k).and_then(Value::as_u64).unwrap_or(0));
            }
        }
    }
    let mut out = Vec::with_capacity(
        base_ndjson
            .len()
            .saturating_add(nld1_bytes.len().saturating_mul(4)),
    );
    out.extend_from_slice(base_ndjson);
    if !out.ends_with(b"\n") {
        out.push(b'\n');
    }
    let (mut nids, mut lids, mut eids) = (
        vec![0u64],
        vec![0u64],
        Vec::with_capacity(delta.exprs().len()),
    );
    for (off, &e) in delta.names().iter().enumerate() {
        let id = max_id[0] + 1 + off as u64;
        let (k, v) = match e {
            DeltaNameEntry::Str { parent, str_idx } => {
                let s = delta
                    .strings()
                    .get(str_idx as usize)
                    .ok_or_else(|| rerr("str OOB"))?;
                (
                    "str",
                    json!({"pre": get_id(&nids, parent, "name parent")?, "str": s}),
                )
            }
            DeltaNameEntry::Num { parent, val } => (
                "num",
                json!({"pre": get_id(&nids, parent, "num parent")?, "i": val}),
            ),
        };
        emit_json(&mut out, &json!({"in": id, k: v}))?;
        nids.push(id);
    }
    for (off, &lv) in delta.levels().iter().enumerate() {
        let (id, gl) = (max_id[1] + 1 + off as u64, |a| get_id(&lids, a, "level"));
        let (k, v) = match lv {
            DeltaLevel::Succ(a) => ("succ", json!(gl(a)?)),
            DeltaLevel::Max(a, b) => ("max", json!([gl(a)?, gl(b)?])),
            DeltaLevel::IMax(a, b) => ("imax", json!([gl(a)?, gl(b)?])),
            DeltaLevel::Param(n) => ("param", json!(get_id(&nids, n, "param")?)),
        };
        emit_json(&mut out, &json!({"il": id, k: v}))?;
        lids.push(id);
    }
    let (bi, ni, li, si) = (
        |c: u8| {
            ["default", "implicit", "strictImplicit", "instImplicit"]
                .get(c as usize)
                .copied()
                .unwrap_or("default")
        },
        |x: u32| nids[x as usize],
        |x: u32| lids[x as usize],
        |x: u32| delta.strings()[x as usize].as_str(),
    );
    for (off, ex) in delta.exprs().iter().enumerate() {
        let (id, ei) = (max_id[2] + 1 + off as u64, |x: u32| eids[x as usize]);
        let bnd = |n, b, ty, body| json!({"name": ni(n), "type": ei(ty), "body": ei(body), "binderInfo": bi(b)});
        let (k, v) = match *ex {
            DE::BVar(v) => ("bvar", json!(v)),
            DE::Sort(l) => ("sort", json!(li(l))),
            DE::NatLit(s) => ("natVal", json!(si(s))),
            DE::StrLit(s) => ("strVal", json!(si(s))),
            DE::Const { name, ref us } => (
                "const",
                json!({"name": ni(name), "us": us.iter().map(|&u| li(u)).collect::<Vec<_>>()}),
            ),
            DE::App { fn_expr, arg_expr } => {
                ("app", json!({"fn": ei(fn_expr), "arg": ei(arg_expr)}))
            }
            DE::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => ("lam", bnd(binder_name, binder_info, ty, body)),
            DE::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => ("forallE", bnd(binder_name, binder_info, ty, body)),
            DE::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => (
                "letE",
                json!({"name": ni(decl_name), "type": ei(ty), "value": ei(val), "body": ei(body), "nondep": nondep}),
            ),
            DE::Proj {
                type_name,
                idx,
                struct_expr,
            } => (
                "proj",
                json!({"typeName": ni(type_name), "idx": idx, "struct": ei(struct_expr)}),
            ),
        };
        emit_json(&mut out, &json!({"ie": id, k: v}))?;
        eids.push(id);
    }
    let (ei, mn, decls, mut delta_top, mut emitted) = (
        |x: u32| eids[x as usize],
        |xs: &[u32]| xs.iter().map(|&p| ni(p)).collect::<Vec<u64>>(),
        delta.decls(),
        0usize,
        vec![false; delta.decls().len()],
    );
    for (idx, decl) in decls.iter().enumerate() {
        if emitted[idx] {
            continue;
        }
        let (nm, lps, ty, val_of) = (
            ni(decl.name),
            mn(&decl.level_params),
            ei(decl.type_expr),
            |l: &str| {
                decl.value_expr
                    .map(ei)
                    .ok_or_else(|| rerr(format!("NLD1 {l} missing value")))
            },
        );
        let (dk, dv) = match &decl.detail {
            DD::Axiom => ("axiom", jdecl!(nm, lps, ty)),
            DD::Def { hints } => (
                "def",
                jdecl!(
                    nm, lps, ty,
                    "value": val_of("def")?,
                    "hints": match hints {
                        ReducibilityHint::Opaque => json!("opaque"),
                        ReducibilityHint::Abbrev => json!("abbrev"),
                        ReducibilityHint::Regular(h) => json!({"regular": h}),
                    },
                    "safety": "safe",
                    "all": [nm]
                ),
            ),
            DD::Thm => (
                "thm",
                jdecl!(nm, lps, ty, "value": val_of("thm")?, "all": [nm]),
            ),
            DD::Opaque => (
                "opaque",
                jdecl!(nm, lps, ty, "value": val_of("opaque")?, "isUnsafe": false, "all": [nm]),
            ),
            DD::Quot { quot_kind } => {
                let ks = [
                    (QuotKind::Type, "type"),
                    (QuotKind::Ctor, "ctor"),
                    (QuotKind::Lift, "lift"),
                    (QuotKind::Ind, "ind"),
                ]
                .into_iter()
                .find_map(|(q, s)| (q == *quot_kind).then_some(s))
                .unwrap_or("type");
                ("quot", jdecl!(nm, lps, ty, "kind": ks))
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
                let (mut types, mut ctors, mut recs) = (Vec::new(), Vec::new(), Vec::new());
                for (j, o) in decls.iter().enumerate() {
                    if emitted[j] {
                        continue;
                    }
                    let (onm, olps, oty) = (ni(o.name), mn(&o.level_params), ei(o.type_expr));
                    match &o.detail {
                        DD::Ind {
                            num_params: np,
                            num_indices: nidx,
                            all: oa,
                            ctors: oc,
                            is_rec: ir,
                            is_reflexive: ix,
                            num_nested: nn,
                        } if all.contains(&o.name) => {
                            emitted[j] = true;
                            types.push(jdecl!(
                                onm, olps, oty,
                                "numParams": np, "numIndices": nidx, "all": mn(oa),
                                "ctors": mn(oc), "numNested": nn, "isRec": ir,
                                "isUnsafe": false, "isReflexive": ix
                            ));
                        }
                        DD::Ctor {
                            induct,
                            cidx,
                            num_params: np,
                            num_fields: nf,
                        } if all.contains(induct) => {
                            emitted[j] = true;
                            ctors.push(jdecl!(
                                onm, olps, oty,
                                "induct": ni(*induct), "cidx": cidx,
                                "numParams": np, "numFields": nf, "isUnsafe": false
                            ));
                        }
                        DD::Rec {
                            all: ra,
                            num_params: np,
                            num_indices: nidx,
                            num_motives: nmv,
                            num_minors: nmn,
                            rules,
                            k,
                        } if ra == all => {
                            emitted[j] = true;
                            let rj: Vec<_> = rules
                                .iter()
                                .map(|r| json!({"ctor": ni(r.ctor), "nfields": r.nfields, "rhs": ei(r.rhs)}))
                                .collect();
                            recs.push(jdecl!(
                                onm, olps, oty,
                                "all": mn(ra), "numParams": np, "numIndices": nidx,
                                "numMotives": nmv, "numMinors": nmn, "rules": rj,
                                "k": k, "isUnsafe": false
                            ));
                        }
                        _ => {}
                    }
                }
                req_wc!(
                    !types.is_empty() && !recs.is_empty(),
                    E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED,
                    "incomplete inductive group"
                );
                (
                    "inductive",
                    json!({"types": types, "ctors": ctors, "recs": recs}),
                )
            }
            DD::Ctor {
                induct: _,
                cidx: _,
                num_params: _,
                num_fields: _,
            }
            | DD::Rec {
                all: _,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules: _,
                k: _,
            } => {
                return Err(rerr("orphan Ctor/Rec"));
            }
        };
        emitted[idx] = true;
        delta_top += 1;
        emit_json(&mut out, &json!({dk: dv}))?;
    }
    Ok((out, dag.top_level_decl_count().saturating_add(delta_top)))
}
pub fn replay_ndjson_with_pinned_con_ron(
    raw: &[u8],
    expected_decls: usize,
    con_ron_ov: Option<&Path>,
    timeout_ms: u64,
    label: &str,
) -> Result<(usize, String), WitnessCheckError> {
    run_pinned_con_ron_ndjson_bytes(
        raw,
        expected_decls,
        &find_con_ron_bin(con_ron_ov)?,
        timeout_ms,
        label,
    )
}
pub(crate) fn replay_v3_symbols_with_con_ron(
    s: &NpkgV3StructuralView<'_>,
    base_ndjson: &[u8],
    con_ron_ov: Option<&Path>,
    timeout_ms: u64,
) -> WRes<(String, Vec<(String, usize)>)> {
    let (mut decls, mut sha) = (Vec::new(), String::new());
    for (sym, entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
        let lbl = format!("{}@{}", sym.name(), sym.isa());
        let (full, exp) = reconstruct_ndjson_from_base_and_nld1(base_ndjson, entry.nld1_slice())?;
        let (c, h) = replay_ndjson_with_pinned_con_ron(&full, exp, con_ron_ov, timeout_ms, &lbl)?;
        sha = h;
        decls.push((lbl, c));
    }
    req_wc!(
        !decls.is_empty(),
        E_CON_RON_BACKSTOP_REJECTED,
        "zero symbol proofs verified"
    );
    Ok((sha, decls))
}
pub fn verify_npkg_v3_with_con_ron_backstop<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
    base_ndjson: &[u8],
    con_ron_ov: Option<&Path>,
    timeout_ms: u64,
) -> Result<ConRonVerifiedAdmitted<'a>, WitnessCheckError> {
    let admitted = verify_npkg_v3_and_admit(npkg_bytes, auth, policy).map_err(map_v3_err)?;
    let (con_ron_sha256, symbol_con_ron_decls) = replay_v3_symbols_with_con_ron(
        admitted.view().structure(),
        base_ndjson,
        con_ron_ov,
        timeout_ms,
    )?;
    Ok(ConRonVerifiedAdmitted {
        admitted,
        con_ron_sha256,
        symbol_con_ron_decls,
    })
}
