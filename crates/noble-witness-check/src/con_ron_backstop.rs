use crate::{npkg_v3::map_v3_err, req_wc, werr, WitnessCheckError};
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
    pub fn con_ron_sha256(&self) -> &str {
        &self.con_ron_sha256
    }
    pub fn symbol_con_ron_decls(&self) -> &[(String, usize)] {
        &self.symbol_con_ron_decls
    }
}
fn find_con_ron_bin(explicit: Option<&Path>) -> Result<PathBuf, WitnessCheckError> {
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
    let rerr = |m: String| werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, m);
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
    let (push, bi) = (
        |buf: &mut Vec<u8>, v: Value| -> Result<(), WitnessCheckError> {
            serde_json::to_writer(&mut *buf, &v).map_err(|e| rerr(format!("JSON: {e}")))?;
            buf.push(b'\n');
            Ok(())
        },
        |c: u8| match c {
            1 => "implicit",
            2 => "strictImplicit",
            3 => "instImplicit",
            _ => "default",
        },
    );
    let (mut nids, mut lids, mut eids, mut nin, mut nil, mut nie) = (
        vec![0u64],
        vec![0u64],
        Vec::with_capacity(delta.exprs().len()),
        max_id[0] + 1,
        max_id[1] + 1,
        max_id[2] + 1,
    );
    for &e in delta.names() {
        let id = nin;
        nin += 1;
        push(
            &mut out,
            match e {
                DeltaNameEntry::Str { parent, str_idx } => {
                    let pre = *nids
                        .get(parent as usize)
                        .ok_or_else(|| rerr("name parent OOB".into()))?;
                    let s = delta
                        .strings()
                        .get(str_idx as usize)
                        .ok_or_else(|| rerr("str OOB".into()))?;
                    json!({ "in": id, "str": { "pre": pre, "str": s } })
                }
                DeltaNameEntry::Num { parent, val } => {
                    let pre = *nids
                        .get(parent as usize)
                        .ok_or_else(|| rerr("num parent OOB".into()))?;
                    json!({ "in": id, "num": { "pre": pre, "i": val } })
                }
            },
        )?;
        nids.push(id);
    }
    for &lv in delta.levels() {
        let (id, gl) = (nil, |i: u32| {
            lids.get(i as usize)
                .copied()
                .ok_or_else(|| rerr("level OOB".into()))
        });
        nil += 1;
        push(
            &mut out,
            match lv {
                DeltaLevel::Succ(a) => json!({"il": id, "succ": gl(a)?}),
                DeltaLevel::Max(a, b) => json!({"il": id, "max": [gl(a)?, gl(b)?]}),
                DeltaLevel::IMax(a, b) => json!({"il": id, "imax": [gl(a)?, gl(b)?]}),
                DeltaLevel::Param(n) => {
                    json!({"il": id, "param": *nids.get(n as usize).ok_or_else(|| rerr("param OOB".into()))?})
                }
            },
        )?;
        lids.push(id);
    }
    for ex in delta.exprs() {
        let (id, bnd) = (nie, |k: &str, n: u32, b: u8, ty: u32, body: u32| {
            json!({
                "ie": nie,
                k: {
                    "name": nids[n as usize],
                    "type": eids[ty as usize],
                    "body": eids[body as usize],
                    "binderInfo": bi(b),
                },
            })
        });
        let rec = match *ex {
            DeltaExpr::BVar(v) => json!({"ie": id, "bvar": v}),
            DeltaExpr::Sort(l) => json!({"ie": id, "sort": lids[l as usize]}),
            DeltaExpr::NatLit(s) => json!({"ie": id, "natVal": delta.strings()[s as usize]}),
            DeltaExpr::StrLit(s) => json!({"ie": id, "strVal": delta.strings()[s as usize]}),
            DeltaExpr::Const { name, ref us } => {
                json!({"ie": id, "const": {"name": nids[name as usize], "us": us.iter().map(|&u| lids[u as usize]).collect::<Vec<_>>()}})
            }
            DeltaExpr::App { fn_expr, arg_expr } => {
                json!({"ie": id, "app": {"fn": eids[fn_expr as usize], "arg": eids[arg_expr as usize]}})
            }
            DeltaExpr::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => bnd("lam", binder_name, binder_info, ty, body),
            DeltaExpr::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => bnd("forallE", binder_name, binder_info, ty, body),
            DeltaExpr::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => {
                json!({
                    "ie": id,
                    "letE": {
                        "name": nids[decl_name as usize],
                        "type": eids[ty as usize],
                        "value": eids[val as usize],
                        "body": eids[body as usize],
                        "nondep": nondep,
                    },
                })
            }
            DeltaExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                json!({"ie": id, "proj": {"typeName": nids[type_name as usize], "idx": idx, "struct": eids[struct_expr as usize]}})
            }
        };
        nie += 1;
        push(&mut out, rec)?;
        eids.push(id);
    }
    let (mn, decls, mut delta_top, mut emitted) = (
        |xs: &[u32]| xs.iter().map(|&p| nids[p as usize]).collect::<Vec<u64>>(),
        delta.decls(),
        0usize,
        vec![false; delta.decls().len()],
    );
    for (idx, decl) in decls.iter().enumerate() {
        if emitted[idx] {
            continue;
        }
        let (nm, lps, ty, val_of) = (
            nids[decl.name as usize],
            mn(&decl.level_params),
            eids[decl.type_expr as usize],
            |l: &str| {
                decl.value_expr
                    .map(|v| eids[v as usize])
                    .ok_or_else(|| rerr(format!("NLD1 {l} missing value")))
            },
        );
        let rec = match &decl.detail {
            DeltaDeclDetail::Axiom => {
                json!({"axiom": {"name": nm, "levelParams": lps, "type": ty}})
            }
            DeltaDeclDetail::Def { hints } => {
                let hints_json = match hints {
                    ReducibilityHint::Opaque => json!("opaque"),
                    ReducibilityHint::Abbrev => json!("abbrev"),
                    ReducibilityHint::Regular(h) => json!({ "regular": h }),
                };
                json!({
                    "def": {
                        "name": nm,
                        "levelParams": lps,
                        "type": ty,
                        "value": val_of("def")?,
                        "hints": hints_json,
                        "safety": "safe",
                        "all": [nm],
                    },
                })
            }
            DeltaDeclDetail::Thm => {
                json!({
                    "thm": {
                        "name": nm,
                        "levelParams": lps,
                        "type": ty,
                        "value": val_of("thm")?,
                        "all": [nm],
                    },
                })
            }
            DeltaDeclDetail::Opaque => {
                json!({
                    "opaque": {
                        "name": nm,
                        "levelParams": lps,
                        "type": ty,
                        "value": val_of("opaque")?,
                        "isUnsafe": false,
                        "all": [nm],
                    },
                })
            }
            DeltaDeclDetail::Quot { quot_kind } => {
                let kind_str = match quot_kind {
                    QuotKind::Type => "type",
                    QuotKind::Ctor => "ctor",
                    QuotKind::Lift => "lift",
                    QuotKind::Ind => "ind",
                };
                json!({
                    "quot": {
                        "name": nm,
                        "levelParams": lps,
                        "type": ty,
                        "kind": kind_str,
                    },
                })
            }
            DeltaDeclDetail::Ind {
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
                    let (onm, olps, oty) = (
                        nids[o.name as usize],
                        mn(&o.level_params),
                        eids[o.type_expr as usize],
                    );
                    match &o.detail {
                        DeltaDeclDetail::Ind {
                            num_params,
                            num_indices,
                            all: oa,
                            ctors: oc,
                            is_rec,
                            is_reflexive,
                            num_nested,
                        } if all.contains(&o.name) => {
                            emitted[j] = true;
                            types.push(json!({
                                "name": onm,
                                "levelParams": olps,
                                "type": oty,
                                "numParams": num_params,
                                "numIndices": num_indices,
                                "all": mn(oa),
                                "ctors": mn(oc),
                                "numNested": num_nested,
                                "isRec": is_rec,
                                "isUnsafe": false,
                                "isReflexive": is_reflexive,
                            }));
                        }
                        DeltaDeclDetail::Ctor {
                            induct,
                            cidx,
                            num_params,
                            num_fields,
                        } if all.contains(induct) => {
                            emitted[j] = true;
                            ctors.push(json!({
                                "name": onm,
                                "levelParams": olps,
                                "type": oty,
                                "induct": nids[*induct as usize],
                                "cidx": cidx,
                                "numParams": num_params,
                                "numFields": num_fields,
                                "isUnsafe": false,
                            }));
                        }
                        DeltaDeclDetail::Rec {
                            all: ra,
                            num_params,
                            num_indices,
                            num_motives,
                            num_minors,
                            rules,
                            k,
                        } if ra == all => {
                            emitted[j] = true;
                            let rules_json: Vec<_> = rules
                                .iter()
                                .map(|r| {
                                    json!({
                                        "ctor": nids[r.ctor as usize],
                                        "nfields": r.nfields,
                                        "rhs": eids[r.rhs as usize],
                                    })
                                })
                                .collect();
                            recs.push(json!({
                                "name": onm,
                                "levelParams": olps,
                                "type": oty,
                                "all": mn(ra),
                                "numParams": num_params,
                                "numIndices": num_indices,
                                "numMotives": num_motives,
                                "numMinors": num_minors,
                                "rules": rules_json,
                                "k": k,
                                "isUnsafe": false,
                            }));
                        }
                        _ => {}
                    }
                }
                req_wc!(
                    !types.is_empty() && !recs.is_empty(),
                    E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED,
                    "incomplete inductive group"
                );
                json!({"inductive": {"types": types, "ctors": ctors, "recs": recs}})
            }
            DeltaDeclDetail::Ctor {
                induct: _,
                cidx: _,
                num_params: _,
                num_fields: _,
            }
            | DeltaDeclDetail::Rec {
                all: _,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules: _,
                k: _,
            } => return Err(rerr("orphan Ctor/Rec".into())),
        };
        emitted[idx] = true;
        delta_top += 1;
        push(&mut out, rec)?;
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
) -> Result<(String, Vec<(String, usize)>), WitnessCheckError> {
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
