use crate::{npkg_v3::map_v3_err, werr, wps_e, ws, wv, WRes, WcStr, WcVec, WitnessCheckError};
use noble_pcc::release::option_b_sandbox::run_pinned_con_ron_ndjson_bytes;
use noble_pcc_elf_core::tcb_parsers::{
    wc_pin_ssa_core::{self as wps, *},
    witness_backstop_core::MAX_RECONSTRUCTED_NDJSON_BYTES,
};
use noble_verify_core::{binary_delta_export::*, npkg_v3_core::*, option_b_dag::*};
use std::path::{Path, PathBuf};
pub use wps::{
    DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS, E_CON_RON_BACKSTOP_NOT_FOUND,
    E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, E_CON_RON_BACKSTOP_REJECTED,
};
type S = String;
type U = usize;
type O<T> = Option<T>;
type V<T> = Vec<T>;
pub type ConRonVerifiedAdmitted<'a> =
    CoreConRonVerifiedAdmitted<NpkgV3Admitted<'a>, WcStr, WcVec<(S, U)>>;
fn rerr(m: impl std::fmt::Display) -> WitnessCheckError {
    werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, m.to_string())
}
fn find_con_ron_bin(exp: O<&Path>) -> WRes<PathBuf> {
    if let Some(p) = exp {
        return Ok(p.to_path_buf());
    }
    let ev = |k| {
        std::env::var_os(k)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    let mut ds: V<_> = ev("NOBLE_LEAN_BIN_DIR").into_iter().collect();
    if let Some(p) = ev("NOBLE_TOOLCHAIN_DIR") {
        ds.extend([p.join("bin"), p]);
    }
    if let Some(ps) = std::env::var_os("PATH") {
        ds.extend(std::env::split_paths(&ps).filter(|p| !p.as_os_str().is_empty()));
    }
    ds.into_iter()
        .map(|d| d.join("con-ron"))
        .find(|c| c.is_file())
        .ok_or_else(|| werr(E_CON_RON_BACKSTOP_NOT_FOUND, "con-ron"))
}
pub fn reconstruct_ndjson_from_base_and_nld1(base: &[u8], nld1: &[u8]) -> WRes<(V<u8>, U)> {
    let (dag, dl) = (
        ExportDag::parse_ndjson(base, 64 << 20).map_err(rerr)?,
        decode_binary_delta_export(nld1).map_err(rerr)?,
    );
    let (cap, dc, bt) = (
        MAX_RECONSTRUCTED_NDJSON_BYTES as U,
        [
            dl.names().len() as u64,
            dl.levels().len() as u64,
            dl.exprs().len() as u64,
        ],
        dag.top_level_decl_count() as u64,
    );
    let mut sb = vec![0u8; con_ron_initial_scratch_len(nld1.len(), cap)];
    let mut out = vec![0u8; con_ron_concat_len_core(base, sb.len()).map_err(wps_e)?];
    loop {
        match con_ron_reconstruct_step_core(base, nld1, dc, bt, &mut sb, &mut out, cap)
            .map_err(wps_e)?
        {
            CoreReconStepOutcome::Done(n, rw) => {
                out.truncate(n);
                return Ok((out, rw.total_decl_count() as U));
            }
            CoreReconStepOutcome::Grow(nx, no) => {
                sb.resize(nx, 0);
                out.resize(no, 0);
            }
        }
    }
}
pub fn replay_ndjson_with_pinned_con_ron(
    raw: &[u8],
    exp: U,
    ov: O<&Path>,
    to_ms: u64,
    lbl: &str,
) -> WRes<(U, S)> {
    let (n, sha) = run_pinned_con_ron_ndjson_bytes(raw, exp, &find_con_ron_bin(ov)?, to_ms, lbl)?;
    let w =
        verify_con_ron_single_replay_core(sha.as_bytes(), n as u64, exp as u64).map_err(wps_e)?;
    Ok((w.decls_checked() as U, sha))
}
pub(crate) fn replay_v3_symbols_with_con_ron(
    s: &NpkgV3StructuralView<'_>,
    base: &[u8],
    ov: O<&Path>,
    to_ms: u64,
) -> WRes<(S, V<(S, U)>, VerifiedConRonBackstopCore)> {
    let (mut ds, mut sha, mut tc, mut te) = (vec![], S::new(), 0u64, 0u64);
    for (sym, ent) in s.symbols().iter().zip(s.proof_entries()) {
        let lbl = format!("{}@{}", sym.name(), sym.isa());
        let (full, exp) = reconstruct_ndjson_from_base_and_nld1(base, ent.nld1_slice())?;
        let (c, h) = replay_ndjson_with_pinned_con_ron(&full, exp, ov, to_ms, &lbl)?;
        sha = h;
        (tc, te) = con_ron_accum_totals_core(tc, te, c, exp);
        ds.push((lbl, c));
    }
    let bw = verify_con_ron_batch_replay_core(
        sha.as_bytes(),
        tc,
        te,
        s.symbols().len() as u64,
        ds.len() as u64,
    )
    .map_err(wps_e)?;
    Ok((sha, ds, bw))
}
pub fn verify_npkg_v3_with_con_ron_backstop<'a>(
    npkg: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    pol: &NpkgV3AdmissionPolicy<'_>,
    base: &[u8],
    ov: O<&Path>,
    to_ms: u64,
) -> WRes<ConRonVerifiedAdmitted<'a>> {
    let adm = verify_npkg_v3_and_admit(npkg, auth, pol).map_err(map_v3_err)?;
    let (sha, ds, bw) = replay_v3_symbols_with_con_ron(adm.view().structure(), base, ov, to_ms)?;
    Ok(CoreConRonVerifiedAdmitted::from_verified_backstop(
        adm,
        ws(sha),
        wv(ds),
        &bw,
    ))
}
