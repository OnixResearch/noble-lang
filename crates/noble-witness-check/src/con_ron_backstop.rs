use crate::{npkg_v3::map_v3_err, werr, wps_e, ws, wv, WRes, WcStr, WcVec, WitnessCheckError};
use alloc::{borrow::ToOwned, string::String, vec, vec::Vec};
use noble_pcc::release::option_b_sandbox::run_pinned_con_ron_ndjson_bytes;
use noble_pcc_elf_core::tcb_parsers::{
    wc_pin_ssa_core::{self as wps, *},
    witness_backstop_core::MAX_RECONSTRUCTED_NDJSON_BYTES,
};
use noble_verify_core::{
    binary_delta_export::*,
    npkg_v3_core::*,
    option_b_dag::*,
    ports::{concat_strs, path_join, HostIoPort},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn rerr_str(m: String) -> WitnessCheckError {
    werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, m)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn find_con_ron_bin<P: HostIoPort>(io: &P, exp: O<&str>) -> WRes<String> {
    if let Some(p) = exp {
        return Ok(p.to_owned());
    }
    let mut ds: Vec<String> = Vec::new();
    if let Some(v) = io.env_var("NOBLE_LEAN_BIN_DIR") {
        if !v.as_str().is_empty() {
            ds.push(v);
        }
    }
    if let Some(p) = io.env_var("NOBLE_TOOLCHAIN_DIR") {
        if !p.as_str().is_empty() {
            ds.push(path_join(p.as_str(), "bin"));
            ds.push(p);
        }
    }
    if let Some(ps) = io.env_var("PATH") {
        let bs = ps.as_str().as_bytes();
        let mut start: usize = 0;
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant start <= i <= bs@.len(), decreases bs@.len() - i))]
        while i < bs.len() {
            if bs[i] == 0x3Au8 {
                if i > start {
                    if let Some(seg) = decode_utf8_string(&bs[start..i]) {
                        ds.push(seg);
                    }
                }
                start = i + 1;
            }
            i = i + 1;
        }
        if start < bs.len() {
            if let Some(seg) = decode_utf8_string(&bs[start..bs.len()]) {
                ds.push(seg);
            }
        }
    }
    let mut di: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= ds@.len(), decreases ds@.len() - di))]
    while di < ds.len() {
        let cand = path_join(ds[di].as_str(), "con-ron");
        if let Ok(m) = io.metadata(cand.as_str()) {
            if m.is_file {
                return Ok(cand);
            }
        }
        di = di + 1;
    }
    Err(werr(E_CON_RON_BACKSTOP_NOT_FOUND, "con-ron".to_owned()))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn reconstruct_ndjson_from_base_and_nld1(base: &[u8], nld1: &[u8]) -> WRes<(V<u8>, U)> {
    let dag = match ExportDag::parse_ndjson(base, 64 << 20) {
        Ok(v) => v,
        Err(e) => return Err(rerr_str(e.message)),
    };
    let dl = match decode_binary_delta_export(nld1) {
        Ok(v) => v,
        Err(e) => return Err(rerr_str(e.message)),
    };
    let cap = MAX_RECONSTRUCTED_NDJSON_BYTES as U;
    let dc = [
        dl.names().len() as u64,
        dl.levels().len() as u64,
        dl.exprs().len() as u64,
    ];
    let bt = dag.top_level_decl_count() as u64;
    let mut sb = vec![0u8; con_ron_initial_scratch_len(nld1.len(), cap)];
    let init_out_len = match con_ron_concat_len_core(base, sb.len()) {
        Ok(v) => v,
        Err(e) => return Err(wps_e(e)),
    };
    let mut out = vec![0u8; init_out_len];
    let mut step: usize = 0;
    let max_steps: usize = 32;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant step <= max_steps, decreases max_steps - step))]
    while step < max_steps {
        let res = match con_ron_reconstruct_step_core(
            base,
            nld1,
            dc,
            bt,
            sb.as_mut_slice(),
            out.as_mut_slice(),
            cap,
        ) {
            Ok(v) => v,
            Err(e) => return Err(wps_e(e)),
        };
        match res {
            CoreReconStepOutcome::Done(n, rw) => {
                out.truncate(n);
                return Ok((out, rw.total_decl_count() as U));
            }
            CoreReconStepOutcome::Grow(nx, no) => {
                sb = vec![0u8; nx];
                out = vec![0u8; no];
            }
        }
        step = step + 1;
    }
    Err(werr(
        E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED,
        "reconstruct growth limit".to_owned(),
    ))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn replay_ndjson_with_pinned_con_ron<P: HostIoPort>(
    io: &P,
    raw: &[u8],
    exp: U,
    ov: O<&str>,
    to_ms: u64,
    lbl: &str,
) -> WRes<(U, S)> {
    let bin = find_con_ron_bin(io, ov)?;
    let (n, sha) = run_pinned_con_ron_ndjson_bytes(io, raw, exp, bin.as_str(), to_ms, lbl)?;
    let w = match verify_con_ron_single_replay_core(sha.as_str().as_bytes(), n as u64, exp as u64) {
        Ok(v) => v,
        Err(e) => return Err(wps_e(e)),
    };
    Ok((w.decls_checked() as U, sha))
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() ==> (spec_con_ron_backstop_wf(res.unwrap().2) && spec_cr_w_sha_valid(res.unwrap().2)),
))]
pub(crate) fn replay_v3_symbols_with_con_ron<P: HostIoPort>(
    io: &P,
    s: &NpkgV3StructuralView<'_>,
    base: &[u8],
    ov: O<&str>,
    to_ms: u64,
) -> WRes<(S, V<(S, U)>, VerifiedConRonBackstopCore)> {
    let syms = s.symbols();
    let ents = s.proof_entries();
    let n = if syms.len() < ents.len() {
        syms.len()
    } else {
        ents.len()
    };
    let mut ds: Vec<(S, U)> = Vec::new();
    let mut sha = S::new();
    let mut tc: u64 = 0;
    let mut te: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n <= syms@.len(), n <= ents@.len(), decreases n - i))]
    while i < n {
        let sym = &syms[i];
        let ent = &ents[i];
        let lbl = concat_strs(&[sym.name(), "@", sym.isa()]);
        let (full, exp) = reconstruct_ndjson_from_base_and_nld1(base, ent.nld1_slice())?;
        let (c, h) =
            replay_ndjson_with_pinned_con_ron(io, full.as_slice(), exp, ov, to_ms, lbl.as_str())?;
        sha = h;
        let (ntc, nte) = con_ron_accum_totals_core(tc, te, c, exp);
        tc = ntc;
        te = nte;
        ds.push((lbl, c));
        i = i + 1;
    }
    let bw = match verify_con_ron_batch_replay_core(
        sha.as_str().as_bytes(),
        tc,
        te,
        syms.len() as u64,
        ds.len() as u64,
    ) {
        Ok(v) => v,
        Err(e) => return Err(wps_e(e)),
    };
    Ok((sha, ds, bw))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_with_con_ron_backstop<'a, P: HostIoPort>(
    io: &P,
    npkg: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    pol: &NpkgV3AdmissionPolicy<'_>,
    base: &[u8],
    ov: O<&str>,
    to_ms: u64,
) -> WRes<ConRonVerifiedAdmitted<'a>> {
    let adm = match verify_npkg_v3_and_admit(npkg, auth, pol) {
        Ok(v) => v,
        Err(e) => return Err(map_v3_err(e)),
    };
    let (sha, ds, bw) =
        replay_v3_symbols_with_con_ron(io, adm.view().structure(), base, ov, to_ms)?;
    Ok(CoreConRonVerifiedAdmitted::from_verified_backstop(
        adm,
        ws(sha),
        wv(ds),
        &bw,
    ))
}
