use crate::{cs, npkg_v3::map_v3_err, werr, WRes, WitnessCheckError};
use noble_pcc::release::option_b_sandbox::run_pinned_con_ron_ndjson_bytes;
use noble_pcc_elf_core::tcb_parsers::witness_backstop_core::{
    self as wbc, CoreWitnessBackstopError as Wbe,
};
use noble_verify_core::{binary_delta_export::*, npkg_v3_core::*, option_b_dag::*};
use std::path::{Path, PathBuf};

type S = String;
type U = usize;
type O<T> = Option<T>;
type V<T> = Vec<T>;

cs!(pub
    E_CON_RON_BACKSTOP_NOT_FOUND = "E_CON_RON_BACKSTOP_NOT_FOUND",
    E_CON_RON_BACKSTOP_REJECTED = "E_CON_RON_BACKSTOP_REJECTED",
    E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED = "E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED"
);
pub const DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS: u64 = 120_000;

#[derive(Debug)]
pub struct ConRonVerifiedAdmitted<'a>(NpkgV3Admitted<'a>, S, V<(S, U)>);

impl<'a> ConRonVerifiedAdmitted<'a> {
    pub const fn admitted(&self) -> &NpkgV3Admitted<'a> {
        &self.0
    }
    pub fn into_admitted(self) -> NpkgV3Admitted<'a> {
        self.0
    }
    pub fn con_ron_sha256(&self) -> &str {
        &self.1
    }
    pub fn symbol_con_ron_decls(&self) -> &[(S, U)] {
        &self.2
    }
}

fn rerr(m: impl std::fmt::Display) -> WitnessCheckError {
    werr(E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED, m.to_string())
}

fn wbe(e: Wbe) -> WitnessCheckError {
    let c = e.witness_error_code();
    werr(c, c)
}

fn find_con_ron_bin(explicit: O<&Path>) -> WRes<PathBuf> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    let env = |k| {
        std::env::var_os(k)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    let mut dirs: V<_> = env("NOBLE_LEAN_BIN_DIR").into_iter().collect();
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
    let dag = ExportDag::parse_ndjson(base, 64 << 20).map_err(rerr)?;
    let delta = decode_binary_delta_export(nld1).map_err(rerr)?;
    let mx = wbc::scan_ndjson_max_ids(base);
    let cap = wbc::MAX_RECONSTRUCTED_NDJSON_BYTES as U;
    let mut sb = vec![0u8; nld1.len().saturating_mul(8).clamp(4096, cap)];
    let (written, top) = loop {
        match wbc::reconstruct_nld1_delta_ndjson_into(nld1, mx, &mut sb) {
            Ok(p) => break p,
            Err(Wbe::SigningMsgBufferTooSmall) if sb.len() < cap => {
                sb.resize(sb.len().saturating_mul(2).min(cap), 0);
            }
            Err(e) => return Err(wbe(e)),
        }
    };
    let mut out = V::with_capacity(base.len().saturating_add(written).saturating_add(1));
    out.extend_from_slice(base);
    if !out.ends_with(b"\n") {
        out.push(b'\n');
    }
    out.extend_from_slice(&sb[..written]);
    let total = dag.top_level_decl_count().saturating_add(top as U);
    let remap_w = wbc::verify_nld1_ndjson_remap(
        mx[0],
        mx[1],
        mx[2],
        delta.names().len() as u64,
        delta.levels().len() as u64,
        delta.exprs().len() as u64,
        dag.top_level_decl_count() as u64,
        top,
        total as u64,
        out.len() as u64,
    )
    .map_err(wbe)?;
    Ok((out, remap_w.total_decl_count() as U))
}

pub fn replay_ndjson_with_pinned_con_ron(
    raw: &[u8],
    exp: U,
    ov: O<&Path>,
    to_ms: u64,
    lbl: &str,
) -> WRes<(U, S)> {
    let (chk_n, sha) =
        run_pinned_con_ron_ndjson_bytes(raw, exp, &find_con_ron_bin(ov)?, to_ms, lbl)?;
    let w = wbc::verify_con_ron_backstop_verdict(sha.as_bytes(), chk_n as u64, exp as u64, 0, 1, 1)
        .map_err(wbe)?;
    if !w.con_ron_sha256_valid() {
        return Err(werr(E_CON_RON_BACKSTOP_REJECTED, "sha256"));
    }
    Ok((w.decls_checked() as U, sha))
}

pub(crate) fn replay_v3_symbols_with_con_ron(
    s: &NpkgV3StructuralView<'_>,
    base: &[u8],
    ov: O<&Path>,
    to_ms: u64,
) -> WRes<(S, V<(S, U)>)> {
    let (mut ds, mut sha, mut tot_chk, mut tot_exp) = (vec![], S::new(), 0u64, 0u64);
    for (sym, ent) in s.symbols().iter().zip(s.proof_entries().iter()) {
        let lbl = format!("{}@{}", sym.name(), sym.isa());
        let (full, exp) = reconstruct_ndjson_from_base_and_nld1(base, ent.nld1_slice())?;
        let (c, h) = replay_ndjson_with_pinned_con_ron(&full, exp, ov, to_ms, &lbl)?;
        sha = h;
        tot_chk = tot_chk.saturating_add(c as u64);
        tot_exp = tot_exp.saturating_add(exp as u64);
        ds.push((lbl, c));
    }
    let w = wbc::verify_con_ron_backstop_verdict(
        sha.as_bytes(),
        tot_chk,
        tot_exp,
        0,
        s.symbols().len() as u64,
        ds.len() as u64,
    )
    .map_err(wbe)?;
    if !w.con_ron_sha256_valid() || w.replayed_symbol_count() != s.symbols().len() as u64 {
        return Err(werr(E_CON_RON_BACKSTOP_REJECTED, "verus"));
    }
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
    let adm = verify_npkg_v3_and_admit(npkg, auth, pol).map_err(map_v3_err)?;
    let (sha, ds) = replay_v3_symbols_with_con_ron(adm.view().structure(), base, ov, to_ms)?;
    Ok(ConRonVerifiedAdmitted(adm, sha, ds))
}
