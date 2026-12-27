pub use super::receipt::OptionBStatementAuthority;
use super::{custody::*, dn, op, receipt::VerificationDepth, runner::*, RRes};
use crate::pcc_elf::*;
use alloc::{borrow::ToOwned, collections::BTreeSet, string::String, vec, vec::Vec};
pub use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::sbx2_pub::*;
use noble_pcc_elf_core::{
    blake3_core::blake3_hash_256, tcb_parsers::pcc_report_custody_core::sbx2_api::*,
};
use noble_verify_core::{
    option_b_dag::{
        decode_utf8_string, drain_copy_iter, utf8_lossy_empty, ByteListLayout as Bll, ExportDag,
        ExportDecl, ExportDeclDigestCtx, ExportDeclKind, ExportExpr, ExportLit, OptionBNoStdError,
        OptionBNoStdExprAst,
    },
    ports::{
        concat_strs, path_file_name, path_join, path_parent, path_starts_with,
        u64_to_decimal_string, HostCmdSpec, HostIoError, HostIoErrorKind, HostIoPort, HostPathMeta,
        JsonWriter,
    },
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type B3 = [u8; 32];
type Set = BTreeSet<u32>;
type Ast = OptionBExprAst;

pub type OptionBSandboxError = ReleaseDenial;
pub type OptionBExprAst = OptionBNoStdExprAst;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_PERMITTED_AXIOM_MERKLE_PINS: [(&'static str, &'static str); 3] = NOSTD_AX_PINS;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: &'static str = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_TARGET_THEOREM_AST_MISMATCH: &'static str = "E_OPTB_TARGET_THEOREM_AST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
const E_VM: &'static str = E_OPTB_EXPECTED_DEF_VALUE_MISMATCH;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PINNED_OPTB_PERMITTED_AXIOM_PINS: [(&'static str, &'static str); 3] = [
    (
        "propext",
        "77115c3787d8c188655c50822fc428375203c68a7994b0518b4647d1bda5c3b9",
    ),
    (
        "Classical.choice",
        "f80d0ef30cc631cfc657a812c49d073954afbe264276404b6cba35279cecc59e",
    ),
    (
        "Quot.sound",
        "336782249e69f94a59b8ce5b0764cf5586d2bad7d9e178c273aa0836f04c003c",
    ),
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn io_er<T>(r: Result<T, HostIoError>, c: &'static str, w: &str) -> RRes<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(dn(c, concat_strs(&[w, ": ", e.message.as_str()]))),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ms<T>(r: Result<T, HostIoError>, w: &str) -> RRes<T> {
    io_er(r, E_SET, w)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn can<P: HostIoPort>(io: &P, p: &str) -> RRes<String> {
    ms(io.canonicalize(p), "c")
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn lm<P: HostIoPort>(io: &P, p: &str, c: &'static str) -> RRes<HostPathMeta> {
    io_er(io.symlink_metadata(p), c, "l")
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn umeta(m: &HostPathMeta) -> (Option<(u64, u64)>, u32) {
    if m.has_unix_meta {
        (Some((m.dev, m.ino)), m.mode)
    } else {
        (None, S_FM)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn set_mode_optb<P: HostIoPort>(io: &P, p: &str, m: u32) -> RRes<()> {
    match set_mode_checked(io, p, m) {
        Ok(()) => Ok(()),
        Err(e) => Err(dn(E_SET, e.message)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn create_ephemeral_dir<P: HostIoPort>(io: &P, p: &str) -> RRes<String> {
    create_ephemeral_dir_in(io, TMP_ROOT, p)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn create_ephemeral_dir_in<P: HostIoPort>(io: &P, root: &str, p: &str) -> RRes<String> {
    let pfx = concat_strs(&[".noble-optb-", p]);
    let d = match create_unique_private_sandbox_root(io, root, pfx.as_str()) {
        Ok(v) => v,
        Err(e) => return Err(dn(E_SET, e.message)),
    };
    match can(io, d.as_str()) {
        Ok(c) => Ok(c),
        Err(e) => {
            safe_remove_private_tree(io, d.as_str());
            Err(e)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
fn rm_tree_bounded<P: HostIoPort>(io: &P, p: &str, rem: u16) {
    let m = match io.symlink_metadata(p) {
        Ok(v) => v,
        Err(_) => return,
    };
    if !m.is_dir {
        let _ = io.remove_file(p);
        return;
    }
    let _ = set_mode_checked(io, p, 0o700);
    if rem > 0 {
        let next_rem = rem - 1;
        if let Ok(es) = io.read_dir_names(p) {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= es@.len(), next_rem < rem, decreases es@.len() - i))]
            while i < es.len() {
                let child = path_join(p, es[i].as_str());
                rm_tree_bounded(io, child.as_str(), next_rem);
                i = i + 1;
            }
        }
    }
    let _ = io.remove_dir(p);
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn safe_remove_private_tree<P: HostIoPort>(io: &P, root: &str) {
    rm_tree_bounded(io, root, RM_MAX);
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn create_private_subdir<P: HostIoPort>(
    io: &P,
    par: &str,
    nm: &str,
    mode: u32,
) -> RRes<String> {
    let d = path_join(par, nm);
    ms(io.create_dir(d.as_str(), false, Some(mode)), "mk")?;
    Ok(d)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn canonicalize_preserving_multicall_name<P: HostIoPort>(io: &P, path: &str) -> RRes<String> {
    let mut c = path.to_owned();
    let mut hop: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant hop <= MC_HOPS, decreases MC_HOPS - hop))]
    while hop < MC_HOPS {
        let meta = lm(io, c.as_str(), E_SET)?;
        if !meta.is_symlink {
            break;
        }
        let target = ms(io.read_link(c.as_str()), "rl")?;
        let par = match path_parent(c.as_str()) {
            Some(v) if !v.is_empty() => v,
            _ => "/",
        };
        let n = path_join(par, target.as_str());
        if let Some(fnm) = path_file_name(n.as_str()) {
            if is_mc(fnm.as_bytes()) {
                let cpar = op(path_parent(c.as_str()), E_SET, "p")?;
                let cname = op(path_file_name(c.as_str()), E_SET, "n")?;
                let cp = can(io, cpar)?;
                return Ok(path_join(cp.as_str(), cname));
            }
        }
        c = n;
        hop = hop + 1;
    }
    can(io, c.as_str())
}

#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBSandboxPolicy as P; fn f() -> P { P { cpu_seconds_cap: 0, wall_timeout_ms: 0, max_export_bytes: 0, caps: [0; 4], diag: 0, bins: todo!() } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxPolicy {
    cpu_seconds_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    caps: [u64; 4],
    diag: usize,
    bins: [String; 4],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBSandboxPolicy {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn default_hardened<P: HostIoPort>(io: &P) -> RRes<Self> {
        let b0 = can(io, path_join(SW_BIN, HOST_BINS[0]).as_str())?;
        let b1 = can(io, path_join(SW_BIN, HOST_BINS[1]).as_str())?;
        let b2 = can(io, path_join(SW_BIN, HOST_BINS[2]).as_str())?;
        let b3 =
            canonicalize_preserving_multicall_name(io, path_join(SW_BIN, HOST_BINS[3]).as_str())?;
        Ok(Self {
            cpu_seconds_cap: DEF_CPU,
            wall_timeout_ms: DEF_WALL,
            max_export_bytes: DEF_EXP,
            caps: DEF_CAPS,
            diag: DEF_DIAG,
            bins: [b0, b1, b2, b3],
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn validate_limits(&self) -> RRes<()> {
        match v_res_lim(
            self.cpu_seconds_cap,
            self.caps,
            self.wall_timeout_ms,
            self.max_export_bytes,
        ) {
            Ok(()) => Ok(()),
            Err(e) => Err(dn(e.error_code(), "lim".to_owned())),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn with_quotas(&self, cpu: u64, as_b: u64, wall_ms: u64, max_exp: usize) -> RRes<Self> {
        let mut o = self.clone();
        o.cpu_seconds_cap = cpu;
        o.caps[0] = as_b;
        o.wall_timeout_ms = wall_ms;
        o.max_export_bytes = max_exp;
        o.validate_limits()?;
        Ok(o)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn with_hardened_limits(&self, nproc: u64, work: u64, out: u64) -> RRes<Self> {
        let mut o = self.clone();
        o.caps[1] = nproc;
        o.caps[2] = work;
        o.caps[3] = out;
        o.validate_limits()?;
        Ok(o)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreflightReport {
    checked_bytes: usize,
    line_count: usize,
    preflight_blake3: String,
    preflight_blake3_bytes: B3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PreflightReport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_bytes(&self) -> usize {
        self.checked_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn line_count(&self) -> usize {
        self.line_count
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn preflight_blake3_hex(&self) -> &str {
        self.preflight_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn preflight_blake3(&self) -> &B3 {
        &self.preflight_blake3_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        w.begin_obj();
        w.field_usize("checked_bytes", self.checked_bytes);
        w.field_usize("line_count", self.line_count);
        w.field_str("preflight_blake3", self.preflight_blake3.as_str());
        w.end_obj();
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_reg(m: &HostPathMeta) -> bool {
    is_reg_ns(m.is_symlink, m.is_file)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn preflight_check_option_b_lean_source(s: &str) -> RRes<PreflightReport> {
    let mut buf = [0u8; PRE_DCAP];
    let (checked_bytes, line_count, d) = match v_pre_diag(s.as_bytes(), &PRE_LBL, &mut buf) {
        Ok(v) => v,
        Err(n) => {
            let end = if n <= buf.len() { n } else { buf.len() };
            return Err(dn(
                E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
                utf8_lossy_empty(&buf[0..end]),
            ));
        }
    };
    Ok(PreflightReport {
        checked_bytes,
        line_count,
        preflight_blake3: bytes_to_hex(&d),
        preflight_blake3_bytes: d,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct SealedExportFile(String, String, B3, u64, Option<(u64, u64)>);

impl PartialEq for SealedExportFile {
    fn eq(&self, o: &Self) -> bool {
        (self.2, self.3) == (o.2, o.3)
    }
}

impl Eq for SealedExportFile {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SealedExportFile {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn path_verified<P: HostIoPort>(&self, io: &P) -> RRes<&str> {
        let m = lm(io, self.1.as_str(), E_SEAL)?;
        let (id, md) = umeta(&m);
        let fl = [
            is_reg(&m),
            path_starts_with(self.1.as_str(), self.0.as_str()),
        ];
        match v_smeta2(fl, [m.len, self.3], [self.4, id], [md, S_FM]) {
            Ok(()) => Ok(self.1.as_str()),
            Err(e) => Err(dn(e.error_code(), "a".to_owned())),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn read_verified<P: HostIoPort>(&self, io: &P) -> RRes<Vec<u8>> {
        let p = self.path_verified(io)?;
        io_er(io.read_file(p, Some(self.3)), E_SEAL, "o")
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cleanup<P: HostIoPort>(&self, io: &P) {
        safe_remove_private_tree(io, self.0.as_str());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn export_blake3(&self) -> B3 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn byte_len(&self) -> u64 {
        self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn seal_existing_file<P: HostIoPort>(
        io: &P,
        dir: String,
        path: String,
        n: u64,
        max: usize,
    ) -> RRes<Self> {
        if let Err(e) = set_mode_optb(io, path.as_str(), S_FM) {
            safe_remove_private_tree(io, dir.as_str());
            return Err(e);
        }
        if let Err(e) = set_mode_optb(io, dir.as_str(), S_DM) {
            safe_remove_private_tree(io, dir.as_str());
            return Err(e);
        }
        let m = match lm(io, path.as_str(), E_SEAL) {
            Ok(v) => v,
            Err(e) => {
                safe_remove_private_tree(io, dir.as_str());
                return Err(e);
            }
        };
        let bytes = match io_er(io.read_file(path.as_str(), Some(max as u64)), E_ESC, "s") {
            Ok(v) => v,
            Err(e) => {
                safe_remove_private_tree(io, dir.as_str());
                return Err(e);
            }
        };
        let b3 = blake3_hash_256(bytes.as_slice());
        let (id, mode) = umeta(&m);
        let fl = [
            is_reg(&m),
            path_starts_with(path.as_str(), dir.as_str()),
            true,
        ];
        let sw: Sow = match v_seal([n, max as u64, m.len], fl, mode, b3) {
            Ok(v) => v,
            Err(e) => {
                safe_remove_private_tree(io, dir.as_str());
                return Err(dn(e.error_code(), "e".to_owned()));
            }
        };
        Ok(Self(dir, path, sw.export_blake3(), sw.byte_len(), id))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) fn from_bytes<P: HostIoPort>(io: &P, raw: &[u8], max: usize) -> RRes<Self> {
        let n = match v_squota(0u64, raw.len(), max as u64) {
            Ok(v) => v,
            Err(e) => return Err(dn(e.error_code(), "q".to_owned())),
        };
        let dir = create_ephemeral_dir(io, "se")?;
        let path = path_join(dir.as_str(), EXP_FN);
        if let Err(e) = ms(io.write_file(path.as_str(), raw, true, None), "s") {
            safe_remove_private_tree(io, dir.as_str());
            return Err(e);
        }
        Self::seal_existing_file(io, dir, path, n, max)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedSandboxExport(SealedExportFile);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SealedSandboxExport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sealed_export(&self) -> &SealedExportFile {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn export_blake3(&self) -> B3 {
        self.0 .2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn byte_len(&self) -> u64 {
        self.0 .3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cleanup<P: HostIoPort>(&self, io: &P) {
        self.0.cleanup(io);
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SandboxExportBytes(Vec<u8>, B3);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SandboxExportBytes {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn raw_ndjson(&self) -> &[u8] {
        self.0.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn export_blake3(&self) -> B3 {
        self.1
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn audit_single_file<P: HostIoPort>(
    io: &P,
    d: &str,
    exp: &str,
    max: u64,
    rlim: bool,
    l: &str,
) -> RRes<String> {
    let entries = io_er(io.read_dir_names(d), E_CROSS, l)?;
    let cnt = entries.len();
    let (p, reg, nm, len) = if cnt == 1 {
        let name = entries[0].as_str();
        let fp = path_join(d, name);
        let m = lm(io, fp.as_str(), E_CROSS)?;
        (fp, is_reg(&m), name == exp, m.len)
    } else {
        (String::new(), false, false, 0u64)
    };
    match v_cross(cnt, [reg, nm, false, rlim], len, max, [0u8; 32]) {
        Ok(_w) => Ok(p),
        Err(e) => Err(dn(e.error_code(), l.to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_crossing_output_dir<P: HostIoPort>(io: &P, d: &str, max: usize) -> RRes<Vec<u8>> {
    let mx = max as u64;
    let p = audit_single_file(io, d, EXP_FN, mx, false, "c")?;
    let raw = match io.read_file(p.as_str(), Some(mx)) {
        Ok(v) => v,
        Err(e) => {
            if matches!(e.kind, HostIoErrorKind::QuotaExceeded) {
                match v_cross(
                    1,
                    [true, true, true, false],
                    mx.saturating_add(1),
                    mx,
                    [0u8; 32],
                ) {
                    Ok(_) => return Err(dn(E_CROSS, e.message)),
                    Err(ce) => return Err(dn(ce.error_code(), "c".to_owned())),
                }
            }
            return Err(dn(E_CROSS, concat_strs(&["r: ", e.message.as_str()])));
        }
    };
    match v_cross(
        1,
        [true, true, true, false],
        raw.len() as u64,
        mx,
        [0u8; 32],
    ) {
        Ok(_w) => Ok(raw),
        Err(e) => Err(dn(e.error_code(), "c".to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ensure_bpf_file<P: HostIoPort>(io: &P, bpf: &str) -> RRes<()> {
    if !io.is_linux_x86_64() {
        return Err(dn(E_SECCOMP, "linux".to_owned()));
    }
    if io.metadata(bpf).is_err() {
        let bpf_bytes = seccomp_bpf();
        ms(io.write_file(bpf, &bpf_bytes, false, None), "b")?;
        set_mode_optb(io, bpf, S_FM)?;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn run_bwrap_stage<P: HostIoPort>(
    io: &P,
    mut cmd: HostCmdSpec,
    bpf: &str,
    el: &mut u64,
    me: usize,
    wall: u64,
    cap: Option<usize>,
    l: &'static str,
) -> RRes<Option<SealedExportFile>> {
    ensure_bpf_file(io, bpf)?;
    let rem = if wall > *el { wall - *el } else { 1u64 };
    cmd.stdin_file = Some(bpf.to_owned());
    cmd.timeout_ms = rem;
    cmd.max_stderr_bytes = me;
    let stream_info: Option<(String, String, usize)> = match cap {
        Some(m) => {
            let dir = create_ephemeral_dir(io, "se")?;
            let path = path_join(dir.as_str(), EXP_FN);
            cmd.stream_stdout_to_file = Some(path.clone());
            cmd.max_stdout_bytes = m;
            Some((dir, path, m))
        }
        None => {
            cmd.max_stdout_bytes = me;
            None
        }
    };
    let run_res = io.run_cmd(&cmd);
    let out = match run_res {
        Ok(o) => {
            *el = (*el).saturating_add(o.elapsed_ms);
            o
        }
        Err(e) => {
            if let Some((dir, _, _)) = &stream_info {
                safe_remove_private_tree(io, dir.as_str());
            }
            let code = match e.kind {
                HostIoErrorKind::Timeout | HostIoErrorKind::OutputTruncated => E_RLIM,
                HostIoErrorKind::QuotaExceeded => E_QUOTA,
                _ => E_ESC,
            };
            return Err(dn(code, concat_strs(&[l, ": ", e.message.as_str()])));
        }
    };
    let es = utf8_lossy_empty(out.stderr.as_slice());
    let seal_res: RRes<Option<SealedExportFile>> = match stream_info {
        Some((dir, path, max_cap)) => {
            match SealedExportFile::seal_existing_file(
                io,
                dir,
                path,
                out.stdout_file_bytes,
                max_cap,
            ) {
                Ok(sef) => Ok(Some(sef)),
                Err(e) => Err(e),
            }
        }
        None => Ok(None),
    };
    let (dg, b3, bl, qe) = match &seal_res {
        Ok(Some(s)) => (es, s.2, s.3, false),
        Ok(None) => {
            let os = utf8_lossy_empty(out.stdout.as_slice());
            (
                concat_strs(&[os.as_str(), "\n", es.as_str()]),
                [0u8; 32],
                0u64,
                false,
            )
        }
        Err(d) => (es, [0u8; 32], 0u64, d.code == E_QUOTA),
    };
    let fl = [cap.is_some(), out.success, seal_res.is_ok(), qe];
    let dec = match cls_stg_a(fl, out.exit_code, dg.as_str().as_bytes(), b3, bl) {
        Ok(v) => v,
        Err(e) => {
            if let Ok(Some(ref sef)) = seal_res {
                sef.cleanup(io);
            }
            return Err(dn(e.error_code(), dg));
        }
    };
    match dec {
        SDec::Success => seal_res,
        SDec::PropagateReaderError => match seal_res {
            Err(e) => Err(e),
            Ok(Some(sef)) => {
                sef.cleanup(io);
                Err(dn(E_ESC, l.to_owned()))
            }
            Ok(None) => Err(dn(E_ESC, l.to_owned())),
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_slice_sub<'a>(s: &'a str, a: usize, b: usize) -> &'a str {
    if a <= b && b <= s.len() && s.is_char_boundary(a) && s.is_char_boundary(b) {
        let (_, tail) = s.split_at(a);
        let len = b - a;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return mid;
        }
    }
    ""
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn build_bwrap_cmd(
    s2: bool,
    has_base: bool,
    lp: &'static str,
    mn: &str,
    bo: &[usize; 12],
    bs: &str,
    b0: &str,
    ps: &[&str; 10],
    extra_roots: &[&str],
) -> RRes<HostCmdSpec> {
    let mut at = [SAtom::Lit(""); ARGV_CAP];
    let n = match bld_argv(s2, has_base, lp, S2_SH, mn.len(), bo, &mut at) {
        Ok(v) => v,
        Err(e) => return Err(dn(e.error_code(), mn.to_owned())),
    };
    let mut c = HostCmdSpec::new(b0.to_owned());
    c.clear_env = true;
    let end = if n <= at.len() { n } else { at.len() };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= end <= at@.len(), decreases end - i))]
    while i < end {
        match at[i] {
            SAtom::Lit(s) => c.args.push(s.to_owned()),
            SAtom::Buf(x, y) => c.args.push(str_slice_sub(bs, x, y).to_owned()),
            SAtom::Path(idx) => {
                let u = idx as usize;
                let s = if u < ps.len() { ps[u] } else { "" };
                c.args.push(s.to_owned());
            }
        }
        i = i + 1;
    }
    let mut ri: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= extra_roots@.len(), decreases extra_roots@.len() - ri))]
    while ri < extra_roots.len() {
        c.args.push(extra_roots[ri].to_owned());
        ri = ri + 1;
    }
    Ok(c)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn elaborate_and_export_in_sandbox_sealed<P: HostIoPort>(
    io: &P,
    p: &OptionBSandboxPolicy,
    tc: &PinnedToolchain,
    mn: &str,
    src: &str,
    roots: &[&str],
    base: Option<&str>,
) -> RRes<SealedSandboxExport> {
    let pre = preflight_check_option_b_lean_source(src)?;
    let cb = match base {
        Some(bp) => Some(can(io, bp)?),
        None => None,
    };
    let mut bb = [0u8; BNDL2_CAP];
    let q3 = [
        p.cpu_seconds_cap,
        p.wall_timeout_ms,
        p.max_export_bytes as u64,
    ];
    let (sp, bo) = match plan_bndl(
        mn.as_bytes(),
        roots,
        cb.is_some(),
        seccomp_bpf().len(),
        q3,
        p.caps,
        pre.preflight_blake3_bytes,
        &mut bb,
    ) {
        Ok(v) => v,
        Err(c) => return Err(dn(c, mn.to_owned())),
    };
    let cl = can(io, tc.lean_bin())?;
    let ce = can(io, tc.leanexport_bin())?;
    let cb_str: Option<&str> = match &cb {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let eph = create_ephemeral_dir(io, "sb")?;
    let res = elaborate_inner(
        io,
        p,
        mn,
        src,
        roots,
        cb_str,
        sp.lp,
        sp.s1_ms,
        sp.s1_fsz,
        sp.s2_ms,
        sp.max_e,
        &bo,
        &bb,
        cl.as_str(),
        ce.as_str(),
        eph.as_str(),
    );
    safe_remove_private_tree(io, eph.as_str());
    res
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn elaborate_inner<P: HostIoPort>(
    io: &P,
    p: &OptionBSandboxPolicy,
    mn: &str,
    src: &str,
    roots: &[&str],
    cb: Option<&str>,
    sp_lp: &'static str,
    sp_s1_ms: u64,
    sp_s1_fsz: u64,
    sp_s2_ms: u64,
    sp_max_e: usize,
    bo: &[usize; 12],
    bb: &[u8; BNDL2_CAP],
    cl: &str,
    ce: &str,
    eph: &str,
) -> RRes<SealedSandboxExport> {
    let bd = op(path_parent(cl), E_SET, "p")?;
    let sr = op(path_parent(bd), E_SET, "s")?;
    let ind = create_private_subdir(io, eph, SUB_IN, 0o700)?;
    let wkd = create_private_subdir(io, eph, SUB_WK, 0o700)?;
    let bs_end = if bo[11] <= bb.len() { bo[11] } else { bb.len() };
    let bs_owned = match decode_utf8_string(&bb[0..bs_end]) {
        Some(v) => v,
        None => String::new(),
    };
    let bs = bs_owned.as_str();
    let sf = path_join(ind.as_str(), str_slice_sub(bs, bo[0], bo[1]));
    ms(io.write_file(sf.as_str(), src.as_bytes(), false, None), "s")?;
    set_mode_optb(io, sf.as_str(), FM)?;
    set_mode_optb(io, ind.as_str(), DM)?;
    let bpf = path_join(eph, BPF_FN);
    let mut ems: u64 = 0;
    let cb_p = match cb {
        Some(v) => v,
        None => "",
    };
    let ps: [&str; 10] = [
        cb_p,
        wkd.as_str(),
        ind.as_str(),
        bd,
        sr,
        p.bins[1].as_str(),
        cl,
        p.bins[2].as_str(),
        ce,
        p.bins[3].as_str(),
    ];
    let c1 = build_bwrap_cmd(
        false,
        cb.is_some(),
        sp_lp,
        mn,
        bo,
        bs,
        p.bins[0].as_str(),
        &ps,
        &[],
    )?;
    let _ = run_bwrap_stage(io, c1, bpf.as_str(), &mut ems, p.diag, sp_s1_ms, None, "s1")?;
    let olean_f = audit_single_file(
        io,
        wkd.as_str(),
        str_slice_sub(bs, bo[1], bo[2]),
        sp_s1_fsz,
        true,
        "s1",
    )?;
    set_mode_optb(io, olean_f.as_str(), FM)?;
    set_mode_optb(io, wkd.as_str(), DM)?;
    let c2 = build_bwrap_cmd(
        true,
        cb.is_some(),
        sp_lp,
        mn,
        bo,
        bs,
        p.bins[0].as_str(),
        &ps,
        roots,
    )?;
    let s2 = run_bwrap_stage(
        io,
        c2,
        bpf.as_str(),
        &mut ems,
        p.diag,
        sp_s2_ms,
        Some(sp_max_e),
        "s2",
    )?;
    Ok(SealedSandboxExport(op(s2, E_ESC, "e")?))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn elaborate_and_export_in_sandbox<P: HostIoPort>(
    io: &P,
    p: &OptionBSandboxPolicy,
    tc: &PinnedToolchain,
    mn: &str,
    src: &str,
    roots: &[&str],
    base: Option<&str>,
) -> RRes<SandboxExportBytes> {
    let s = elaborate_and_export_in_sandbox_sealed(io, p, tc, mn, src, roots, base)?;
    let raw = s.0.read_verified(io);
    let eb = s.export_blake3();
    s.cleanup(io);
    Ok(SandboxExportBytes(raw?, eb))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub enum OptionBExpectedDefValue {
    ExactDefValueAst(Ast),
    ByteListMatchingBlake3 {
        is_chunked_list: bool,
        expected_blake3: B3,
        expected_len: usize,
    },
    CompanionTheoremAst(Ast),
    BehavioralSpecAstDigest {
        expected_ast_blake3: B3,
    },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBExpectedDefValue {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn clone_val(&self) -> Self {
        match self {
            Self::ExactDefValueAst(a) => Self::ExactDefValueAst(a.clone_ast()),
            Self::ByteListMatchingBlake3 {
                is_chunked_list,
                expected_blake3,
                expected_len,
            } => Self::ByteListMatchingBlake3 {
                is_chunked_list: *is_chunked_list,
                expected_blake3: *expected_blake3,
                expected_len: *expected_len,
            },
            Self::CompanionTheoremAst(a) => Self::CompanionTheoremAst(a.clone_ast()),
            Self::BehavioralSpecAstDigest {
                expected_ast_blake3,
            } => Self::BehavioralSpecAstDigest {
                expected_ast_blake3: *expected_ast_blake3,
            },
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn structural_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::ExactDefValueAst(a), Self::ExactDefValueAst(b)) => a.structural_eq(b),
            (
                Self::ByteListMatchingBlake3 {
                    is_chunked_list: c1,
                    expected_blake3: h1,
                    expected_len: l1,
                },
                Self::ByteListMatchingBlake3 {
                    is_chunked_list: c2,
                    expected_blake3: h2,
                    expected_len: l2,
                },
            ) => *c1 == *c2 && *l1 == *l2 && noble_pcc_elf_core::pqc_lms_core::ct_root_eq(h1, h2),
            (Self::CompanionTheoremAst(a), Self::CompanionTheoremAst(b)) => a.structural_eq(b),
            (
                Self::BehavioralSpecAstDigest {
                    expected_ast_blake3: h1,
                },
                Self::BehavioralSpecAstDigest {
                    expected_ast_blake3: h2,
                },
            ) => noble_pcc_elf_core::pqc_lms_core::ct_root_eq(h1, h2),
            _ => false,
        }
    }
}

impl Clone for OptionBExpectedDefValue {
    fn clone(&self) -> Self {
        self.clone_val()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct OptionBExpectedDef {
    pub name: String,
    pub expected: OptionBExpectedDefValue,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBExpectedDef {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(name: impl Into<String>, expected: OptionBExpectedDefValue) -> Self {
        Self {
            name: name.into(),
            expected,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn clone_def(&self) -> Self {
        Self {
            name: self.name.clone(),
            expected: self.expected.clone_val(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn structural_eq(&self, other: &Self) -> bool {
        self.name.as_str() == other.name.as_str() && self.expected.structural_eq(&other.expected)
    }
}

impl Clone for OptionBExpectedDef {
    fn clone(&self) -> Self {
        self.clone_def()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct OptionBTargetBinding {
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub candidate_ssa_blake3: B3,
    pub artifact_blake3: B3,
    pub theorem_name: String,
    pub expected_defs: Vec<OptionBExpectedDef>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBTargetBinding {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn clone_binding(&self) -> Self {
        let mut defs: Vec<OptionBExpectedDef> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.expected_defs@.len(), decreases self.expected_defs@.len() - i))]
        while i < self.expected_defs.len() {
            defs.push(self.expected_defs[i].clone_def());
            i = i + 1;
        }
        Self {
            spec_id: self.spec_id,
            contract_id: self.contract_id,
            abi_id: self.abi_id,
            candidate_ssa_blake3: self.candidate_ssa_blake3,
            artifact_blake3: self.artifact_blake3,
            theorem_name: self.theorem_name.clone(),
            expected_defs: defs,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn structural_eq(&self, other: &Self) -> bool {
        if !noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&self.spec_id, &other.spec_id)
            || !noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&self.contract_id, &other.contract_id)
            || !noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&self.abi_id, &other.abi_id)
            || !noble_pcc_elf_core::pqc_lms_core::ct_root_eq(
                &self.candidate_ssa_blake3,
                &other.candidate_ssa_blake3,
            )
            || !noble_pcc_elf_core::pqc_lms_core::ct_root_eq(
                &self.artifact_blake3,
                &other.artifact_blake3,
            )
            || self.theorem_name.as_str() != other.theorem_name.as_str()
            || self.expected_defs.len() != other.expected_defs.len()
        {
            return false;
        }
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.expected_defs@.len(),
                self.expected_defs@.len() == other.expected_defs@.len(),
            decreases self.expected_defs@.len() - i,
        ))]
        while i < self.expected_defs.len() {
            if !self.expected_defs[i].structural_eq(&other.expected_defs[i]) {
                return false;
            }
            i = i + 1;
        }
        true
    }
}

impl Clone for OptionBTargetBinding {
    fn clone(&self) -> Self {
        self.clone_binding()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBPinnedBaseClosure(bool, Vec<String>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBPinnedBaseClosure {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mk(sw: bool) -> Self {
        let mut ns: Vec<String> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= PROT_NS@.len(), decreases PROT_NS@.len() - i))]
        while i < PROT_NS.len() {
            ns.push(PROT_NS[i].to_owned());
            i = i + 1;
        }
        if !sw {
            let mut j: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= NBD_ENS@.len(), decreases NBD_ENS@.len() - j))]
            while j < NBD_ENS.len() {
                ns.push(NBD_ENS[j].to_owned());
                j = j + 1;
            }
        }
        Self(sw, ns)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn tbls(&self) -> [&'static [u8]; 3] {
        let (r, a) = if self.0 {
            (SW_REQ, SW_ALW)
        } else {
            (NBD_REQ, NBD_ALW)
        };
        [r.as_bytes(), CORE_PR.as_bytes(), a.as_bytes()]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn compiled_in_noble_base_defs() -> Self {
        Self::mk(false)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn compiled_in_store_world() -> Self {
        Self::mk(true)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn closure_blake3(&self) -> B3 {
        cls_b3d(self.0, self.tbls(), &PROT_NS)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn closure_id(&self) -> &'static str {
        cls_id(self.0)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn protected_namespace_prefixes(&self) -> &[String] {
        self.1.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn required_decl_count(&self) -> usize {
        cls_cntd(self.tbls(), true)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn allowed_base_decl_count(&self) -> usize {
        cls_cntd(self.tbls(), false)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
struct Meta(
    Vec<String>,
    OptionBTargetBinding,
    VerificationDepth,
    OptionBStatementAuthority,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Meta {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn clone_meta(&self) -> Self {
        let mut ax: Vec<String> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.0@.len(), decreases self.0@.len() - i))]
        while i < self.0.len() {
            ax.push(self.0[i].clone());
            i = i + 1;
        }
        Self(ax, self.1.clone_binding(), self.2, self.3)
    }
}

impl Clone for Meta {
    fn clone(&self) -> Self {
        self.clone_meta()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CountPair(usize, usize);

#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::VerifiedOptionBExport as V; fn f() -> V { V { s: todo!(), base_closure_blake3: [0; 32], t: [0; 32], c: todo!(), f: String::new(), m: todo!() } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExport {
    s: SealedExportFile,
    base_closure_blake3: [u8; 32],
    t: B3,
    c: CountPair,
    f: String,
    m: Meta,
}

impl Clone for VerifiedOptionBExport {
    fn clone(&self) -> Self {
        Self {
            s: self.s.clone(),
            base_closure_blake3: self.base_closure_blake3,
            t: self.t,
            c: self.c,
            f: self.f.clone(),
            m: self.m.clone_meta(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedOptionBExport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms(&self) -> &[String] {
        self.m.0.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn binding(&self) -> &OptionBTargetBinding {
        &self.m.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> VerificationDepth {
        self.m.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_authority(&self) -> OptionBStatementAuthority {
        self.m.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn dag_decl_count(&self) -> usize {
        self.c.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn dag_top_level_decl_count(&self) -> usize {
        self.c.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn sealed_export(&self) -> &SealedExportFile {
        &self.s
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn export_blake3(&self) -> B3 {
        self.s.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_closure_blake3(&self) -> B3 {
        self.base_closure_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn target_theorem_ast_blake3(&self) -> B3 {
        self.t
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn format_version(&self) -> &str {
        self.f.as_str()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn me<T>(r: Result<T, OptionBNoStdError>) -> RRes<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(dn(map_err(e.code), e.message)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn parse_dag_bytes(raw: &[u8]) -> RRes<ExportDag> {
    let mut dag = ExportDag::new_empty();
    let mut pos: usize = 0;
    let mut ln: usize = 0;
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant pos <= raw@.len(), decreases raw@.len() - pos))]
    while pos < raw.len() {
        let mut end = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant pos <= end <= raw@.len(), decreases raw@.len() - end))]
        while end < raw.len() && raw[end] != 0x0Au8 {
            end = end + 1;
        }
        let next_pos = if end < raw.len() { end + 1 } else { end };
        let line = &raw[pos..next_pos];
        ln = ln.saturating_add(1);
        if let Err(e) = v_line(line.len()) {
            let lns = u64_to_decimal_string(ln as u64);
            return Err(dn(
                e.error_code(),
                concat_strs(&["L", lns.as_str(), " byte limit"]),
            ));
        }
        if me(dag.ingest_ndjson_line(line, ln))? {
            any = true;
        }
        pos = next_pos;
    }
    match v_nonempty(any) {
        Ok(()) => Ok(dag),
        Err(e) => Err(dn(e.error_code(), "e".to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn export_decl_kind_eq(a: ExportDeclKind, b: ExportDeclKind) -> bool {
    match (a, b) {
        (ExportDeclKind::Axiom, ExportDeclKind::Axiom)
        | (ExportDeclKind::Def, ExportDeclKind::Def)
        | (ExportDeclKind::Thm, ExportDeclKind::Thm)
        | (ExportDeclKind::Opaque, ExportDeclKind::Opaque)
        | (ExportDeclKind::Quot, ExportDeclKind::Quot)
        | (ExportDeclKind::Ind, ExportDeclKind::Ind)
        | (ExportDeclKind::Ctor, ExportDeclKind::Ctor)
        | (ExportDeclKind::Rec, ExportDeclKind::Rec) => true,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn req_decl<'a>(
    dag: &'a ExportDag,
    nm: &str,
    want: Option<ExportDeclKind>,
) -> RRes<(u32, &'a ExportDecl)> {
    let is_t = matches!(want, Some(ExportDeclKind::Thm));
    let k = match dag.names().lookup_dotted(nm) {
        Some(v) => v,
        None => return Err(dn(rd_miss(is_t), nm.to_owned())),
    };
    let d = match dag.get_decl(k) {
        Some(v) => {
            if let Some(w) = want {
                if !export_decl_kind_eq(v.kind, w) {
                    return Err(dn(rd_miss(is_t), nm.to_owned()));
                }
            }
            v
        }
        None => return Err(dn(rd_miss(is_t), nm.to_owned())),
    };
    match v_mono(d.level_params.len(), is_t) {
        Ok(()) => Ok((k, d)),
        Err(_) => Err(dn(rd_poly(is_t), nm.to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn req_def<'a>(dag: &'a ExportDag, nm: &str) -> RRes<(u32, &'a ExportDecl, u64)> {
    let (k, d) = req_decl(dag, nm, Some(ExportDeclKind::Def))?;
    let v = op(d.value_expr, E_BIND, nm)?;
    Ok((k, d, v))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn in_prelude(dag: &ExportDag, id: u32) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= PREL_NS@.len(), decreases PREL_NS@.len() - i))]
    while i < PREL_NS.len() {
        if dag.names().in_protected_namespace(id, PREL_NS[i]) {
            return true;
        }
        i = i + 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_nb(dag: &ExportDag, d: u32, auth: &Set) -> bool {
    is_nb_decl(
        auth.contains(&d),
        dag.decls().contains_key(&d),
        in_prelude(dag, d),
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn edeps_vec(dag: &ExportDag, root: u64) -> RRes<Vec<u32>> {
    let mut deps: Set = BTreeSet::new();
    me(dag.collect_expr_deps_public(root, &mut deps))?;
    let mut out: Vec<u32> = Vec::new();
    let mut it = deps.iter();
    drain_copy_iter(&mut it, &mut out);
    Ok(out)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_pinned_base_decl_digest(raw: &[u8], nm: &str) -> RRes<B3> {
    let dag = parse_dag_bytes(raw)?;
    me(dag.compute_transitive_decl_digest(nm))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_c(e: &Ast, s: &str) -> bool {
    match e {
        Ast::Const(n) => n.as_str() == s,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn spine<'a>(mut e: &'a Ast) -> (&'a Ast, Vec<&'a Ast>) {
    let mut rev: Vec<&'a Ast> = Vec::new();
    let mut steps: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= SPINE_MAX, decreases SPINE_MAX - steps))]
    while steps < SPINE_MAX {
        match e {
            Ast::App(f, x) => {
                rev.push(&**x);
                e = &**f;
            }
            _ => break,
        }
        steps = steps + 1;
    }
    let mut a: Vec<&'a Ast> = Vec::new();
    let mut i = rev.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rev@.len(), decreases i))]
    while i > 0 {
        i = i - 1;
        a.push(rev[i]);
    }
    (e, a)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn eq_sides<'a>(mut e: &'a Ast) -> Option<(&'a Ast, &'a Ast)> {
    let mut steps: usize = 0;
    let lim: usize = 256;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= lim, decreases lim - steps))]
    while steps < lim {
        match e {
            Ast::ForallE { ty: _, body } => e = &**body,
            _ => break,
        }
        steps = steps + 1;
    }
    let (h, a) = spine(e);
    if v_eq_ar(is_c(h, SYM_EQ), a.len()) && a.len() >= 3 {
        Some((a[1], a[2]))
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_collect_consts(e: &Ast) -> BTreeSet<String> {
    use OptionBNoStdExprAst::*;
    let mut out: BTreeSet<String> = BTreeSet::new();
    let mut st: Vec<&Ast> = vec![e];
    let mut steps: usize = 0;
    let max_steps: usize = 65_536;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= max_steps, decreases max_steps - steps))]
    while steps < max_steps {
        let c = match st.pop() {
            Some(v) => v,
            None => return out,
        };
        match c {
            Const(n) | ConstLevels(n, _) => {
                let _ = out.insert(n.clone());
            }
            App(f, a) | Lam { ty: f, body: a } | ForallE { ty: f, body: a } => {
                st.push(&**f);
                st.push(&**a);
            }
            LetE { ty, val, body } => {
                st.push(&**ty);
                st.push(&**val);
                st.push(&**body);
            }
            Proj {
                type_name: n,
                idx: _,
                struct_expr: s,
            } => {
                let _ = out.insert(n.clone());
                st.push(&**s);
            }
            BVar(_) | Sort(_) | NatVal(_) | StrVal(_) => {}
        }
        steps = steps + 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ast_all_base(e: &Ast, d: &ExportDag, au: &Set) -> bool {
    let ns = d.names();
    let mut st: Vec<&Ast> = vec![e];
    let mut steps: usize = 0;
    let max_steps: usize = 65_536;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= max_steps, decreases max_steps - steps))]
    while steps < max_steps {
        let c = match st.pop() {
            Some(v) => v,
            None => return true,
        };
        match c {
            Ast::Const(n) | Ast::ConstLevels(n, _) => match ns.lookup_dotted(n.as_str()) {
                Some(k) if !is_nb(d, k, au) => {}
                _ => return false,
            },
            Ast::App(f, a) | Ast::Lam { ty: f, body: a } | Ast::ForallE { ty: f, body: a } => {
                st.push(&**f);
                st.push(&**a);
            }
            Ast::LetE { ty, val, body } => {
                st.push(&**ty);
                st.push(&**val);
                st.push(&**body);
            }
            Ast::Proj {
                type_name: n,
                idx: _,
                struct_expr: s,
            } => {
                match ns.lookup_dotted(n.as_str()) {
                    Some(k) if !is_nb(d, k, au) => {}
                    _ => return false,
                }
                st.push(&**s);
            }
            Ast::BVar(_) | Ast::Sort(_) | Ast::NatVal(_) | Ast::StrVal(_) => {}
        }
        steps = steps + 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ast_no_linked_callees(e: &Ast) -> bool {
    let mut st: Vec<&Ast> = vec![e];
    let mut steps: usize = 0;
    let max_steps: usize = 65_536;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= max_steps, decreases max_steps - steps))]
    while steps < max_steps {
        let c = match st.pop() {
            Some(v) => v,
            None => return true,
        };
        match c {
            Ast::Const(n) | Ast::ConstLevels(n, _) => {
                if n.as_str() == SW_INC || n.as_str() == SW_LC {
                    return false;
                }
            }
            Ast::App(f, a) | Ast::Lam { ty: f, body: a } | Ast::ForallE { ty: f, body: a } => {
                st.push(&**f);
                st.push(&**a);
            }
            Ast::LetE { ty, val, body } => {
                st.push(&**ty);
                st.push(&**val);
                st.push(&**body);
            }
            Ast::Proj {
                type_name: n,
                idx: _,
                struct_expr: s,
            } => {
                if n.as_str() == SW_INC || n.as_str() == SW_LC {
                    return false;
                }
                st.push(&**s);
            }
            Ast::BVar(_) | Ast::Sort(_) | Ast::NatVal(_) | Ast::StrVal(_) => {}
        }
        steps = steps + 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ast_slice_eq(a: &[&Ast], b: &[&Ast]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= a@.len(), a@.len() == b@.len(), decreases a@.len() - i))]
    while i < a.len() {
        if !a[i].structural_eq(b[i]) {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn chk_sw_arm<'a>(e: &'a Ast, nm: &str, ar: usize, nil: &Ast) -> Option<(&'a str, &'a Ast)> {
    let (l, r) = eq_sides(e)?;
    let (lh, la) = spine(l);
    let (rh, ra) = spine(r);
    let has_nil = la.len() > 1 && la[1].structural_eq(nil);
    let tail_eq =
        la.len() >= 1 && ra.len() >= 1 && ast_slice_eq(&la[1..la.len()], &ra[1..ra.len()]);
    let b4 = [is_c(lh, nm), lh.structural_eq(rh), has_nil, tail_eq];
    let ok = v_sw_arm(b4, [la.len(), ra.len(), ar]);
    if ok && !la.is_empty() && !ra.is_empty() {
        if let Ast::Const(c) = la[0] {
            return Some((c.as_str(), ra[0]));
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn companion_bound(ast: &Ast, pr: &Ast, d: &ExportDag, au: &Set) -> Vec<u32> {
    let ns = d.names();
    let mut o: Vec<u32> = Vec::new();
    if let Some((l, r)) = eq_sides(ast) {
        if ast_all_base(r, d, au) {
            if let Ast::Const(c) = l {
                if let Some(k) = ns.lookup_dotted(c.as_str()) {
                    if !au.contains(&k) {
                        o.push(k);
                    }
                }
            }
        } else if ast_all_base(l, d, au) {
            if let Ast::Const(c) = r {
                if let Some(k) = ns.lookup_dotted(c.as_str()) {
                    if !au.contains(&k) {
                        o.push(k);
                    }
                }
            }
        }
        return o;
    }
    let (h, a) = spine(ast);
    let nl = ast_no_linked_callees(pr);
    if is_sw_and(is_c(h, SYM_AND), a.len(), nl) && a.len() >= 2 {
        let nil = Ast::app(
            Ast::Const(LIST_NIL.to_owned()),
            Ast::Const(SW_LE.to_owned()),
        );
        if let (Some((c1, r1)), Some((c2, r2))) = (
            chk_sw_arm(a[0], SW_EV, 7, &nil),
            chk_sw_arm(a[1], SW_SB, 3, &nil),
        ) {
            if v_sw_conj(
                true,
                2,
                nl,
                c1 == c2,
                r1.structural_eq(r2),
                ast_all_base(r1, d, au),
            ) {
                if let Some(k) = ns.lookup_dotted(c1) {
                    if !au.contains(&k) {
                        o.push(k);
                    }
                }
            }
        }
    }
    o
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn verify_dag_pins(d: &ExportDag, pb: &OptionBPinnedBaseClosure) -> RRes<ExportDeclDigestCtx> {
    let ns = d.names();
    let ds = d.decls();
    let z = [0u8; 32];
    let mut ctx = ExportDeclDigestCtx::new();
    let tb = pb.tbls();
    let mut ax_ids: Vec<u32> = Vec::new();
    let mut ax_it = d.axioms().iter();
    drain_copy_iter(&mut ax_it, &mut ax_ids);
    let mut ai: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ai <= ax_ids@.len(), decreases ax_ids@.len() - ai))]
    while ai < ax_ids.len() {
        let ax = ax_ids[ai];
        let nm = ns.display(ax);
        let exp = cls_anyd(tb, nm.as_str().as_bytes());
        let act = match exp {
            Some(_) => me(d.compute_transitive_decl_digest_with_detail(ax, &mut ctx, 0))?.0,
            None => z,
        };
        let exp_v = match exp {
            Some(v) => v,
            None => z,
        };
        match v_ax_pin(nm.as_str().as_bytes(), exp.is_some(), &act, &exp_v) {
            Ok(()) => {}
            Err(e) => return Err(dn(e.error_code(), nm)),
        }
        ai = ai + 1;
    }
    let reqs = [true, false];
    let mut ri: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= 2, decreases 2 - ri))]
    while ri < 2 {
        let req = reqs[ri];
        let mut cur = ClsCur::new();
        let mut kb = [0u8; PK_LEN];
        let mut guard: usize = 0;
        let max_g: usize = 4096;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant guard <= max_g, decreases max_g - guard))]
        while guard < max_g {
            let (kl, exp) = match cls_nextd(tb, req, &mut cur, &mut kb) {
                Some(v) => v,
                None => break,
            };
            let end = if kl <= kb.len() { kl } else { kb.len() };
            let nm_owned = match decode_utf8_string(&kb[0..end]) {
                Some(v) => v,
                None => String::new(),
            };
            let nm = nm_owned.as_str();
            let ko = match ns.lookup_dotted(nm) {
                Some(k) if ds.contains_key(&k) => Some(k),
                _ => None,
            };
            let act = match ko {
                Some(k) => me(d.compute_transitive_decl_digest_with_detail(k, &mut ctx, 0))?.0,
                None => z,
            };
            match v_base_pin(req, ko.is_some(), &act, &exp) {
                Ok(()) => {}
                Err(e) => return Err(dn(e.error_code(), nm.to_owned())),
            }
            guard = guard + 1;
        }
        ri = ri + 1;
    }
    let mut decl_keys: Vec<u32> = Vec::new();
    let mut dk_it = ds.keys();
    drain_copy_iter(&mut dk_it, &mut decl_keys);
    let mut ki: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ki <= decl_keys@.len(), decreases decl_keys@.len() - ki))]
    while ki < decl_keys.len() {
        let k = decl_keys[ki];
        let mut prot = false;
        let mut pi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant pi <= pb.1@.len(), decreases pb.1@.len() - pi))]
        while pi < pb.1.len() {
            if ns.in_protected_namespace(k, pb.1[pi].as_str()) {
                prot = true;
            }
            pi = pi + 1;
        }
        match v_prot_ns(prot, ctx.authorized.contains(&k)) {
            Ok(()) => {}
            Err(e) => return Err(dn(e.error_code(), ns.display(k))),
        }
        ki = ki + 1;
    }
    Ok(ctx)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Statement<'a> {
    External(&'a OptionBTargetBinding, &'a Ast),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn nb_deps(d: &ExportDag, id: u64, bs: &Set) -> RRes<Vec<u32>> {
    let raw = edeps_vec(d, id)?;
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= raw@.len(), decreases raw@.len() - i))]
    while i < raw.len() {
        let x = raw[i];
        if is_nb(d, x, bs) {
            out.push(x);
        }
        i = i + 1;
    }
    Ok(out)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn check_prelude_closure(d: &ExportDag, bs: &Set, rs: &[u64], l: &str) -> RRes<()> {
    let ds = d.decls();
    let mut vi: Set = BTreeSet::new();
    let mut q: Vec<u64> = Vec::new();
    let mut ri: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= rs@.len(), decreases rs@.len() - ri))]
    while ri < rs.len() {
        q.push(rs[ri]);
        ri = ri + 1;
    }
    let mut steps: usize = 0;
    let max_steps: usize = 65_536;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= max_steps, decreases max_steps - steps))]
    while steps < max_steps {
        let id = match q.pop() {
            Some(v) => v,
            None => return Ok(()),
        };
        let deps = edeps_vec(d, id)?;
        let mut di: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= deps@.len(), decreases deps@.len() - di))]
        while di < deps.len() {
            let p = deps[di];
            if need_prel(bs.contains(&p), ds.contains_key(&p)) {
                match v_prel_iso(in_prelude(d, p)) {
                    Ok(()) => {}
                    Err(e) => return Err(dn(e.error_code(), l.to_owned())),
                }
                let mut cands: Vec<u32> = vec![p];
                if let Some(sibs) = d.inductive_siblings(p) {
                    let mut si: usize = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant si <= sibs@.len(), decreases sibs@.len() - si))]
                    while si < sibs.len() {
                        cands.push(sibs[si]);
                        si = si + 1;
                    }
                }
                let mut ci: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= cands@.len(), decreases cands@.len() - ci))]
                while ci < cands.len() {
                    let n = cands[ci];
                    if vi.insert(n) {
                        if let Some(x) = ds.get(&n) {
                            q.push(x.type_expr);
                            if let Some(ve) = x.value_expr {
                                q.push(ve);
                            }
                        }
                    }
                    ci = ci + 1;
                }
            }
            di = di + 1;
        }
        steps = steps + 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn has_artifact_def(defs: &[OptionBExpectedDef], expected_b3: B3) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= defs@.len(), decreases defs@.len() - i))]
    while i < defs.len() {
        match defs[i].expected {
            OptionBExpectedDefValue::ByteListMatchingBlake3 {
                expected_blake3: h,
                is_chunked_list: _,
                expected_len: _,
            } => {
                if noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&h, &expected_b3) {
                    return true;
                }
            }
            OptionBExpectedDefValue::ExactDefValueAst(_)
            | OptionBExpectedDefValue::CompanionTheoremAst(_)
            | OptionBExpectedDefValue::BehavioralSpecAstDigest {
                expected_ast_blake3: _,
            } => {}
        }
        i = i + 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn verify_sealed<P: HostIoPort>(
    io: &P,
    s: &SealedExportFile,
    st: Statement<'_>,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    use OptionBExpectedDefValue::*;
    let (b, pr, au, dp) = match st {
        Statement::External(b, p) => (
            b,
            p,
            OptionBStatementAuthority::LegacyCallerSupplied,
            VerificationDepth::StatementChecked,
        ),
        Statement::Consumer(c) => (
            c.binding(),
            c.expected_theorem_ast(),
            c.authority(),
            c.depth(),
        ),
    };
    if validate_artifact_byte_binding(has_artifact_def(
        b.expected_defs.as_slice(),
        b.artifact_blake3,
    ))
    .is_err()
    {
        return Err(dn(E_MAD, "a".to_owned()));
    }
    let raw = s.read_verified(io)?;
    let d = parse_dag_bytes(raw.as_slice())?;
    let fv = op(d.format_version(), E_EXP, "v")?.to_owned();
    let bs = verify_dag_pins(&d, pb)?.authorized;
    let ns = d.names();
    let ds = d.decls();
    let cn = matches!(au, OptionBStatementAuthority::ConsumerGenerated);
    let ax_p = PINNED_OPTB_PERMITTED_AXIOM_PINS;
    let mut ax_present = [false; 3];
    let mut ai: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ai <= 3, decreases 3 - ai))]
    while ai < 3 {
        ax_present[ai] = match ns.lookup_dotted(ax_p[ai].0) {
            Some(id) => d.axioms().contains(&id),
            None => false,
        };
        ai = ai + 1;
    }
    let am = ax_mask3(ax_present);
    let mut ax: Vec<String> = Vec::new();
    let mut aj: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant aj <= 3, decreases 3 - aj))]
    while aj < 3 {
        if ax_has(am, aj) {
            ax.push(ax_p[aj].0.to_owned());
        }
        aj = aj + 1;
    }
    let (_, thm) = req_decl(&d, b.theorem_name.as_str(), Some(ExportDeclKind::Thm))?;
    if let Err(e) = me(d.verify_exact_ast_public(thm.type_expr, pr, E_PROP)) {
        return Err(dn(thm_mm(cn), e.message));
    }
    let tb = me(d.expr_merkle_digest(thm.type_expr))?;
    check_prelude_closure(&d, &bs, &[thm.type_expr], b.theorem_name.as_str())?;
    let empty_b: &[u8] = "".as_bytes();
    let mut ba: [&[u8]; 5] = [empty_b; 5];
    let mut bi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant bi <= 5, decreases 5 - bi))]
    while bi < 5 {
        let idn = BIND_DEFS[bi];
        let (_, _, vid) = req_def(&d, idn)?;
        let sid = me(d.strip_mdata_id(vid))?;
        if let Some(ExportExpr::Lit(ExportLit::StrVal(a))) = d.get_expr(sid) {
            ba[bi] = a.as_str().as_bytes();
        }
        bi = bi + 1;
    }
    let ex5 = [
        b.spec_id,
        b.contract_id,
        b.abi_id,
        b.candidate_ssa_blake3,
        b.artifact_blake3,
    ];
    if let Err(idx) = v_bind5v(ba, ex5) {
        let lbl = if idx < BIND_DEFS.len() {
            BIND_DEFS[idx]
        } else {
            "bind"
        };
        return Err(dn(E_BIND, lbl.to_owned()));
    }
    let mut vb: Set = BTreeSet::new();
    let mut ev: Vec<(&str, u64, bool)> = Vec::new();
    let mut sd: Vec<(&str, u32)> = Vec::new();
    let mut di: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= b.expected_defs@.len(), decreases b.expected_defs@.len() - di))]
    while di < b.expected_defs.len() {
        let OptionBExpectedDef { name, expected } = &b.expected_defs[di];
        let n = name.as_str();
        match expected {
            ExactDefValueAst(a) => {
                let (k, x, v) = req_def(&d, n)?;
                if let Err(e) = me(d.verify_exact_ast_public(v, a, E_PROP)) {
                    return Err(dn(E_VM, e.message));
                }
                check_prelude_closure(&d, &bs, &[x.type_expr, v], n)?;
                let _ = vb.insert(k);
                ev.push((n, v, false));
            }
            ByteListMatchingBlake3 {
                is_chunked_list: c,
                expected_blake3: h,
                expected_len: l,
            } => {
                let (k, x, v) = req_def(&d, n)?;
                let lay = if *c { Bll::ChunkedListU8 } else { Bll::FlatU8 };
                let dec = me(d.decode_bytes_def_with_base(n, lay, &bs))?;
                check_prelude_closure(&d, &bs, &[x.type_expr, v], n)?;
                let _ = vb.insert(k);
                let dec_b3 = blake3_hash_256(dec.as_slice());
                if v_blist_eq(dec.len(), *l, dec_b3, *h).is_err() {
                    return Err(dn(E_BIND, n.to_owned()));
                }
            }
            CompanionTheoremAst(a) => {
                let (k, ct) = req_decl(&d, n, Some(ExportDeclKind::Thm))?;
                me(d.verify_exact_ast_public(ct.type_expr, a, E_PROP))?;
                check_prelude_closure(&d, &bs, &[ct.type_expr], n)?;
                let _ = vb.insert(k);
                ev.push((n, ct.type_expr, false));
                let cb_ids = companion_bound(a, pr, &d, &bs);
                let mut ci: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant ci <= cb_ids@.len(), decreases cb_ids@.len() - ci))]
                while ci < cb_ids.len() {
                    let _ = vb.insert(cb_ids[ci]);
                    ci = ci + 1;
                }
            }
            BehavioralSpecAstDigest {
                expected_ast_blake3: h,
            } => {
                let (k, x) = req_decl(&d, n, None)?;
                let is_d = matches!(x.kind, ExportDeclKind::Def);
                let is_t = matches!(x.kind, ExportDeclKind::Thm);
                let hv = x.value_expr.is_some();
                let hnb = if is_d && hv {
                    let t_nb = nb_deps(&d, x.type_expr, &bs)?;
                    let v_id = match x.value_expr {
                        Some(v) => v,
                        None => 0u64,
                    };
                    let v_nb = nb_deps(&d, v_id, &bs)?;
                    !t_nb.is_empty() || !v_nb.is_empty()
                } else {
                    false
                };
                let eq = match sel_bexpr(is_d, is_t, x.value_expr, x.type_expr) {
                    Some(ei) => {
                        let d_h = me(d.expr_merkle_digest(ei))?;
                        noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&d_h, h)
                    }
                    None => false,
                };
                let act = match v_bspec6([cn, is_d, hv, is_t, hnb, eq]) {
                    Ok(v) => v,
                    Err(e) => return Err(dn(e.error_code(), n.to_owned())),
                };
                match act {
                    BAct::BindDefAndRecord => {
                        let v = op(x.value_expr, E_BIND, n)?;
                        check_prelude_closure(&d, &bs, &[x.type_expr, v], n)?;
                        let _ = vb.insert(k);
                        ev.push((n, v, false));
                        ev.push((n, x.type_expr, false));
                        sd.push((n, k));
                    }
                    BAct::RecordCompanion => {
                        check_prelude_closure(&d, &bs, &[x.type_expr], n)?;
                        ev.push((n, x.type_expr, true));
                    }
                }
            }
        }
        di = di + 1;
    }
    let tn = nb_deps(&d, thm.type_expr, &bs)?;
    let mut vbv: Vec<u32> = Vec::new();
    let mut vb_it = vb.iter();
    drain_copy_iter(&mut vb_it, &mut vbv);
    match v_nb_all(tn.as_slice(), vbv.as_slice()) {
        Ok(()) => {}
        Err(e) => return Err(dn(e.error_code(), b.theorem_name.clone())),
    }
    let mut ei: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ei <= ev@.len(), decreases ev@.len() - ei))]
    while ei < ev.len() {
        let (n, id, co) = ev[ei];
        let deps = nb_deps(&d, id, &bs)?;
        match v_ev_both(co, deps.as_slice(), vbv.as_slice(), tn.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(dn(e.error_code(), n.to_owned())),
        }
        ei = ei + 1;
    }
    let mut si: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant si <= sd@.len(), decreases sd@.len() - si))]
    while si < sd.len() {
        let (sn, sk) = sd[si];
        match v_sd_conn(sk, tn.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(dn(e.error_code(), sn.to_owned())),
        }
        si = si + 1;
    }
    let cnt = [ds.len(), d.top_level_decl_count(), b.expected_defs.len()];
    let sw: Sbw = match v_esum_p(
        b.theorem_name.as_str().as_bytes(),
        [cn, matches!(dp, VerificationDepth::SpecVerified)],
        cnt,
    ) {
        Ok(v) => v,
        Err(e) => return Err(dn(e.error_code(), b.theorem_name.clone())),
    };
    Ok(VerifiedOptionBExport {
        s: s.clone(),
        base_closure_blake3: pb.closure_blake3(),
        t: tb,
        c: CountPair(sw.artifact_len(), sw.max_stack_bytes() as usize),
        f: fv,
        m: Meta(ax, b.clone_binding(), dp, au),
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_option_b_export_file<P: HostIoPort>(
    io: &P,
    s: &SealedExportFile,
    b: &OptionBTargetBinding,
    p: &Ast,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    verify_sealed(io, s, Statement::External(b, p), pb)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_option_b_export_bytes_bounded<P: HostIoPort>(
    io: &P,
    raw: &[u8],
    max: usize,
    b: &OptionBTargetBinding,
    p: &Ast,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    let sef = SealedExportFile::from_bytes(io, raw, max)?;
    match verify_sealed(io, &sef, Statement::External(b, p), pb) {
        Ok(v) => Ok(v),
        Err(e) => {
            sef.cleanup(io);
            Err(e)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn verify_statement<P: HostIoPort>(
    io: &P,
    raw: &[u8],
    stmt: Statement<'_>,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    let sef = SealedExportFile::from_bytes(io, raw, nz_quota(raw.len()))?;
    match verify_sealed(io, &sef, stmt, pb) {
        Ok(v) => Ok(v),
        Err(e) => {
            sef.cleanup(io);
            Err(e)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_option_b_export<P: HostIoPort>(
    io: &P,
    raw: &[u8],
    b: &OptionBTargetBinding,
    p: &Ast,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    verify_statement(io, raw, Statement::External(b, p), pb)
}

#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBReplayVerdict as V; fn f() -> V { V { export_blake3: [0; 32], c: todo!(), nanoda_stack_size_bytes: 0, leanchecker_paranoid_passed: false, m: todo!() } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct OptionBReplayVerdict {
    export_blake3: [u8; 32],
    c: CountPair,
    nanoda_stack_size_bytes: u64,
    leanchecker_paranoid_passed: bool,
    m: Meta,
}

impl Clone for OptionBReplayVerdict {
    fn clone(&self) -> Self {
        Self {
            export_blake3: self.export_blake3,
            c: self.c,
            nanoda_stack_size_bytes: self.nanoda_stack_size_bytes,
            leanchecker_paranoid_passed: self.leanchecker_paranoid_passed,
            m: self.m.clone_meta(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBReplayVerdict {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms(&self) -> &[String] {
        self.m.0.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn binding(&self) -> &OptionBTargetBinding {
        &self.m.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> VerificationDepth {
        self.m.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_authority(&self) -> OptionBStatementAuthority {
        self.m.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nanoda_declarations_checked(&self) -> usize {
        self.c.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn con_ron_declarations_checked(&self) -> usize {
        self.c.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn export_blake3(&self) -> B3 {
        self.export_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nanoda_stack_size_bytes(&self) -> u64 {
        self.nanoda_stack_size_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn leanchecker_paranoid_passed(&self) -> bool {
        self.leanchecker_paranoid_passed
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn trust_model(&self) -> &'static str {
        RELEASE_TRUST_MODEL
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConRonJobs(u8);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ConRonJobs {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const MIN: u8 = CR_MIN;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const MAX: u8 = CR_MAX;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn get(self) -> u8 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(j: u8) -> RRes<Self> {
        match v_jobs(j) {
            Ok(v) => Ok(Self(v)),
            Err(_) => Err(dn(E_POL, u64_to_decimal_string(j as u64))),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn auto_safe<P: HostIoPort>(io: &P) -> Self {
        let p = io.available_parallelism();
        let lims = match io.read_file("/proc/self/limits", Some(65_536)) {
            Ok(b) => b,
            Err(_) => Vec::new(),
        };
        Self(safe_jobs(p, lims.as_slice()))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_pinned_con_ron_ndjson_bytes<P: HostIoPort>(
    io: &P,
    raw: &[u8],
    exp: usize,
    bin: &str,
    ms_to: u64,
    l: &str,
) -> RRes<(usize, String)> {
    let sha = PINNED_CON_RON_435_SHA256;
    let a = match verify_nix_store_anchored_path(io, bin, PINNED_LEAN_435_STORE_PREFIX, "c") {
        Ok(v) => v,
        Err(e) => return Err(dn(E_WUK, concat_strs(&["c: ", e.message.as_str()]))),
    };
    let is_f = io_er(io.metadata(a.as_str()), E_WUK, "m")?.is_file;
    let gs = match hash_file_sha256_hex(io, a.as_str()) {
        Ok(v) => v,
        Err(e) => return Err(dn(E_WUK, concat_strs(&["h: ", e.message.as_str()]))),
    };
    match v_cr_pin(is_f, gs.as_str().as_bytes(), sha.as_bytes()) {
        Ok(()) => {}
        Err(e) => return Err(dn(e.error_code(), "p".to_owned())),
    }
    let eph = create_ephemeral_dir(io, "cr")?;
    let res = run_con_ron_inner(
        io,
        raw,
        exp,
        a.as_str(),
        gs.as_str(),
        sha,
        is_f,
        ms_to,
        l,
        eph.as_str(),
    );
    safe_remove_private_tree(io, eph.as_str());
    res
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn run_con_ron_inner<P: HostIoPort>(
    io: &P,
    raw: &[u8],
    exp: usize,
    a: &str,
    gs: &str,
    sha: &'static str,
    is_f: bool,
    ms_to: u64,
    l: &str,
    eph: &str,
) -> RRes<(usize, String)> {
    let f = path_join(eph, EXP_FN);
    io_er(io.write_file(f.as_str(), raw, false, None), E_CRB, l)?;
    set_mode_optb(io, f.as_str(), S_FM)?;
    let mut c = HostCmdSpec::new(a.to_owned());
    c.clear_env = true;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= CR_ARGS@.len(), decreases CR_ARGS@.len() - i))]
    while i < CR_ARGS.len() {
        c.args.push(CR_ARGS[i].to_owned());
        i = i + 1;
    }
    c.args.push(f);
    let out = run_pinned_cmd_bounded(io, c, clamp_cr(ms_to), "c", MAX_DIAG, MAX_DIAG)?;
    let n = match classify_con_ron_outcome(&out, l) {
        Ok(v) => v,
        Err(e) => return Err(dn(E_CRB, e.message)),
    };
    let b3 = blake3_hash_256(raw);
    let bw: Sow = match v_cr_fin(
        is_f,
        [gs.as_bytes(), sha.as_bytes()],
        [n, exp],
        b3,
        raw.len() as u64,
    ) {
        Ok(v) => v,
        Err(e) => return Err(dn(e.error_code(), l.to_owned())),
    };
    Ok((bw.con_ron_decls(), sha.to_owned()))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn replay_option_b_export_triple_kernel_with_jobs<P: HostIoPort>(
    io: &P,
    v: &VerifiedOptionBExport,
    tc: &PinnedToolchain,
    ms_to: u64,
    jobs: ConRonJobs,
) -> RRes<OptionBReplayVerdict> {
    let eph = create_ephemeral_dir(io, "rp")?;
    let res = replay_triple_inner(io, v, tc, ms_to, jobs, eph.as_str());
    safe_remove_private_tree(io, eph.as_str());
    res
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn replay_triple_inner<P: HostIoPort>(
    io: &P,
    v: &VerifiedOptionBExport,
    tc: &PinnedToolchain,
    ms_to: u64,
    jobs: ConRonJobs,
    eph: &str,
) -> RRes<OptionBReplayVerdict> {
    let CountPair(ed, et) = v.c;
    let l = v.m.1.theorem_name.as_str();
    let ja = jobs_flag(jobs.get());
    let exp_p = v.s.path_verified(io)?;
    let cfg = path_join(eph, NCFG_FN);
    write_nanoda_8mb_config(io, cfg.as_str(), exp_p, E_RIO)?;
    let mut c_nan = HostCmdSpec::new(tc.nanoda_bin().to_owned());
    c_nan.args.push(cfg);
    let s_nan = prepare_scrubbed_tool(io, eph, STG_NAN, c_nan, tc, &[], ms_to)?;
    let mut c_cr = HostCmdSpec::new(tc.con_ron_bin().to_owned());
    c_cr.args.push(CR_VER.to_owned());
    c_cr.args.push(ja.to_owned());
    c_cr.args.push(exp_p.to_owned());
    let s_cr = prepare_scrubbed_tool(io, eph, STG_CR, c_cr, tc, &[], ms_to)?;
    let mut c_par = HostCmdSpec::new(tc.leanchecker_paranoid_bin().to_owned());
    let mut pi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant pi <= PAR_ARGS@.len(), decreases PAR_ARGS@.len() - pi))]
    while pi < PAR_ARGS.len() {
        c_par.args.push(PAR_ARGS[pi].to_owned());
        pi = pi + 1;
    }
    c_par.args.push(exp_p.to_owned());
    let s_par = prepare_scrubbed_tool(io, eph, STG_PAR, c_par, tc, &[], ms_to)?;
    let outs = io.run_cmds_parallel(&[s_nan, s_cr, s_par]);
    if outs.len() != 3 {
        return Err(dn(E_RIO, "parallel result count mismatch".to_owned()));
    }
    let no = decode_cmd_result(&outs[0], STG_NAN)?;
    match v_nan_step(no.0, no.1, parse_nanoda_checked_count(no.2.as_str()), ed) {
        Ok(_) => {}
        Err(e) => return Err(dn(e.error_code(), no.3)),
    }
    let cro = decode_cmd_result(&outs[1], STG_CR)?;
    let cc = classify_con_ron_outcome(&cro, l)?;
    match v_cr_step(cc, et) {
        Ok(()) => {}
        Err(e) => return Err(dn(e.error_code(), l.to_owned())),
    }
    let po = decode_cmd_result(&outs[2], STG_PAR)?;
    let s3 = [
        no.2.as_str().as_bytes(),
        po.2.as_str().as_bytes(),
        po.3.as_str().as_bytes(),
    ];
    let rw: Sow = match v_tk_fin(
        [no.0, po.0],
        [no.1, po.1],
        s3,
        [ed, cc, et],
        jobs.get(),
        v.s.3,
        v.s.2,
    ) {
        Ok(w) => w,
        Err(e) => return Err(dn(e.error_code(), l.to_owned())),
    };
    let _ = v.s.path_verified(io)?;
    Ok(OptionBReplayVerdict {
        export_blake3: rw.export_blake3(),
        c: CountPair(rw.nanoda_decls(), rw.con_ron_decls()),
        nanoda_stack_size_bytes: rw.nanoda_stack_bytes(),
        leanchecker_paranoid_passed: rw.leanchecker_paranoid_passed(),
        m: v.m.clone_meta(),
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn replay_option_b_export_triple_kernel<P: HostIoPort>(
    io: &P,
    v: &VerifiedOptionBExport,
    tc: &PinnedToolchain,
    ms_to: u64,
) -> RRes<OptionBReplayVerdict> {
    let jobs = ConRonJobs::auto_safe(io);
    replay_option_b_export_triple_kernel_with_jobs(io, v, tc, ms_to, jobs)
}
