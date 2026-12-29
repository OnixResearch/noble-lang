#![forbid(unsafe_code)]
use crate::option_b_dag::{decode_utf8_string, utf8_lossy_empty};
use alloc::{
    borrow::ToOwned,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostIoErrorKind {
    NotFound,
    AlreadyExists,
    PermissionDenied,
    Timeout,
    OutputTruncated,
    QuotaExceeded,
    UnsupportedPlatform,
    Other,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostIoError {
    pub kind: HostIoErrorKind,
    pub message: String,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HostIoError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(kind: HostIoErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_kind(kind: HostIoErrorKind) -> Self {
        let msg = match kind {
            HostIoErrorKind::NotFound => "not found",
            HostIoErrorKind::AlreadyExists => "already exists",
            HostIoErrorKind::PermissionDenied => "permission denied",
            HostIoErrorKind::Timeout => "command timed out",
            HostIoErrorKind::OutputTruncated => "command output truncated",
            HostIoErrorKind::QuotaExceeded => "I/O quota exceeded",
            HostIoErrorKind::UnsupportedPlatform => "unsupported platform",
            HostIoErrorKind::Other => "host I/O error",
        };
        Self {
            kind,
            message: msg.to_owned(),
        }
    }
}
impl fmt::Display for HostIoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}
impl core::error::Error for HostIoError {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostPathMeta {
    pub exists: bool,
    pub is_symlink: bool,
    pub is_file: bool,
    pub is_dir: bool,
    pub uid: u32,
    pub mode: u32,
    pub len: u64,
    pub dev: u64,
    pub ino: u64,
    pub has_unix_meta: bool,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostCmdSpec {
    pub program: String,
    pub args: Vec<String>,
    pub cwd: Option<String>,
    pub clear_env: bool,
    pub envs: Vec<(String, String)>,
    pub stdin_file: Option<String>,
    pub timeout_ms: u64,
    pub max_stdout_bytes: usize,
    pub max_stderr_bytes: usize,
    pub stream_stdout_to_file: Option<String>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HostCmdSpec {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(program: String) -> Self {
        Self {
            program,
            args: Vec::new(),
            cwd: None,
            clear_env: false,
            envs: Vec::new(),
            stdin_file: None,
            timeout_ms: 60_000,
            max_stdout_bytes: 16 << 20,
            max_stderr_bytes: 16 << 20,
            stream_stdout_to_file: None,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostCmdOutput {
    pub success: bool,
    pub exit_code: Option<i32>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub stdout_file_bytes: u64,
    pub elapsed_ms: u64,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FsOp<'a> {
    SetMode(&'a str, u32),
    RemoveFile(&'a str),
    RemoveDir(&'a str),
    Rename(&'a str, &'a str),
    HardLink(&'a str, &'a str),
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FsResolveOp {
    Canonicalize,
    ReadLink,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FsStatOp {
    FollowLinks,
    SymlinkMeta,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostMetricOp {
    ProcessId,
    NextTempSeq,
    AvailableParallelism,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StdioStream {
    Stdout,
    Stderr,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait HostIoPrimitives {
    fn read_file_prim(&self, path: &str, max_bytes: Option<u64>) -> Result<Vec<u8>, HostIoError>;
    /// Opens and writes `path`, returning `(created_new_file, write_result)`.
    /// `created_new_file` is `true` only when `create_new == true` and `open` created `path`.
    fn write_file_prim(
        &self,
        path: &str,
        bytes: &[u8],
        create_new: bool,
        mode: Option<u32>,
    ) -> (bool, Result<(), HostIoError>);
    fn create_dir_prim(
        &self,
        path: &str,
        recursive: bool,
        mode: Option<u32>,
    ) -> Result<(), HostIoError>;
    fn fs_op(&self, op: FsOp<'_>) -> Result<(), HostIoError>;
    fn fs_resolve_op(&self, op: FsResolveOp, path: &str) -> Result<String, HostIoError>;
    fn fs_stat_op(&self, op: FsStatOp, path: &str) -> Result<HostPathMeta, HostIoError>;
    fn read_dir_names_prim(&self, path: &str) -> Result<Vec<String>, HostIoError>;
    fn env_var_prim(&self, key: &str) -> Option<String>;
    fn host_metric(&self, op: HostMetricOp) -> u64;
    fn run_cmd_prim(&self, spec: &HostCmdSpec) -> Result<HostCmdOutput, HostIoError>;
    fn run_cmds_parallel_prim(
        &self,
        specs: &[HostCmdSpec],
    ) -> Vec<Result<HostCmdOutput, HostIoError>>;
    fn write_stdio(&self, stream: StdioStream, text: &str);
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait HostIoPort {
    fn read_file(&self, path: &str, max_bytes: Option<u64>) -> Result<Vec<u8>, HostIoError>;
    fn write_file(
        &self,
        path: &str,
        bytes: &[u8],
        create_new: bool,
        mode: Option<u32>,
    ) -> Result<(), HostIoError>;
    fn set_mode(&self, path: &str, mode: u32) -> Result<(), HostIoError>;
    fn create_dir(&self, path: &str, recursive: bool, mode: Option<u32>)
        -> Result<(), HostIoError>;
    fn remove_file(&self, path: &str) -> Result<(), HostIoError>;
    fn remove_dir(&self, path: &str) -> Result<(), HostIoError>;
    fn rename(&self, from: &str, to: &str) -> Result<(), HostIoError>;
    fn hard_link(&self, src: &str, dst: &str) -> Result<(), HostIoError>;
    fn canonicalize(&self, path: &str) -> Result<String, HostIoError>;
    fn read_link(&self, path: &str) -> Result<String, HostIoError>;
    fn symlink_metadata(&self, path: &str) -> Result<HostPathMeta, HostIoError>;
    fn metadata(&self, path: &str) -> Result<HostPathMeta, HostIoError>;
    fn read_dir_names(&self, path: &str) -> Result<Vec<String>, HostIoError>;
    fn env_var(&self, key: &str) -> Option<String>;
    fn process_id(&self) -> u32;
    fn next_temp_seq(&self) -> u64;
    fn available_parallelism(&self) -> usize;
    fn run_cmd(&self, spec: &HostCmdSpec) -> Result<HostCmdOutput, HostIoError>;
    fn run_cmds_parallel(&self, specs: &[HostCmdSpec]) -> Vec<Result<HostCmdOutput, HostIoError>>;
    fn write_stdout(&self, text: &str);
    fn write_stderr(&self, text: &str);
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: HostIoPrimitives> HostIoPort for T {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn read_file(&self, path: &str, max_bytes: Option<u64>) -> Result<Vec<u8>, HostIoError> {
        self.read_file_prim(path, max_bytes)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_file(
        &self,
        path: &str,
        bytes: &[u8],
        create_new: bool,
        mode: Option<u32>,
    ) -> Result<(), HostIoError> {
        let (created_new, write_res) = self.write_file_prim(path, bytes, create_new, mode);
        let final_res = match write_res {
            Ok(()) => match mode {
                Some(m) => self.fs_op(FsOp::SetMode(path, m)),
                None => Ok(()),
            },
            Err(e) => Err(e),
        };
        if final_res.is_err() && created_new {
            let _ = self.fs_op(FsOp::RemoveFile(path));
        }
        final_res
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn set_mode(&self, path: &str, mode: u32) -> Result<(), HostIoError> {
        self.fs_op(FsOp::SetMode(path, mode))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn create_dir(
        &self,
        path: &str,
        recursive: bool,
        mode: Option<u32>,
    ) -> Result<(), HostIoError> {
        self.create_dir_prim(path, recursive, mode)?;
        if recursive {
            if let Some(m) = mode {
                return self.fs_op(FsOp::SetMode(path, m));
            }
        }
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn remove_file(&self, path: &str) -> Result<(), HostIoError> {
        self.fs_op(FsOp::RemoveFile(path))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn remove_dir(&self, path: &str) -> Result<(), HostIoError> {
        self.fs_op(FsOp::RemoveDir(path))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rename(&self, from: &str, to: &str) -> Result<(), HostIoError> {
        self.fs_op(FsOp::Rename(from, to))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hard_link(&self, src: &str, dst: &str) -> Result<(), HostIoError> {
        self.fs_op(FsOp::HardLink(src, dst))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn canonicalize(&self, path: &str) -> Result<String, HostIoError> {
        self.fs_resolve_op(FsResolveOp::Canonicalize, path)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn read_link(&self, path: &str) -> Result<String, HostIoError> {
        self.fs_resolve_op(FsResolveOp::ReadLink, path)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn symlink_metadata(&self, path: &str) -> Result<HostPathMeta, HostIoError> {
        self.fs_stat_op(FsStatOp::SymlinkMeta, path)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn metadata(&self, path: &str) -> Result<HostPathMeta, HostIoError> {
        self.fs_stat_op(FsStatOp::FollowLinks, path)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn read_dir_names(&self, path: &str) -> Result<Vec<String>, HostIoError> {
        self.read_dir_names_prim(path)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn env_var(&self, key: &str) -> Option<String> {
        self.env_var_prim(key)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn process_id(&self) -> u32 {
        self.host_metric(HostMetricOp::ProcessId) as u32
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn next_temp_seq(&self) -> u64 {
        self.host_metric(HostMetricOp::NextTempSeq)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn available_parallelism(&self) -> usize {
        self.host_metric(HostMetricOp::AvailableParallelism) as usize
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn run_cmd(&self, spec: &HostCmdSpec) -> Result<HostCmdOutput, HostIoError> {
        self.run_cmd_prim(spec)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn run_cmds_parallel(&self, specs: &[HostCmdSpec]) -> Vec<Result<HostCmdOutput, HostIoError>> {
        self.run_cmds_parallel_prim(specs)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_stdout(&self, text: &str) {
        self.write_stdio(StdioStream::Stdout, text)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_stderr(&self, text: &str) {
        self.write_stdio(StdioStream::Stderr, text)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn push_str(out: &mut String, s: &str) {
    let mut b: Vec<u8> = Vec::new();
    b.extend_from_slice(out.as_str().as_bytes());
    b.extend_from_slice(s.as_bytes());
    *out = utf8_lossy_empty(b.as_slice());
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn concat_strs(parts: &[&str]) -> String {
    let mut b: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= parts@.len(), decreases parts@.len() - i))]
    while i < parts.len() {
        b.extend_from_slice(parts[i].as_bytes());
        i = i + 1;
    }
    utf8_lossy_empty(b.as_slice())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn push_byte_ascii(out: &mut String, b: u8) {
    let mut buf: Vec<u8> = Vec::new();
    buf.extend_from_slice(out.as_str().as_bytes());
    buf.push(b);
    *out = utf8_lossy_empty(buf.as_slice());
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn u64_to_decimal_string(mut v: u64) -> String {
    if v == 0 {
        return "0".to_owned();
    }
    let mut rev: Vec<u8> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant true, decreases v))]
    while v > 0 {
        let d = (v % 10u64) as u8;
        rev.push(0x30u8 + d);
        v = v / 10u64;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut i = rev.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rev@.len(), decreases i))]
    while i > 0 {
        i = i - 1;
        out.push(rev[i]);
    }
    utf8_lossy_empty(out.as_slice())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn i32_to_decimal_string(v: i32) -> String {
    if v < 0 {
        let mut s = "-".to_owned();
        let mag = if v == i32::MIN {
            2_147_483_648u64
        } else {
            (-v) as u64
        };
        push_str(&mut s, u64_to_decimal_string(mag).as_str());
        s
    } else {
        u64_to_decimal_string(v as u64)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn trim_trailing_slashes<'a>(p: &'a str) -> &'a str {
    let b = p.as_bytes();
    let mut end = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant end <= b@.len(), decreases end))]
    while end > 1 && b[end - 1] == 0x2Fu8 {
        end = end - 1;
    }
    if end <= p.len() && p.is_char_boundary(end) {
        let (head, _) = p.split_at(end);
        head
    } else {
        p
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn path_is_absolute(p: &str) -> bool {
    let b = p.as_bytes();
    !b.is_empty() && b[0] == 0x2Fu8
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn path_join(base: &str, child: &str) -> String {
    if child.is_empty() {
        return base.to_owned();
    }
    if base.is_empty() || path_is_absolute(child) {
        return child.to_owned();
    }
    let mut out = base.to_owned();
    let bb = base.as_bytes();
    if !bb.is_empty() && bb[bb.len() - 1] != 0x2Fu8 {
        push_str(&mut out, "/");
    }
    push_str(&mut out, child);
    out
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn path_parent<'a>(p: &'a str) -> Option<&'a str> {
    if p.is_empty() {
        return None;
    }
    let t = trim_trailing_slashes(p);
    let b = t.as_bytes();
    if b.len() == 1 && b[0] == 0x2Fu8 {
        return None;
    }
    let mut i = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= b@.len(), decreases i))]
    while i > 0 {
        i = i - 1;
        if b[i] == 0x2Fu8 {
            let end = if i == 0 { 1usize } else { i };
            if end <= t.len() && t.is_char_boundary(end) {
                let (head, _) = t.split_at(end);
                return Some(trim_trailing_slashes(head));
            }
            return None;
        }
    }
    Some("")
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn path_file_name<'a>(p: &'a str) -> Option<&'a str> {
    if p.is_empty() {
        return None;
    }
    let t = trim_trailing_slashes(p);
    let b = t.as_bytes();
    if b.is_empty() || (b.len() == 1 && b[0] == 0x2Fu8) {
        return None;
    }
    let mut start: usize = 0;
    let mut i = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= b@.len(), decreases i))]
    while i > 0 {
        i = i - 1;
        if b[i] == 0x2Fu8 {
            start = i + 1;
            break;
        }
    }
    if start > t.len() || !t.is_char_boundary(start) {
        return None;
    }
    let (_, name) = t.split_at(start);
    let nb = name.as_bytes();
    if nb.is_empty()
        || (nb.len() == 1 && nb[0] == 0x2Eu8)
        || (nb.len() == 2 && nb[0] == 0x2Eu8 && nb[1] == 0x2Eu8)
    {
        None
    } else {
        Some(name)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn path_starts_with(path: &str, prefix: &str) -> bool {
    let p = trim_trailing_slashes(path);
    let q = trim_trailing_slashes(prefix);
    let pb = p.as_bytes();
    let qb = q.as_bytes();
    if qb.is_empty() {
        return true;
    }
    if pb.len() < qb.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= qb@.len(),
            qb@.len() <= pb@.len(),
        decreases qb@.len() - i,
    ))]
    while i < qb.len() {
        if pb[i] != qb[i] {
            return false;
        }
        i = i + 1;
    }
    if pb.len() == qb.len() {
        return true;
    }
    if qb.len() == 1 && qb[0] == 0x2Fu8 {
        return true;
    }
    pb[qb.len()] == 0x2Fu8
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn path_ancestors(p: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut cur = p.to_owned();
    let mut lim: usize = 0;
    let max_hops: usize = 256;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lim <= max_hops,
        decreases max_hops - lim,
    ))]
    while lim < max_hops {
        out.push(cur.clone());
        match path_parent(cur.as_str()) {
            Some(par) => {
                if par.len() == cur.as_str().len() {
                    break;
                }
                cur = par.to_owned();
            }
            None => break,
        }
        lim = lim + 1;
    }
    out
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn join_path_list(paths: &[&str]) -> String {
    let mut out = String::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= paths@.len(), decreases paths@.len() - i))]
    while i < paths.len() {
        if i > 0 {
            push_str(&mut out, ":");
        }
        push_str(&mut out, paths[i]);
        i = i + 1;
    }
    out
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn split_path_env(path_val: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let bs = path_val.as_bytes();
    let mut start: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant start <= i <= bs@.len(), decreases bs@.len() - i))]
    while i < bs.len() {
        if bs[i] == 0x3Au8 {
            if i > start {
                if let Some(seg) = decode_utf8_string(&bs[start..i]) {
                    out.push(seg);
                }
            }
            start = i + 1;
        }
        i = i + 1;
    }
    if start < bs.len() {
        if let Some(seg) = decode_utf8_string(&bs[start..bs.len()]) {
            out.push(seg);
        }
    }
    out
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn host_is_linux_x86_64() -> bool {
    cfg!(all(target_os = "linux", target_arch = "x86_64"))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonWriter {
    buf: Vec<u8>,
    pretty: bool,
    depth: usize,
    needs_comma: Vec<bool>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl JsonWriter {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(pretty: bool) -> Self {
        Self {
            buf: Vec::new(),
            pretty,
            depth: 0,
            needs_comma: Vec::new(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn push(&mut self, s: &str) {
        self.buf.extend_from_slice(s.as_bytes());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_indent(&mut self, n: usize) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n, decreases n - i))]
        while i < n {
            self.push("  ");
            i = i + 1;
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn before_item(&mut self) {
        let len = self.needs_comma.len();
        if len > 0 {
            let need = self.needs_comma[len - 1];
            if need {
                self.push(",");
            } else {
                self.needs_comma[len - 1] = true;
            }
            if self.pretty {
                self.push("\n");
                self.write_indent(self.depth);
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn open_container(&mut self, ch: &str) {
        self.push(ch);
        if self.depth < usize::MAX {
            self.depth = self.depth + 1;
        }
        self.needs_comma.push(false);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn close_container(&mut self, ch: &str) {
        let had = self.needs_comma.pop().unwrap_or(false);
        if self.depth > 0 {
            self.depth = self.depth - 1;
        }
        if self.pretty && had {
            self.push("\n");
            self.write_indent(self.depth);
        }
        self.push(ch);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn begin_obj(&mut self) {
        self.before_item();
        self.open_container("{");
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn end_obj(&mut self) {
        self.close_container("}");
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn begin_arr(&mut self) {
        self.before_item();
        self.open_container("[");
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn end_arr(&mut self) {
        self.close_container("]");
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_key(&mut self, k: &str) {
        self.before_item();
        let esc = crate::witness_envelope::mini_json::escape_json_string(k);
        self.push(esc.as_str());
        if self.pretty {
            self.push(": ");
        } else {
            self.push(":");
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_str_val(&mut self, v: &str) {
        let esc = crate::witness_envelope::mini_json::escape_json_string(v);
        self.push(esc.as_str());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_str(&mut self, k: &str, v: &str) {
        self.write_key(k);
        self.write_str_val(v);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_opt_str(&mut self, k: &str, v: Option<&str>, skip_none: bool) {
        match v {
            Some(s) => self.field_str(k, s),
            None => {
                if !skip_none {
                    self.write_key(k);
                    self.push("null");
                }
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_u64(&mut self, k: &str, v: u64) {
        self.write_key(k);
        let d = u64_to_decimal_string(v);
        self.push(d.as_str());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_usize(&mut self, k: &str, v: usize) {
        self.field_u64(k, v as u64);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_opt_u64(&mut self, k: &str, v: Option<u64>, skip_none: bool) {
        match v {
            Some(n) => self.field_u64(k, n),
            None => {
                if !skip_none {
                    self.write_key(k);
                    self.push("null");
                }
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_bool(&mut self, k: &str, v: bool) {
        self.write_key(k);
        self.push(if v { "true" } else { "false" });
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_null(&mut self, k: &str) {
        self.write_key(k);
        self.push("null");
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_raw(&mut self, k: &str, raw_json: &str) {
        self.write_key(k);
        self.push(raw_json);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_str_slice(&mut self, k: &str, xs: &[String]) {
        self.field_begin_arr(k);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
        while i < xs.len() {
            self.elem_str(xs[i].as_str());
            i = i + 1;
        }
        self.end_arr();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_static_str_slice(&mut self, k: &str, xs: &[&str]) {
        self.field_begin_arr(k);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
        while i < xs.len() {
            self.elem_str(xs[i]);
            i = i + 1;
        }
        self.end_arr();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_begin_obj(&mut self, k: &str) {
        self.write_key(k);
        self.open_container("{");
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_begin_arr(&mut self, k: &str) {
        self.write_key(k);
        self.open_container("[");
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn elem_str(&mut self, v: &str) {
        self.before_item();
        self.write_str_val(v);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn elem_u64(&mut self, v: u64) {
        self.before_item();
        let d = u64_to_decimal_string(v);
        self.push(d.as_str());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn elem_raw(&mut self, raw: &str) {
        self.before_item();
        self.push(raw);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_opt_string(&mut self, k: &str, v: &Option<String>, skip_none: bool) {
        self.field_opt_str(k, crate::str_util::opt_str_ref(v), skip_none);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_obj<T: JsonRender>(&mut self, k: &str, v: &T) {
        self.field_begin_obj(k);
        v.write_json_fields(self);
        self.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_opt_obj<T: JsonRender>(&mut self, k: &str, v: Option<&T>, skip_none: bool) {
        match v {
            Some(x) => self.field_obj(k, x),
            None => {
                if !skip_none {
                    self.field_null(k);
                }
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn field_obj_slice<T: JsonRender>(&mut self, k: &str, xs: &[T]) {
        self.field_begin_arr(k);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
        while i < xs.len() {
            self.begin_obj();
            xs[i].write_json_fields(self);
            self.end_obj();
            i = i + 1;
        }
        self.end_arr();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn render_obj<T: JsonRender>(v: &T, pretty: bool) -> String {
        let mut w = Self::new(pretty);
        w.begin_obj();
        v.write_json_fields(&mut w);
        w.end_obj();
        w.finish()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finish(self) -> String {
        utf8_lossy_empty(self.buf.as_slice())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait JsonRender {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_json_fields(&self, w: &mut JsonWriter);
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn write_str_owned(s: &str) -> String {
    s.to_string()
}
