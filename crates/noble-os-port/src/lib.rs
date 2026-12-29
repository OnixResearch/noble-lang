#![forbid(unsafe_code)]

use noble_verify_core::ports::{
    FsOp, FsResolveOp, FsStatOp, HostCmdOutput, HostCmdSpec, HostIoError, HostIoErrorKind,
    HostIoPrimitives, HostMetricOp, HostPathMeta, StdioStream,
};
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StdHostIoPort;

impl StdHostIoPort {
    pub const fn new() -> Self {
        Self
    }
}

fn os_str(s: impl AsRef<OsStr>) -> String {
    s.as_ref().to_string_lossy().into_owned()
}

fn map_io_err(err: io::Error) -> HostIoError {
    let kind = match err.kind() {
        io::ErrorKind::NotFound => HostIoErrorKind::NotFound,
        io::ErrorKind::AlreadyExists => HostIoErrorKind::AlreadyExists,
        io::ErrorKind::PermissionDenied => HostIoErrorKind::PermissionDenied,
        _ => HostIoErrorKind::Other,
    };
    HostIoError::new(kind, err.to_string())
}

fn to_meta(m: fs::Metadata) -> HostPathMeta {
    let ft = m.file_type();
    HostPathMeta {
        exists: true,
        is_symlink: ft.is_symlink(),
        is_file: ft.is_file(),
        is_dir: ft.is_dir(),
        uid: m.uid(),
        mode: m.mode(),
        len: m.len(),
        dev: m.dev(),
        ino: m.ino(),
        has_unix_meta: true,
    }
}

fn copy_bounded<R: Read, W: Write>(
    r: R,
    w: &mut W,
    max: u64,
    kind: HostIoErrorKind,
) -> Result<u64, HostIoError> {
    let n = io::copy(&mut r.take(max.saturating_add(1)), w).map_err(map_io_err)?;
    if n > max {
        return Err(HostIoError::from_kind(kind));
    }
    Ok(n)
}

fn drain_vec<R: Read>(r: R, max: u64, kind: HostIoErrorKind) -> Result<Vec<u8>, HostIoError> {
    let mut out = Vec::new();
    copy_bounded(r, &mut out, max, kind)?;
    Ok(out)
}

fn kill_and_join<A, B>(child: &mut Child, a: thread::JoinHandle<A>, b: thread::JoinHandle<B>) {
    let _ = child.kill();
    let _ = child.wait();
    let _ = a.join();
    let _ = b.join();
}

impl HostIoPrimitives for StdHostIoPort {
    fn read_file_prim(&self, path: &str, max_bytes: Option<u64>) -> Result<Vec<u8>, HostIoError> {
        let mut f = fs::File::open(path).map_err(map_io_err)?;
        if let Some(max) = max_bytes {
            return drain_vec(f, max, HostIoErrorKind::QuotaExceeded);
        }
        let mut out = Vec::new();
        f.read_to_end(&mut out).map_err(map_io_err)?;
        Ok(out)
    }

    fn write_file_prim(
        &self,
        path: &str,
        bytes: &[u8],
        create_new: bool,
        mode: Option<u32>,
    ) -> (bool, Result<(), HostIoError>) {
        let mut opts = fs::OpenOptions::new();
        opts.write(true)
            .create_new(create_new)
            .create(!create_new)
            .truncate(!create_new);
        if let Some(m) = mode {
            opts.mode(m);
        }
        match opts.open(path) {
            Ok(mut f) => (create_new, f.write_all(bytes).map_err(map_io_err)),
            Err(e) => (false, Err(map_io_err(e))),
        }
    }

    fn create_dir_prim(
        &self,
        path: &str,
        recursive: bool,
        mode: Option<u32>,
    ) -> Result<(), HostIoError> {
        if recursive {
            return fs::create_dir_all(path).map_err(map_io_err);
        }
        let mut b = fs::DirBuilder::new();
        if let Some(m) = mode {
            b.mode(m);
        }
        b.create(path).map_err(map_io_err)
    }

    fn fs_op(&self, op: FsOp<'_>) -> Result<(), HostIoError> {
        match op {
            FsOp::SetMode(p, m) => fs::set_permissions(p, fs::Permissions::from_mode(m)),
            FsOp::RemoveFile(p) => fs::remove_file(p),
            FsOp::RemoveDir(p) => fs::remove_dir(p),
            FsOp::Rename(a, b) => fs::rename(a, b),
            FsOp::HardLink(a, b) => fs::hard_link(a, b),
        }
        .map_err(map_io_err)
    }

    fn fs_resolve_op(&self, op: FsResolveOp, path: &str) -> Result<String, HostIoError> {
        match op {
            FsResolveOp::Canonicalize => fs::canonicalize(path),
            FsResolveOp::ReadLink => fs::read_link(path),
        }
        .map(os_str)
        .map_err(map_io_err)
    }

    fn fs_stat_op(&self, op: FsStatOp, path: &str) -> Result<HostPathMeta, HostIoError> {
        match op {
            FsStatOp::FollowLinks => fs::metadata(path),
            FsStatOp::SymlinkMeta => fs::symlink_metadata(path),
        }
        .map(to_meta)
        .map_err(map_io_err)
    }

    fn read_dir_names_prim(&self, path: &str) -> Result<Vec<String>, HostIoError> {
        fs::read_dir(path)
            .map_err(map_io_err)?
            .map(|e| e.map(|d| os_str(d.file_name())).map_err(map_io_err))
            .collect()
    }

    fn env_var_prim(&self, key: &str) -> Option<String> {
        std::env::var_os(key).map(os_str)
    }

    fn host_metric(&self, op: HostMetricOp) -> u64 {
        match op {
            HostMetricOp::ProcessId => std::process::id() as u64,
            HostMetricOp::NextTempSeq => TEMP_SEQ.fetch_add(1, Ordering::Relaxed),
            HostMetricOp::AvailableParallelism => {
                thread::available_parallelism().map_or(1, |n| n.get()) as u64
            }
        }
    }

    fn run_cmd_prim(&self, spec: &HostCmdSpec) -> Result<HostCmdOutput, HostIoError> {
        let start = Instant::now();
        let mut cmd = Command::new(&spec.program);
        cmd.args(&spec.args)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if let Some(cwd) = &spec.cwd {
            cmd.current_dir(cwd);
        }
        if spec.clear_env {
            cmd.env_clear();
        }
        cmd.envs(spec.envs.iter().map(|(k, v)| (k, v)));
        cmd.stdin(match &spec.stdin_file {
            Some(p) => Stdio::from(fs::File::open(p).map_err(map_io_err)?),
            None => Stdio::null(),
        });
        let mut child = cmd.spawn().map_err(map_io_err)?;
        let out_p = child
            .stdout
            .take()
            .ok_or_else(|| HostIoError::from_kind(HostIoErrorKind::Other))?;
        let err_p = child
            .stderr
            .take()
            .ok_or_else(|| HostIoError::from_kind(HostIoErrorKind::Other))?;

        let (max_out, max_err) = (spec.max_stdout_bytes as u64, spec.max_stderr_bytes as u64);
        let dst = spec.stream_stdout_to_file.clone();
        let out_h = thread::spawn(move || match dst {
            Some(path) => {
                let mut f = fs::File::create_new(&path).map_err(map_io_err)?;
                let n = copy_bounded(out_p, &mut f, max_out, HostIoErrorKind::QuotaExceeded)?;
                Ok((Vec::new(), n))
            }
            None => Ok((
                drain_vec(out_p, max_out, HostIoErrorKind::OutputTruncated)?,
                0,
            )),
        });
        let err_h =
            thread::spawn(move || drain_vec(err_p, max_err, HostIoErrorKind::OutputTruncated));

        let lim = spec.timeout_ms.max(1);
        let mut elapsed: u64 = 0;
        let status = loop {
            match child.try_wait() {
                Ok(Some(st)) => break st,
                Ok(None) if elapsed < lim => {
                    thread::sleep(Duration::from_millis(10));
                    elapsed = elapsed.saturating_add(10);
                }
                Ok(None) => {
                    kill_and_join(&mut child, out_h, err_h);
                    return Err(HostIoError::from_kind(HostIoErrorKind::Timeout));
                }
                Err(e) => {
                    kill_and_join(&mut child, out_h, err_h);
                    return Err(map_io_err(e));
                }
            }
        };

        let stderr = err_h
            .join()
            .map_err(|_| HostIoError::from_kind(HostIoErrorKind::Other))??;
        let (stdout, stdout_file_bytes) = out_h
            .join()
            .map_err(|_| HostIoError::from_kind(HostIoErrorKind::Other))??;
        Ok(HostCmdOutput {
            success: status.success(),
            exit_code: status.code(),
            stdout,
            stderr,
            stdout_file_bytes,
            elapsed_ms: start.elapsed().as_millis() as u64,
        })
    }

    fn run_cmds_parallel_prim(
        &self,
        specs: &[HostCmdSpec],
    ) -> Vec<Result<HostCmdOutput, HostIoError>> {
        thread::scope(|s| {
            let hs: Vec<_> = specs
                .iter()
                .map(|sp| s.spawn(|| self.run_cmd_prim(sp)))
                .collect();
            hs.into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err(HostIoError::from_kind(HostIoErrorKind::Other)))
                })
                .collect()
        })
    }

    fn write_stdio(&self, stream: StdioStream, text: &str) {
        let _ = match stream {
            StdioStream::Stdout => io::stdout().lock().write_all(text.as_bytes()),
            StdioStream::Stderr => io::stderr().lock().write_all(text.as_bytes()),
        };
    }
}
