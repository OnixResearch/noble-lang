#![forbid(unsafe_code)]

use noble_verify_core::ports::{
    HostCmdOutput, HostCmdSpec, HostIoError, HostIoErrorKind, HostIoPort, HostPathMeta,
};
use std::ffi::OsStr;
use std::fs;
use std::io::{Read, Write};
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

fn io_err(kind: HostIoErrorKind, msg: impl Into<String>) -> HostIoError {
    HostIoError::new(kind, msg)
}

fn io_other(msg: &str) -> HostIoError {
    io_err(HostIoErrorKind::Other, msg)
}

fn os_str(s: impl AsRef<OsStr>) -> String {
    s.as_ref().to_string_lossy().into_owned()
}

fn map_io_err(err: std::io::Error) -> HostIoError {
    let kind = match err.kind() {
        std::io::ErrorKind::NotFound => HostIoErrorKind::NotFound,
        std::io::ErrorKind::AlreadyExists => HostIoErrorKind::AlreadyExists,
        std::io::ErrorKind::PermissionDenied => HostIoErrorKind::PermissionDenied,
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

fn read_bounded<R: Read>(
    r: R,
    max: u64,
    kind: HostIoErrorKind,
    msg: impl Into<String>,
) -> Result<Vec<u8>, HostIoError> {
    let mut out = Vec::new();
    r.take(max.saturating_add(1))
        .read_to_end(&mut out)
        .map_err(map_io_err)?;
    if out.len() as u64 > max {
        return Err(io_err(kind, msg));
    }
    Ok(out)
}

fn kill_and_join<A, B>(child: &mut Child, a: thread::JoinHandle<A>, b: thread::JoinHandle<B>) {
    let _ = child.kill();
    let _ = child.wait();
    let _ = a.join();
    let _ = b.join();
}

impl HostIoPort for StdHostIoPort {
    fn read_file(&self, path: &str, max_bytes: Option<u64>) -> Result<Vec<u8>, HostIoError> {
        let mut f = fs::File::open(path).map_err(map_io_err)?;
        if let Some(max) = max_bytes {
            return read_bounded(
                f,
                max,
                HostIoErrorKind::QuotaExceeded,
                format!("file `{path}` > {max} bytes"),
            );
        }
        let mut out = Vec::new();
        f.read_to_end(&mut out).map_err(map_io_err)?;
        Ok(out)
    }

    fn write_file(
        &self,
        path: &str,
        bytes: &[u8],
        create_new: bool,
        mode: Option<u32>,
    ) -> Result<(), HostIoError> {
        let mut opts = fs::OpenOptions::new();
        opts.write(true)
            .create_new(create_new)
            .create(!create_new)
            .truncate(!create_new);
        if let Some(m) = mode {
            opts.mode(m);
        }
        let mut f = opts.open(path).map_err(map_io_err)?;
        let res = f.write_all(bytes).map_err(map_io_err).and_then(|()| {
            drop(f);
            mode.map_or(Ok(()), |m| self.set_mode(path, m))
        });
        if let Err(e) = res {
            if create_new {
                let _ = fs::remove_file(path);
            }
            return Err(e);
        }
        Ok(())
    }

    fn set_mode(&self, path: &str, mode: u32) -> Result<(), HostIoError> {
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(map_io_err)
    }

    fn create_dir(
        &self,
        path: &str,
        recursive: bool,
        mode: Option<u32>,
    ) -> Result<(), HostIoError> {
        if recursive {
            fs::create_dir_all(path).map_err(map_io_err)?;
            return mode.map_or(Ok(()), |m| self.set_mode(path, m));
        }
        let mut b = fs::DirBuilder::new();
        if let Some(m) = mode {
            b.mode(m);
        }
        b.create(path).map_err(map_io_err)
    }

    fn remove_file(&self, path: &str) -> Result<(), HostIoError> {
        fs::remove_file(path).map_err(map_io_err)
    }

    fn remove_dir(&self, path: &str) -> Result<(), HostIoError> {
        fs::remove_dir(path).map_err(map_io_err)
    }

    fn rename(&self, from: &str, to: &str) -> Result<(), HostIoError> {
        fs::rename(from, to).map_err(map_io_err)
    }

    fn hard_link(&self, src: &str, dst: &str) -> Result<(), HostIoError> {
        fs::hard_link(src, dst).map_err(map_io_err)
    }

    fn canonicalize(&self, path: &str) -> Result<String, HostIoError> {
        fs::canonicalize(path).map(os_str).map_err(map_io_err)
    }

    fn read_link(&self, path: &str) -> Result<String, HostIoError> {
        fs::read_link(path).map(os_str).map_err(map_io_err)
    }

    fn symlink_metadata(&self, path: &str) -> Result<HostPathMeta, HostIoError> {
        fs::symlink_metadata(path).map(to_meta).map_err(map_io_err)
    }

    fn metadata(&self, path: &str) -> Result<HostPathMeta, HostIoError> {
        fs::metadata(path).map(to_meta).map_err(map_io_err)
    }

    fn read_dir_names(&self, path: &str) -> Result<Vec<String>, HostIoError> {
        fs::read_dir(path)
            .map_err(map_io_err)?
            .map(|e| e.map(|d| os_str(d.file_name())).map_err(map_io_err))
            .collect()
    }

    fn env_var(&self, key: &str) -> Option<String> {
        std::env::var_os(key).map(os_str)
    }

    fn process_id(&self) -> u32 {
        std::process::id()
    }

    fn next_temp_seq(&self) -> u64 {
        TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
    }

    fn available_parallelism(&self) -> usize {
        thread::available_parallelism().map_or(1, |n| n.get())
    }

    fn run_cmd(&self, spec: &HostCmdSpec) -> Result<HostCmdOutput, HostIoError> {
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
        let out_p = child.stdout.take().ok_or_else(|| io_other("stdout pipe"))?;
        let err_p = child.stderr.take().ok_or_else(|| io_other("stderr pipe"))?;

        let (max_out, max_err) = (spec.max_stdout_bytes as u64, spec.max_stderr_bytes as u64);
        let dst = spec.stream_stdout_to_file.clone();
        let out_h = thread::spawn(move || match dst {
            Some(path) => {
                let mut f = fs::File::create_new(&path).map_err(map_io_err)?;
                let n = std::io::copy(&mut out_p.take(max_out.saturating_add(1)), &mut f)
                    .map_err(map_io_err)?;
                if n > max_out {
                    return Err(io_err(
                        HostIoErrorKind::QuotaExceeded,
                        format!("stream stdout > {max_out}"),
                    ));
                }
                Ok((Vec::new(), n))
            }
            None => read_bounded(
                out_p,
                max_out,
                HostIoErrorKind::OutputTruncated,
                "stdout truncated",
            )
            .map(|b| (b, 0)),
        });
        let err_h = thread::spawn(move || {
            read_bounded(
                err_p,
                max_err,
                HostIoErrorKind::OutputTruncated,
                "stderr truncated",
            )
        });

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
                    return Err(io_err(HostIoErrorKind::Timeout, format!("timeout {lim}ms")));
                }
                Err(e) => {
                    kill_and_join(&mut child, out_h, err_h);
                    return Err(map_io_err(e));
                }
            }
        };

        let stderr_res = err_h.join().map_err(|_| io_other("stderr")).and_then(|r| r);
        let stdout_res = out_h.join().map_err(|_| io_other("stdout")).and_then(|r| r);
        let stderr = stderr_res?;
        let (stdout, stdout_file_bytes) = stdout_res?;

        Ok(HostCmdOutput {
            success: status.success(),
            exit_code: status.code(),
            stdout,
            stderr,
            stdout_file_bytes,
            elapsed_ms: start.elapsed().as_millis() as u64,
        })
    }

    fn run_cmds_parallel(&self, specs: &[HostCmdSpec]) -> Vec<Result<HostCmdOutput, HostIoError>> {
        thread::scope(|s| {
            let hs: Vec<_> = specs
                .iter()
                .map(|sp| s.spawn(|| self.run_cmd(sp)))
                .collect();
            hs.into_iter()
                .map(|h| h.join().unwrap_or_else(|_| Err(io_other("cmd panic"))))
                .collect()
        })
    }

    fn write_stdout(&self, text: &str) {
        let _ = std::io::stdout().lock().write_all(text.as_bytes());
    }

    fn write_stderr(&self, text: &str) {
        let _ = std::io::stderr().lock().write_all(text.as_bytes());
    }
}
