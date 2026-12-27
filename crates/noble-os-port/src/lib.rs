#![forbid(unsafe_code)]

use noble_verify_core::ports::{
    HostCmdOutput, HostCmdSpec, HostIoError, HostIoErrorKind, HostIoPort, HostPathMeta,
};
use std::fs;
use std::io::{Read, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::Path;
use std::process::{Command, Stdio};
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

fn map_io_err(err: std::io::Error) -> HostIoError {
    let kind = match err.kind() {
        std::io::ErrorKind::NotFound => HostIoErrorKind::NotFound,
        std::io::ErrorKind::AlreadyExists => HostIoErrorKind::AlreadyExists,
        std::io::ErrorKind::PermissionDenied => HostIoErrorKind::PermissionDenied,
        _ => HostIoErrorKind::Other,
    };
    HostIoError::new(kind, err.to_string())
}

fn to_meta(m: &fs::Metadata) -> HostPathMeta {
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

fn spawn_pipe_reader<R: Read + Send + 'static>(
    r: R,
    max: usize,
) -> thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>> {
    thread::spawn(move || {
        let mut out = Vec::new();
        r.take((max as u64).saturating_add(1))
            .read_to_end(&mut out)?;
        let truncated = out.len() > max;
        out.truncate(max);
        Ok((out, truncated))
    })
}

fn spawn_file_streamer<R: Read + Send + 'static>(
    mut r: R,
    dst_path: String,
    max: usize,
) -> thread::JoinHandle<Result<u64, HostIoError>> {
    thread::spawn(move || {
        let mut f = fs::File::create_new(&dst_path).map_err(map_io_err)?;
        let mut buf = vec![0u8; 64 * 1024];
        let mut total: u64 = 0;
        let max_u64 = max as u64;
        loop {
            let n = r.read(&mut buf).map_err(map_io_err)?;
            if n == 0 {
                break;
            }
            let next = total.saturating_add(n as u64);
            if next > max_u64 {
                return Err(HostIoError::new(
                    HostIoErrorKind::QuotaExceeded,
                    format!("stream stdout > {max_u64}"),
                ));
            }
            f.write_all(&buf[..n]).map_err(map_io_err)?;
            total = next;
        }
        Ok(total)
    })
}

impl HostIoPort for StdHostIoPort {
    fn read_file(&self, path: &str, max_bytes: Option<u64>) -> Result<Vec<u8>, HostIoError> {
        let f = fs::File::open(path).map_err(map_io_err)?;
        match max_bytes {
            Some(max) => {
                let mut out = Vec::new();
                f.take(max.saturating_add(1))
                    .read_to_end(&mut out)
                    .map_err(map_io_err)?;
                if out.len() as u64 > max {
                    return Err(HostIoError::new(
                        HostIoErrorKind::QuotaExceeded,
                        format!("file `{path}` > {max} bytes"),
                    ));
                }
                Ok(out)
            }
            None => fs::read(path).map_err(map_io_err),
        }
    }

    fn write_file(
        &self,
        path: &str,
        bytes: &[u8],
        create_new: bool,
        mode: Option<u32>,
    ) -> Result<(), HostIoError> {
        let mut opts = fs::OpenOptions::new();
        opts.write(true);
        if create_new {
            opts.create_new(true);
        } else {
            opts.create(true).truncate(true);
        }
        if let Some(m) = mode {
            opts.mode(m);
        }
        let mut f = opts.open(path).map_err(map_io_err)?;
        if let Err(e) = f.write_all(bytes) {
            if create_new {
                let _ = fs::remove_file(path);
            }
            return Err(map_io_err(e));
        }
        drop(f);
        if let Some(m) = mode {
            if let Err(e) = fs::set_permissions(path, fs::Permissions::from_mode(m)) {
                if create_new {
                    let _ = fs::remove_file(path);
                }
                return Err(map_io_err(e));
            }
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
            if let Some(m) = mode {
                fs::set_permissions(path, fs::Permissions::from_mode(m)).map_err(map_io_err)?;
            }
            Ok(())
        } else {
            let mut b = fs::DirBuilder::new();
            if let Some(m) = mode {
                b.mode(m);
            }
            b.create(path).map_err(map_io_err)
        }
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
        let p = fs::canonicalize(path).map_err(map_io_err)?;
        Ok(p.to_string_lossy().into_owned())
    }

    fn read_link(&self, path: &str) -> Result<String, HostIoError> {
        let p = fs::read_link(path).map_err(map_io_err)?;
        Ok(p.to_string_lossy().into_owned())
    }

    fn symlink_metadata(&self, path: &str) -> Result<HostPathMeta, HostIoError> {
        let m = fs::symlink_metadata(path).map_err(map_io_err)?;
        Ok(to_meta(&m))
    }

    fn metadata(&self, path: &str) -> Result<HostPathMeta, HostIoError> {
        let m = fs::metadata(path).map_err(map_io_err)?;
        Ok(to_meta(&m))
    }

    fn read_dir_names(&self, path: &str) -> Result<Vec<String>, HostIoError> {
        let mut names = Vec::new();
        for entry in fs::read_dir(path).map_err(map_io_err)? {
            let entry = entry.map_err(map_io_err)?;
            names.push(entry.file_name().to_string_lossy().into_owned());
        }
        Ok(names)
    }

    fn env_var(&self, key: &str) -> Option<String> {
        std::env::var_os(key).map(|v| v.to_string_lossy().into_owned())
    }

    fn path_dirs(&self) -> Vec<String> {
        match std::env::var_os("PATH") {
            Some(ps) => std::env::split_paths(&ps)
                .filter(|p| !p.as_os_str().is_empty())
                .map(|p| p.to_string_lossy().into_owned())
                .collect(),
            None => Vec::new(),
        }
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

    fn is_linux_x86_64(&self) -> bool {
        cfg!(all(target_os = "linux", target_arch = "x86_64"))
    }

    fn run_cmd(&self, spec: &HostCmdSpec) -> Result<HostCmdOutput, HostIoError> {
        let start = Instant::now();
        let mut cmd = Command::new(&spec.program);
        cmd.args(&spec.args);
        if let Some(cwd) = &spec.cwd {
            cmd.current_dir(Path::new(cwd));
        }
        if spec.clear_env {
            cmd.env_clear();
        }
        for (k, v) in &spec.envs {
            cmd.env(k, v);
        }
        if let Some(stdin_p) = &spec.stdin_file {
            let f = fs::File::open(stdin_p).map_err(map_io_err)?;
            cmd.stdin(Stdio::from(f));
        } else {
            cmd.stdin(Stdio::null());
        }
        cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = cmd.spawn().map_err(map_io_err)?;
        let stdout_pipe = child
            .stdout
            .take()
            .ok_or_else(|| HostIoError::new(HostIoErrorKind::Other, "stdout pipe missing"))?;
        let stderr_pipe = child
            .stderr
            .take()
            .ok_or_else(|| HostIoError::new(HostIoErrorKind::Other, "stderr pipe missing"))?;

        let mut out_stream_h = None;
        let mut out_buf_h = None;
        if let Some(dst) = &spec.stream_stdout_to_file {
            out_stream_h = Some(spawn_file_streamer(
                stdout_pipe,
                dst.clone(),
                spec.max_stdout_bytes,
            ));
        } else {
            out_buf_h = Some(spawn_pipe_reader(stdout_pipe, spec.max_stdout_bytes));
        }
        let mut err_h = Some(spawn_pipe_reader(stderr_pipe, spec.max_stderr_bytes));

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
                    let _ = child.kill();
                    let _ = child.wait();
                    if let Some(h) = out_stream_h.take() {
                        let _ = h.join();
                    }
                    if let Some(h) = out_buf_h.take() {
                        let _ = h.join();
                    }
                    if let Some(h) = err_h.take() {
                        let _ = h.join();
                    }
                    return Err(HostIoError::new(
                        HostIoErrorKind::Timeout,
                        format!("timeout {lim}ms"),
                    ));
                }
                Err(e) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    if let Some(h) = out_stream_h.take() {
                        let _ = h.join();
                    }
                    if let Some(h) = out_buf_h.take() {
                        let _ = h.join();
                    }
                    if let Some(h) = err_h.take() {
                        let _ = h.join();
                    }
                    return Err(map_io_err(e));
                }
            }
        };

        let (stderr, err_trunc) = err_h
            .take()
            .ok_or_else(|| HostIoError::new(HostIoErrorKind::Other, "stderr handle missing"))?
            .join()
            .map_err(|_| HostIoError::new(HostIoErrorKind::Other, "stderr thread panic"))?
            .map_err(map_io_err)?;
        if err_trunc {
            if let Some(h) = out_stream_h.take() {
                let _ = h.join();
            }
            if let Some(h) = out_buf_h.take() {
                let _ = h.join();
            }
            return Err(HostIoError::new(
                HostIoErrorKind::OutputTruncated,
                "stderr truncated",
            ));
        }

        let (stdout, stdout_file_bytes) = if let Some(h) = out_stream_h.take() {
            let n = h
                .join()
                .map_err(|_| HostIoError::new(HostIoErrorKind::Other, "stream thread panic"))??;
            (Vec::new(), n)
        } else {
            let (ob, otrunc) = out_buf_h
                .take()
                .ok_or_else(|| HostIoError::new(HostIoErrorKind::Other, "stdout handle missing"))?
                .join()
                .map_err(|_| HostIoError::new(HostIoErrorKind::Other, "stdout thread panic"))?
                .map_err(map_io_err)?;
            if otrunc {
                return Err(HostIoError::new(
                    HostIoErrorKind::OutputTruncated,
                    "stdout truncated",
                ));
            }
            (ob, 0)
        };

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
            let handles: Vec<_> = specs
                .iter()
                .map(|sp| s.spawn(|| self.run_cmd(sp)))
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join().unwrap_or_else(|_| {
                        Err(HostIoError::new(
                            HostIoErrorKind::Other,
                            "parallel command thread panic",
                        ))
                    })
                })
                .collect()
        })
    }

    fn write_stdout(&self, text: &str) {
        let mut out = std::io::stdout().lock();
        let _ = out.write_all(text.as_bytes());
    }

    fn write_stderr(&self, text: &str) {
        let mut err = std::io::stderr().lock();
        let _ = err.write_all(text.as_bytes());
    }
}
