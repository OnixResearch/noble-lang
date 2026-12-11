#![forbid(unsafe_code)]
//! Unix-domain-socket listener and bounded pre-spawned worker pool for `noble-execd`.

use std::os::unix::fs::{FileTypeExt as _, PermissionsExt as _};

const WORKER_POOL_SIZE: usize = 4;
const MAX_QUEUED_CONNS: usize = 64;
const CLIENT_IO_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(30);

fn bind_unix_listener(
    socket_path: &std::path::Path,
    socket_mode: u32,
) -> Result<std::os::unix::net::UnixListener, crate::error::Failure> {
    if let Some(parent) = socket_path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| {
                crate::error::Failure::new(
                    crate::error::E_IO,
                    format!("failed creating socket dir `{}`: {e}", parent.display()),
                )
            })?;
        }
    }
    if let Ok(meta) = std::fs::symlink_metadata(socket_path) {
        if meta.file_type().is_socket() {
            std::fs::remove_file(socket_path).map_err(|e| {
                crate::error::Failure::new(
                    crate::error::E_IO,
                    format!("failed removing stale socket `{}`: {e}", socket_path.display()),
                )
            })?;
        } else {
            return Err(crate::error::Failure::new(
                crate::error::E_IO,
                format!(
                    "refusing to unlink non-socket path `{}`",
                    socket_path.display()
                ),
            ));
        }
    }
    let listener = std::os::unix::net::UnixListener::bind(socket_path).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_IO,
            format!("failed binding Unix socket `{}`: {e}", socket_path.display()),
        )
    })?;
    std::fs::set_permissions(
        socket_path,
        std::fs::Permissions::from_mode(socket_mode & 0o777),
    )
    .map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_IO,
            format!(
                "failed setting socket permissions on `{}`: {e}",
                socket_path.display()
            ),
        )
    })?;
    Ok(listener)
}

fn serve_connection(state: &crate::daemon::State, mut stream: std::os::unix::net::UnixStream) {
    if let Err(err) = stream.set_read_timeout(Some(CLIENT_IO_TIMEOUT)) {
        eprintln!("warning: set_read_timeout failed: {err}");
    }
    if let Err(err) = stream.set_write_timeout(Some(CLIENT_IO_TIMEOUT)) {
        eprintln!("warning: set_write_timeout failed: {err}");
    }
    let response = match crate::rpc::protocol::read_frame::<_, crate::rpc::protocol::Request>(
        &mut stream,
        crate::rpc::protocol::MAX_REQUEST_FRAME_BYTES,
    ) {
        Ok(req) => state.handle_request(req),
        Err(err) => crate::daemon::denied_response(&err),
    };
    if let Err(err) = crate::rpc::protocol::write_frame(
        &mut stream,
        &response,
        crate::rpc::protocol::MAX_RESPONSE_FRAME_BYTES,
    ) {
        eprintln!("warning: failed writing RPC response frame: {err}");
    }
}

fn run_accept_loop(
    listener: std::os::unix::net::UnixListener,
    state: std::sync::Arc<crate::daemon::State>,
    stop_flag: std::sync::Arc<std::sync::atomic::AtomicBool>,
) {
    let (tx, rx) = std::sync::mpsc::sync_channel::<std::os::unix::net::UnixStream>(MAX_QUEUED_CONNS);
    let shared_rx = std::sync::Arc::new(std::sync::Mutex::new(rx));
    let mut workers = Vec::with_capacity(WORKER_POOL_SIZE);
    for _ in 0..WORKER_POOL_SIZE {
        let rx_clone = std::sync::Arc::clone(&shared_rx);
        let st_clone = std::sync::Arc::clone(&state);
        workers.push(std::thread::spawn(move || loop {
            let next_stream = match rx_clone.lock() {
                Ok(guard) => guard.recv(),
                Err(_) => break,
            };
            match next_stream {
                Ok(stream) => serve_connection(&st_clone, stream),
                Err(_) => break,
            }
        }));
    }

    for incoming in listener.incoming() {
        if stop_flag.load(std::sync::atomic::Ordering::Acquire) {
            break;
        }
        let Ok(mut stream) = incoming else {
            continue;
        };
        if let Err(std::sync::mpsc::TrySendError::Full(returned)) = tx.try_send(stream) {
            stream = returned;
            let resp = crate::daemon::denied_response(&crate::error::Failure::new(
                crate::error::E_CONCURRENCY_LIMIT,
                "daemon request queue full",
            ));
            if let Err(err) = crate::rpc::protocol::write_frame(
                &mut stream,
                &resp,
                crate::rpc::protocol::MAX_RESPONSE_FRAME_BYTES,
            ) {
                eprintln!("warning: failed writing backpressure denial: {err}");
            }
        }
    }

    drop(tx);
    for worker in workers {
        if let Err(err) = worker.join() {
            eprintln!("warning: daemon worker thread panicked: {err:?}");
        }
    }
}

/// Handle to a running background `noble-execd` instance (for tests and embedded callers).
pub struct Handle {
    socket_path: std::path::PathBuf,
    stop_flag: std::sync::Arc<std::sync::atomic::AtomicBool>,
    join_handle: Option<std::thread::JoinHandle<()>>,
}

impl Handle {
    pub fn socket_path(&self) -> &std::path::Path {
        &self.socket_path
    }

    pub fn shutdown(&mut self) {
        self.stop_flag
            .store(true, std::sync::atomic::Ordering::Release);
        let _wake = std::os::unix::net::UnixStream::connect(&self.socket_path);
        if let Some(handle) = self.join_handle.take() {
            if let Err(err) = handle.join() {
                eprintln!("warning: daemon accept thread panicked: {err:?}");
            }
        }
        if let Err(err) = std::fs::remove_file(&self.socket_path) {
            if err.kind() != std::io::ErrorKind::NotFound {
                eprintln!(
                    "warning: failed removing daemon socket `{}`: {err}",
                    self.socket_path.display()
                );
            }
        }
    }
}

impl Drop for Handle {
    fn drop(&mut self) {
        self.shutdown();
    }
}

/// Spawn `noble-execd` on a background thread and return its live [`Handle`].
pub fn spawn(config: crate::daemon::Config) -> Result<Handle, crate::error::Failure> {
    let state = std::sync::Arc::new(crate::daemon::State::new(&config)?);
    let listener = bind_unix_listener(&config.socket_path, config.socket_mode)?;
    let stop_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let loop_stop = std::sync::Arc::clone(&stop_flag);
    let join_handle = std::thread::spawn(move || {
        run_accept_loop(listener, state, loop_stop);
    });
    Ok(Handle {
        socket_path: config.socket_path,
        stop_flag,
        join_handle: Some(join_handle),
    })
}

/// Run `noble-execd` in the foreground until terminated.
pub fn run_foreground(config: crate::daemon::Config) -> Result<(), crate::error::Failure> {
    let state = std::sync::Arc::new(crate::daemon::State::new(&config)?);
    let listener = bind_unix_listener(&config.socket_path, config.socket_mode)?;
    let stop_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    run_accept_loop(listener, state, stop_flag);
    Ok(())
}
