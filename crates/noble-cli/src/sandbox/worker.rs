//! Sandboxed external untrusted worker runner (`EGG-ORACLE-01`).
//!
//! Reuses Noble's Linux isolation primitives (`systemd-run --user --scope` +
//! `prlimit` + `bwrap --unshare-all --cap-drop ALL --clearenv --remount-ro /`)
//! with a disjoint producer budget pool (256 MiB, 32 tasks, 64 FDs).

const PRODUCER_MAX_TIMEOUT_MS: u64 = 60_000;
const MAX_STORE_ROOTS: usize = 64;

const WORKER_ISOLATION_ARGUMENTS: &[&str] = &[
    "--unshare-all",
    "--die-with-parent",
    "--new-session",
    "--cap-drop",
    "ALL",
    "--clearenv",
    "--proc",
    "/proc",
    "--dev",
    "/dev",
    "--size",
    "1048576",
    "--tmpfs",
    "/dev/shm",
    "--remount-ro",
    "/dev",
    "--size",
    "16777216",
    "--tmpfs",
    "/tmp",
    "--dir",
    "/inputs",
    "--dir",
    "/worker",
    "--chdir",
    "/tmp",
    "--setenv",
    "HOME",
    "/tmp",
    "--setenv",
    "TMPDIR",
    "/tmp",
    "--setenv",
    "LANG",
    "C.UTF-8",
];

pub(crate) struct ProducerBudget {
    pub(crate) timeout_ms: u64,
}

fn worker_runtime_roots(
    worker_binary: &std::path::Path,
    deadline: std::time::Instant,
) -> Result<std::vec::Vec<std::path::PathBuf>, crate::workflow::output::Failure> {
    if worker_binary.starts_with("/nix/store") {
        if let Some(root) = worker_binary.parent().and_then(std::path::Path::parent) {
            if root.parent() == Some(std::path::Path::new("/nix/store")) {
                return super::runtime::roots(root, deadline);
            }
        }
    }
    let mut roots = std::vec::Vec::new();
    if let Ok(bytes) = std::fs::read(worker_binary) {
        let prefix = b"/nix/store/";
        let mut cursor = 0usize;
        while cursor + prefix.len() < bytes.len() && roots.len() < MAX_STORE_ROOTS {
            let Some(rel) = bytes[cursor..]
                .windows(prefix.len())
                .position(|w| w == prefix)
            else {
                break;
            };
            let start = cursor + rel;
            let mut end = start + prefix.len();
            while end < bytes.len()
                && !matches!(bytes[end], 0 | b':' | b'/' | b' ' | b'\n' | b'\r' | b'\t')
            {
                end += 1;
            }
            if bytes[end..].starts_with(b"/lib") {
                if let Ok(path_str) = std::str::from_utf8(&bytes[start..end]) {
                    let candidate = std::path::PathBuf::from(path_str);
                    if candidate.is_dir() && !roots.contains(&candidate) {
                        match super::runtime::roots(&candidate, deadline) {
                            Ok(closure) => {
                                for item in closure {
                                    if roots.len() < MAX_STORE_ROOTS && !roots.contains(&item) {
                                        roots.push(item);
                                    }
                                }
                            }
                            Err(_) => roots.push(candidate),
                        }
                    }
                }
            }
            cursor = end;
        }
    }
    for public in ["/usr/lib", "/lib", "/lib64"] {
        let path = std::path::PathBuf::from(public);
        if path.is_dir() && !roots.contains(&path) {
            roots.push(path);
        }
    }
    Ok(roots)
}

fn u64_decimal(mut n: u64) -> std::string::String {
    let mut buf = [0u8; 20];
    let mut i = 20usize;
    loop {
        i -= 1;
        buf[i] = b'0' + u8::try_from(n % 10).unwrap_or(0);
        n /= 10;
        if n == 0 {
            break;
        }
    }
    std::string::String::from(std::str::from_utf8(&buf[i..]).unwrap_or("0"))
}

pub(crate) fn run_egglog_worker(
    request_json: &str,
    budget: &ProducerBudget,
) -> Result<super::Transcript, crate::workflow::output::Failure> {
    if !cfg!(target_os = "linux") {
        return Err(crate::workflow::output::Failure::unsupported(
            "sandbox-unavailable",
            "egglog sidecar requires Linux bubblewrap sandbox".into(),
        ));
    }
    let timeout_ms = budget.timeout_ms.clamp(100, PRODUCER_MAX_TIMEOUT_MS);
    let deadline = super::now() + std::time::Duration::from_millis(timeout_ms);

    let worker_bin = super::runtime::executable("NOBLE_EGGLOG_WORKER", &[])?;
    let bwrap = super::runtime::executable(
        "NOBLE_BWRAP",
        &[
            "/run/current-system/sw/bin/bwrap",
            "/usr/bin/bwrap",
            "/bin/bwrap",
        ],
    )?;
    let prlimit = super::runtime::executable(
        "NOBLE_PRLIMIT",
        &[
            "/run/current-system/sw/bin/prlimit",
            "/usr/bin/prlimit",
            "/bin/prlimit",
        ],
    )?;
    let systemd_run = super::runtime::executable(
        "NOBLE_SYSTEMD_RUN",
        &[
            "/run/current-system/sw/bin/systemd-run",
            "/usr/bin/systemd-run",
            "/bin/systemd-run",
        ],
    )?;
    let runtime_directory = super::configured_path(
        "XDG_RUNTIME_DIR",
        std::path::Path::new("/nonexistent/noble-user-runtime"),
    );
    if !runtime_directory.join("bus").exists() {
        return Err(crate::workflow::output::Failure::unsupported(
            "sandbox-unavailable",
            "active user systemd manager required for producer limits".into(),
        ));
    }

    let roots = worker_runtime_roots(&worker_bin, deadline)?;

    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| {
            d.as_secs()
                .wrapping_mul(1_000_000_000)
                .wrapping_add(u64::from(d.subsec_nanos()))
        });
    let mut name = std::string::String::from("noble-egglog-");
    name.push_str(&u64_decimal(u64::from(std::process::id())));
    name.push('-');
    name.push_str(&u64_decimal(stamp));
    let temp_dir = std::env::temp_dir().join(name);
    std::fs::create_dir_all(&temp_dir).map_err(|_| {
        crate::workflow::output::Failure::error(
            "producer-internal",
            "cannot create egglog staging directory".into(),
        )
    })?;
    let request_path = temp_dir.join("request.json");
    if std::fs::write(&request_path, request_json.as_bytes()).is_err() {
        let _ = std::fs::remove_dir_all(&temp_dir);
        return Err(crate::workflow::output::Failure::error(
            "producer-internal",
            "cannot write egglog request".into(),
        ));
    }

    let seconds = (timeout_ms / 1000).saturating_add(1);
    let mut cpu_arg = std::string::String::from("--cpu=");
    cpu_arg.push_str(&u64_decimal(seconds));
    cpu_arg.push(':');
    cpu_arg.push_str(&u64_decimal(seconds.saturating_add(1)));

    let mut command = std::process::Command::new(&systemd_run);
    command
        .env_clear()
        .env("XDG_RUNTIME_DIR", &runtime_directory)
        .args([
            "--user",
            "--scope",
            "--quiet",
            "--collect",
            "-p",
            "MemoryMax=268435456",
            "-p",
            "MemorySwapMax=0",
            "-p",
            "TasksMax=32",
            "--",
        ])
        .arg(&prlimit)
        .args(["--fsize=4194304:4194304", "--nofile=64:64", "--core=0:0"])
        .arg(&cpu_arg)
        .arg("--")
        .arg(&bwrap)
        .args(WORKER_ISOLATION_ARGUMENTS);
    for root in &roots {
        command.arg("--ro-bind").arg(root).arg(root);
    }
    command
        .arg("--ro-bind")
        .arg(&worker_bin)
        .arg("/worker/noble-egglog-worker")
        .arg("--ro-bind")
        .arg(&request_path)
        .arg("/inputs/request.json")
        .args([
            "--remount-ro",
            "/",
            "--",
            "/worker/noble-egglog-worker",
            "--request",
            "/inputs/request.json",
        ]);

    let result = super::process::capture(command, deadline);
    let _ = std::fs::remove_dir_all(&temp_dir);
    result
}
