#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{json, Map, Value};

use crate::util;

const PINNED_RUST_BIN: &str =
    "/nix/store/zs89x63sd9q0rvrlb9f4bwg4v0ka7jfw-rust-default-1.96.0-nightly-2026-03-21/bin";
const DEFAULT_CLOUD_HYPERVISOR_BIN: &str = "/run/current-system/sw/bin/cloud-hypervisor";
const DEFAULT_QEMU_BIN: &str = "/run/current-system/sw/bin/qemu-system-x86_64";
const DEFAULT_CLANG_BIN: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
const DEFAULT_LLD_BIN: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/ld.lld";

#[cfg(test)]
const DEFAULT_NOBLE_OS_CHV_ELF: &str = "/tmp/noble-os-chv.elf";
#[cfg(test)]
const DEFAULT_NOBLE_OS_QEMU_ELF: &str = "/tmp/noble-os-qemu.elf";
#[cfg(test)]
const DEFAULT_PURE_NOBLE_OS_ELF: &str = "/tmp/noble-pure-os.elf";
#[cfg(test)]
const DEFAULT_DISK_PATH: &str = "/tmp/noble-os-disk.img";
const DISK_SIZE_BYTES: u64 = 4 * 1024 * 1024;
const NVME_DISPOSABLE_SIZE_BYTES: u64 = 2 * 1024 * 1024;

const PINNED_DOSSIER_BLAKE3: &str =
    "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6";
const PINNED_APPROVAL_BLAKE3: &str =
    "6a36014a76e731c328929cf02eecca562e2d2d06c05bff2f787404acb79009f7";
const RELEASE_RECEIPT_SCHEMA: &str = "noble-pcc-release-receipt/v2";
const RELEASE_RECEIPT_DIGEST_DOMAIN: &str = "noble-pcc-release-receipt-digest/v2";
const RELEASE_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";
const NANODA_STACK_SIZE_BYTES: u64 = 8_388_608;
const PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

const PAYLOAD_A: &[u8] = b"NOBLE_AUTH_NVME_LBA0_OK_V2";
const PAYLOAD_B: &[u8] = b"NOBLE_REVOKED_FORBIDDEN_PAYLOAD";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VmmTarget {
    CloudHypervisor,
    Qemu,
}

impl VmmTarget {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "cloud-hypervisor" | "chv" => Ok(Self::CloudHypervisor),
            "qemu" | "qemu-kvm" => Ok(Self::Qemu),
            other => Err(format!(
                "unsupported --vmm '{other}' (expected cloud-hypervisor|qemu)"
            )),
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::CloudHypervisor => "cloud-hypervisor",
            Self::Qemu => "qemu",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum R5Profile {
    ComposedAuthorizedNvme,
    AuthorizedNvmeSubmit,
}

impl R5Profile {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "r5-hw-composed-authorized-nvme" => Ok(Self::ComposedAuthorizedNvme),
            "r5-hw-authorized-nvme-submit" => Ok(Self::AuthorizedNvmeSubmit),
            other => Err(format!(
                "unsupported --profile '{other}' (expected r5-hw-composed-authorized-nvme or r5-hw-authorized-nvme-submit)"
            )),
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::ComposedAuthorizedNvme => "r5-hw-composed-authorized-nvme",
            Self::AuthorizedNvmeSubmit => "r5-hw-authorized-nvme-submit",
        }
    }

    fn expected_theorem(self) -> &'static str {
        match self {
            Self::ComposedAuthorizedNvme => {
                "NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified"
            }
            Self::AuthorizedNvmeSubmit => "consumer_parametric_e2e_certified",
        }
    }

    fn expected_subject_kind(self) -> &'static str {
        match self {
            Self::ComposedAuthorizedNvme => "composed_nvme_auth_e2e",
            Self::AuthorizedNvmeSubmit => "composed_nvme_auth_parametric",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct NobleOsChvArgs {
    help: bool,
    vmm: VmmTarget,
    out_elf: PathBuf,
    no_net: bool,
    rebuild: bool,
    disk_path: String,
    no_disk: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PureNobleOsChvArgs {
    help: bool,
    vmm: VmmTarget,
    out_elf: PathBuf,
    rebuild: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct R5NvmeKvmArgs {
    help: bool,
    profile: R5Profile,
    candidate_nvme_ssa: Option<PathBuf>,
    elf_path: Option<PathBuf>,
    out_json: Option<PathBuf>,
    admitted_receipt: Option<PathBuf>,
    noble_pcc_bin: Option<PathBuf>,
    replay_admission: bool,
    olean_dir: Option<PathBuf>,
    verify_tamper_control: bool,
    timeout_secs: u64,
}

fn noble_os_chv_usage() -> &'static str {
    "\
Usage: cargo xtask run-noble-os-chv [OPTIONS]

Build and boot bare-metal Noble OS (Ring-0 PVH microkernel, 9 PCC-verified
kernels, 256-entry IDT, 7 SIPs, Redox-style scheme bus incl. blk: + fs:,
persistent VirtIO-blk BLAKE3 content-addressed filesystem, interactive serial +
TCP 2323 shell + TCP 6379 RESP2 KV server) interactively in Cloud Hypervisor
54.0 (default) or QEMU KVM.

Options:
  --vmm <cloud-hypervisor|qemu>  Target VMM (default: cloud-hypervisor)
  --out <ELF>                    Output PVH ELF path (default: /tmp/noble-os-chv.elf,
                                 or /tmp/noble-os-qemu.elf when --vmm qemu)
  --no-net                       Disable VirtIO networking (serial-only console)
  --disk <PATH>                  Raw VirtIO-blk disk image for the persistent fs:
                                 (default: /tmp/noble-os-disk.img; a 4 MiB sparse
                                 raw image is created automatically if missing)
  --no-disk                      Do not attach a VirtIO-blk disk (fs: unmounted)
  --rebuild                      Force rebuilding release noble-lower binary
  -h, --help                     Show this help message and exit

Networking:
  - cloud-hypervisor: attaches tap0 (172.16.2.54:2323 shell, 172.16.2.54:6379 RESP2)
    automatically when tap0 is present; falls back to serial-only if absent.
  - qemu: attaches user-mode VirtIO 1.0 net with hostfwd on
    127.0.0.1:2323 (shell) and 127.0.0.1:6379 (RESP2) unless --no-net.

Storage:
  - cloud-hypervisor: --disk path=<PATH>,image_type=raw
  - qemu: -drive file=<PATH>,format=raw,if=none,id=d0
          -device virtio-blk-pci,drive=d0,disable-legacy=on
  A blank (all-zero) disk is auto-formatted as NOBLCAFS on first boot; files
  written with 'write <name> <text>' persist across reboots on the same image.

Type 'help' at the 'noble> ' prompt, or 'shutdown' to cleanly power off the VM.
"
}

fn pure_noble_os_chv_usage() -> &'static str {
    "\
Usage: cargo xtask run-pure-noble-os-chv [OPTIONS]

Build and boot the 100% Pure Noble SSA OS (NOS-3: 0 lines of C11, 0 Clang,
0 ld.lld, 41,219 B Lean-proved Ring-0 kernel composing all 8 verified Pure
Noble OS kernels + tiny pure-Rust 4 KiB hardware W^X PVH trampoline)
interactively in Cloud Hypervisor 54.0 (default) or QEMU 11.1.2 KVM.

Options:
  --vmm <cloud-hypervisor|qemu>  Target VMM (default: cloud-hypervisor)
  --out <ELF>                    Output PVH ELF path (default: /tmp/noble-pure-os.elf)
  --rebuild                      Force rebuilding release noble-lower binary
  -h, --help                     Show this help message and exit

Type 'help' at the 'noble> ' prompt, or 'shutdown' to cleanly power off the VM.
"
}

fn r5_nvme_kvm_usage() -> &'static str {
    "\
Usage: cargo xtask test-r5-composed-nvme-kvm \\
  --elf <ELF_PATH> \\
  [--profile <r5-hw-composed-authorized-nvme|r5-hw-authorized-nvme-submit>] \\
  [--candidate-nvme-ssa <CANDIDATE_NSSA_PATH>] \\
  [--admitted-receipt <ADMISSION_JSON>] \\
  [--noble-pcc-bin <NOBLE_PCC_BIN>] \\
  [--replay-admission] \\
  [--olean-dir <OLEAN_DIR>] \\
  [--verify-tamper-control] \\
  [--out-json <JSON_PATH>] \\
  [--timeout <SECS>]
"
}

fn parse_noble_os_chv_args_with_defaults(
    args: &[String],
    default_disk: &Path,
    default_chv_out: &Path,
    default_qemu_out: &Path,
) -> Result<NobleOsChvArgs, String> {
    let mut vmm_raw = "cloud-hypervisor".to_string();
    let mut out_elf = default_chv_out.to_path_buf();
    let mut out_elf_explicit = false;
    let mut no_net = false;
    let mut rebuild = false;
    let mut disk_path = default_disk.to_string_lossy().into_owned();
    let mut no_disk = false;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg == "-h" || arg == "--help" {
            return Ok(NobleOsChvArgs {
                help: true,
                vmm: VmmTarget::CloudHypervisor,
                out_elf,
                no_net,
                rebuild,
                disk_path,
                no_disk,
            });
        } else if arg == "--no-net" {
            no_net = true;
            i += 1;
        } else if arg == "--rebuild" {
            rebuild = true;
            i += 1;
        } else if arg == "--no-disk" {
            no_disk = true;
            i += 1;
        } else if arg == "--disk" {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--disk requires a file path".to_string())?;
            disk_path = val.clone();
            i += 2;
        } else if let Some(val) = arg.strip_prefix("--disk=") {
            disk_path = val.to_string();
            i += 1;
        } else if arg == "--vmm" {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--vmm requires an argument (cloud-hypervisor|qemu)".to_string())?;
            vmm_raw = val.clone();
            i += 2;
        } else if let Some(val) = arg.strip_prefix("--vmm=") {
            vmm_raw = val.to_string();
            i += 1;
        } else if arg == "--out" {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--out requires a file path".to_string())?;
            out_elf = PathBuf::from(val);
            out_elf_explicit = true;
            i += 2;
        } else if let Some(val) = arg.strip_prefix("--out=") {
            out_elf = PathBuf::from(val);
            out_elf_explicit = true;
            i += 1;
        } else {
            return Err(format!("unknown option: {arg} (try --help)"));
        }
    }

    let vmm = VmmTarget::parse(&vmm_raw)?;
    if vmm == VmmTarget::Qemu && !out_elf_explicit {
        out_elf = default_qemu_out.to_path_buf();
    }

    Ok(NobleOsChvArgs {
        help: false,
        vmm,
        out_elf,
        no_net,
        rebuild,
        disk_path,
        no_disk,
    })
}

#[cfg(test)]
fn parse_noble_os_chv_args(args: &[String], default_disk: &str) -> Result<NobleOsChvArgs, String> {
    parse_noble_os_chv_args_with_defaults(
        args,
        Path::new(default_disk),
        Path::new(DEFAULT_NOBLE_OS_CHV_ELF),
        Path::new(DEFAULT_NOBLE_OS_QEMU_ELF),
    )
}

fn parse_pure_noble_os_chv_args_with_default(
    args: &[String],
    default_out: &Path,
) -> Result<PureNobleOsChvArgs, String> {
    let mut vmm_raw = "cloud-hypervisor".to_string();
    let mut out_elf = default_out.to_path_buf();
    let mut rebuild = false;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg == "-h" || arg == "--help" {
            return Ok(PureNobleOsChvArgs {
                help: true,
                vmm: VmmTarget::CloudHypervisor,
                out_elf,
                rebuild,
            });
        } else if arg == "--rebuild" {
            rebuild = true;
            i += 1;
        } else if arg == "--vmm" {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--vmm requires an argument (cloud-hypervisor|qemu)".to_string())?;
            vmm_raw = val.clone();
            i += 2;
        } else if let Some(val) = arg.strip_prefix("--vmm=") {
            vmm_raw = val.to_string();
            i += 1;
        } else if arg == "--out" {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--out requires a file path".to_string())?;
            out_elf = PathBuf::from(val);
            i += 2;
        } else if let Some(val) = arg.strip_prefix("--out=") {
            out_elf = PathBuf::from(val);
            i += 1;
        } else {
            return Err(format!("unknown option: {arg} (try --help)"));
        }
    }

    let vmm = VmmTarget::parse(&vmm_raw)?;
    Ok(PureNobleOsChvArgs {
        help: false,
        vmm,
        out_elf,
        rebuild,
    })
}

#[cfg(test)]
fn parse_pure_noble_os_chv_args(args: &[String]) -> Result<PureNobleOsChvArgs, String> {
    parse_pure_noble_os_chv_args_with_default(args, Path::new(DEFAULT_PURE_NOBLE_OS_ELF))
}

fn take_opt_value(args: &[String], i: &mut usize, flag: &str) -> Result<String, String> {
    let arg = &args[*i];
    if let Some(val) = arg.strip_prefix(&format!("{flag}=")) {
        *i += 1;
        return Ok(val.to_string());
    }
    let val = args
        .get(*i + 1)
        .ok_or_else(|| format!("{flag} requires a value"))?;
    *i += 2;
    Ok(val.clone())
}

fn parse_r5_nvme_kvm_args(args: &[String]) -> Result<R5NvmeKvmArgs, String> {
    let mut profile_raw = "r5-hw-composed-authorized-nvme".to_string();
    let mut candidate_nvme_ssa: Option<PathBuf> = None;
    let mut elf_path: Option<PathBuf> = None;
    let mut out_json: Option<PathBuf> = None;
    let mut admitted_receipt: Option<PathBuf> = None;
    let mut noble_pcc_bin: Option<PathBuf> = None;
    let mut replay_admission = false;
    let mut olean_dir: Option<PathBuf> = None;
    let mut verify_tamper_control = false;
    let mut timeout_secs: u64 = 20;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg == "-h" || arg == "--help" {
            return Ok(R5NvmeKvmArgs {
                help: true,
                profile: R5Profile::ComposedAuthorizedNvme,
                candidate_nvme_ssa,
                elf_path,
                out_json,
                admitted_receipt,
                noble_pcc_bin,
                replay_admission,
                olean_dir,
                verify_tamper_control,
                timeout_secs,
            });
        } else if arg == "--profile" || arg.starts_with("--profile=") {
            profile_raw = take_opt_value(args, &mut i, "--profile")?;
        } else if arg == "--candidate-nvme-ssa" || arg.starts_with("--candidate-nvme-ssa=") {
            let v = take_opt_value(args, &mut i, "--candidate-nvme-ssa")?;
            candidate_nvme_ssa = (!v.is_empty()).then(|| PathBuf::from(v));
        } else if arg == "--elf" || arg.starts_with("--elf=") {
            let v = take_opt_value(args, &mut i, "--elf")?;
            elf_path = (!v.is_empty()).then(|| PathBuf::from(v));
        } else if arg == "--admitted-receipt" || arg.starts_with("--admitted-receipt=") {
            let v = take_opt_value(args, &mut i, "--admitted-receipt")?;
            admitted_receipt = (!v.is_empty()).then(|| PathBuf::from(v));
        } else if arg == "--noble-pcc-bin" || arg.starts_with("--noble-pcc-bin=") {
            let v = take_opt_value(args, &mut i, "--noble-pcc-bin")?;
            noble_pcc_bin = (!v.is_empty()).then(|| PathBuf::from(v));
        } else if arg == "--replay-admission" {
            replay_admission = true;
            i += 1;
        } else if arg == "--olean-dir" || arg.starts_with("--olean-dir=") {
            let v = take_opt_value(args, &mut i, "--olean-dir")?;
            olean_dir = (!v.is_empty()).then(|| PathBuf::from(v));
        } else if arg == "--verify-tamper-control" {
            verify_tamper_control = true;
            i += 1;
        } else if arg == "--out-json" || arg.starts_with("--out-json=") {
            let v = take_opt_value(args, &mut i, "--out-json")?;
            out_json = (!v.is_empty()).then(|| PathBuf::from(v));
        } else if arg == "--timeout" || arg.starts_with("--timeout=") {
            let v = take_opt_value(args, &mut i, "--timeout")?;
            timeout_secs = v
                .parse::<u64>()
                .map_err(|_| format!("invalid --timeout '{v}' (expected positive integer seconds)"))?;
            if timeout_secs == 0 {
                return Err("--timeout must be > 0".to_string());
            }
        } else {
            return Err(format!("unknown argument '{arg}'\n{}", r5_nvme_kvm_usage()));
        }
    }

    let profile = R5Profile::parse(&profile_raw)?;
    if noble_pcc_bin.is_some() {
        verify_tamper_control = true;
    }

    Ok(R5NvmeKvmArgs {
        help: false,
        profile,
        candidate_nvme_ssa,
        elf_path,
        out_json,
        admitted_receipt,
        noble_pcc_bin,
        replay_admission,
        olean_dir,
        verify_tamper_control,
        timeout_secs,
    })
}

fn is_executable(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn env_or(key: &str, default: &str) -> String {
    match env::var(key) {
        Ok(v) if !v.is_empty() => v,
        _ => default.to_string(),
    }
}

fn path_with_pinned_rust() -> OsString {
    let current = env::var_os("PATH").unwrap_or_default();
    if Path::new(PINNED_RUST_BIN).is_dir() {
        let mut combined = OsString::from(PINNED_RUST_BIN);
        if !current.is_empty() {
            combined.push(":");
            combined.push(&current);
        }
        combined
    } else {
        current
    }
}

fn ensure_noble_lower(repo_root: &Path, rebuild: bool, log_tag: &str) -> Result<PathBuf, String> {
    let target_dir = match env::var("CARGO_TARGET_DIR") {
        Ok(v) if !v.is_empty() => PathBuf::from(v),
        _ => repo_root.join("target"),
    };
    let mut noble_lower_bin = match env::var("NOBLE_LOWER_BIN") {
        Ok(v) if !v.is_empty() => PathBuf::from(v),
        _ => target_dir.join("release/noble-lower"),
    };

    if rebuild || !is_executable(&noble_lower_bin) {
        eprintln!(
            "[{log_tag}] Building release noble-lower -> {} ...",
            noble_lower_bin.display()
        );
        let status = Command::new("cargo")
            .args([
                "build",
                "--manifest-path",
                &repo_root.join("Cargo.toml").to_string_lossy(),
                "--bin",
                "noble-lower",
                "--locked",
                "--release",
                "--quiet",
            ])
            .env("CARGO_TARGET_DIR", &target_dir)
            .env("PATH", path_with_pinned_rust())
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status()
            .map_err(|e| format!("failed to spawn cargo build: {e}"))?;
        if !status.success() {
            return Err(format!("cargo build noble-lower failed with status {status}"));
        }
        noble_lower_bin = target_dir.join("release/noble-lower");
    }

    if !is_executable(&noble_lower_bin) {
        return Err(format!(
            "noble-lower binary not executable: {}",
            noble_lower_bin.display()
        ));
    }
    Ok(noble_lower_bin)
}

fn exec_vmm(bin: &Path, args: &[String]) -> Result<(), String> {
    let mut cmd = Command::new(bin);
    cmd.args(args)
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let err = cmd.exec();
        Err(format!("failed to exec {}: {err}", bin.display()))
    }
    #[cfg(not(unix))]
    {
        let status = cmd
            .status()
            .map_err(|e| format!("failed to spawn {}: {e}", bin.display()))?;
        if !status.success() {
            return Err(format!("{} exited with status {status}", bin.display()));
        }
        Ok(())
    }
}

struct NobleOsVmmSpec {
    args: Vec<String>,
    notices: Vec<String>,
}

fn build_noble_os_vmm_args(
    opts: &NobleOsChvArgs,
    tap_name: &str,
    tap_present: bool,
    guest_mac: &str,
    qemu_shell_port: &str,
    qemu_resp_port: &str,
) -> NobleOsVmmSpec {
    let out_str = opts.out_elf.to_string_lossy().into_owned();
    let mut args = Vec::new();
    let mut notices = Vec::new();

    match opts.vmm {
        VmmTarget::CloudHypervisor => {
            args.extend([
                "--kernel".to_string(),
                out_str,
                "--cpus".to_string(),
                "boot=1".to_string(),
                "--memory".to_string(),
                "size=128M".to_string(),
                "--serial".to_string(),
                "tty".to_string(),
                "--console".to_string(),
                "off".to_string(),
            ]);
            if !opts.no_net && tap_present {
                args.push("--net".to_string());
                args.push(format!(
                    "tap={tap_name},mac={guest_mac},offload_tso=off,offload_ufo=off,offload_csum=off"
                ));
                notices.push(format!(
                    "[noble-os] Booting in Cloud Hypervisor with {tap_name} (TCP shell: 172.16.2.54:2323 | RESP2: 172.16.2.54:6379)"
                ));
            } else if !opts.no_net {
                notices.push(format!(
                    "[noble-os] Note: network interface '{tap_name}' not present; falling back to serial-only mode."
                ));
            } else {
                notices.push(
                    "[noble-os] Booting in Cloud Hypervisor (serial-only mode, --no-net)."
                        .to_string(),
                );
            }
            if !opts.no_disk {
                args.push("--disk".to_string());
                args.push(format!("path={},image_type=raw", opts.disk_path));
                notices.push(format!(
                    "[noble-os] Attaching VirtIO-blk disk: {}",
                    opts.disk_path
                ));
            } else {
                notices.push("[noble-os] No VirtIO-blk disk attached (--no-disk).".to_string());
            }
        }
        VmmTarget::Qemu => {
            args.extend([
                "-enable-kvm".to_string(),
                "-cpu".to_string(),
                "host".to_string(),
                "-m".to_string(),
                "128M".to_string(),
                "-nographic".to_string(),
                "-no-reboot".to_string(),
                "-kernel".to_string(),
                out_str,
            ]);
            if !opts.no_net {
                args.push("-netdev".to_string());
                args.push(format!(
                    "user,id=n0,hostfwd=tcp:127.0.0.1:{qemu_shell_port}-:2323,hostfwd=tcp:127.0.0.1:{qemu_resp_port}-:6379"
                ));
                args.push("-device".to_string());
                args.push("virtio-net-pci,disable-legacy=on,netdev=n0".to_string());
                notices.push(format!(
                    "[noble-os] Booting in QEMU KVM (TCP shell: 127.0.0.1:{qemu_shell_port} | RESP2: 127.0.0.1:{qemu_resp_port})"
                ));
            } else {
                notices.push("[noble-os] Booting in QEMU KVM (serial-only mode, --no-net).".to_string());
            }
            if !opts.no_disk {
                args.push("-drive".to_string());
                args.push(format!("file={},format=raw,if=none,id=d0", opts.disk_path));
                args.push("-device".to_string());
                args.push("virtio-blk-pci,drive=d0,disable-legacy=on".to_string());
                notices.push(format!(
                    "[noble-os] Attaching VirtIO-blk disk: {}",
                    opts.disk_path
                ));
            } else {
                notices.push("[noble-os] No VirtIO-blk disk attached (--no-disk).".to_string());
            }
        }
    }

    NobleOsVmmSpec { args, notices }
}

fn build_pure_noble_os_vmm_args(opts: &PureNobleOsChvArgs) -> Vec<String> {
    let out_str = opts.out_elf.to_string_lossy().into_owned();
    match opts.vmm {
        VmmTarget::CloudHypervisor => vec![
            "--kernel".to_string(),
            out_str,
            "--cpus".to_string(),
            "boot=1".to_string(),
            "--memory".to_string(),
            "size=128M".to_string(),
            "--console".to_string(),
            "off".to_string(),
            "--serial".to_string(),
            "tty".to_string(),
        ],
        VmmTarget::Qemu => vec![
            "-accel".to_string(),
            "kvm".to_string(),
            "-cpu".to_string(),
            "host".to_string(),
            "-m".to_string(),
            "128M".to_string(),
            "-nographic".to_string(),
            "-no-reboot".to_string(),
            "-kernel".to_string(),
            out_str,
        ],
    }
}

fn ensure_sparse_disk_image(disk_path: &str) -> Result<(), String> {
    if disk_path.is_empty() {
        return Err("--disk path must not be empty (use --no-disk to disable storage)".to_string());
    }
    let path = Path::new(disk_path);
    match fs::symlink_metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    format!("failed to create disk parent dir {}: {e}", parent.display())
                })?;
            }
        }
        let file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .map_err(|e| format!("failed to create disk image {}: {e}", path.display()))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            file.set_permissions(fs::Permissions::from_mode(0o600))
                .map_err(|e| format!("failed to set disk image mode {}: {e}", path.display()))?;
        }
        file.set_len(DISK_SIZE_BYTES)
            .map_err(|e| format!("failed to size disk image {}: {e}", path.display()))?;
        eprintln!("[noble-os] Created 4 MiB sparse raw disk image: {disk_path}");
        }
        Err(e) => {
            return Err(format!("failed to stat disk image {disk_path}: {e}"));
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(format!(
                    "--disk path must be a real regular non-symlink file: {disk_path}"
                ));
            }
        }
    }
    Ok(())
}

fn reject_symlink_destination(path: &Path, label: &str) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() || !meta.is_file() => Err(format!(
            "{label} must not be a symlink or non-regular path: {}",
            path.display()
        )),
        Ok(_) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("failed to stat {label} {}: {e}", path.display())),
    }
}

pub fn run_noble_os_chv(args: &[String]) -> Result<(), String> {
    let private_dir = util::TempDirGuard::new("noble-os-chv")?;
    let default_disk = match env::var("NOBLE_OS_DISK") {
        Ok(v) if !v.is_empty() => PathBuf::from(v),
        _ => private_dir.path().join("disk.img"),
    };
    let default_chv_out = private_dir.path().join("noble-os-chv.elf");
    let default_qemu_out = private_dir.path().join("noble-os-qemu.elf");
    let opts = parse_noble_os_chv_args_with_defaults(
        args,
        &default_disk,
        &default_chv_out,
        &default_qemu_out,
    )?;
    if opts.help {
        print!("{}", noble_os_chv_usage());
        return Ok(());
    }

    if !opts.no_disk {
        ensure_sparse_disk_image(&opts.disk_path)?;
    }
    reject_symlink_destination(&opts.out_elf, "output ELF path")?;

    let repo_root = util::repo_root()?;
    let noble_lower_bin = ensure_noble_lower(&repo_root, opts.rebuild, "noble-os")?;

    let clang_bin = PathBuf::from(env_or("NOBLE_CLANG_BIN", DEFAULT_CLANG_BIN));
    let lld_bin = PathBuf::from(env_or("NOBLE_LLD_BIN", DEFAULT_LLD_BIN));
    let cloud_hypervisor_bin =
        PathBuf::from(env_or("NOBLE_CLOUD_HYPERVISOR_BIN", DEFAULT_CLOUD_HYPERVISOR_BIN));
    let qemu_bin = PathBuf::from(env_or("NOBLE_QEMU_BIN", DEFAULT_QEMU_BIN));
    let tap_name = env_or("NOBLE_OS_TAP", "tap0");
    let guest_mac = env_or("NOBLE_OS_MAC", "52:54:00:12:34:56");
    let qemu_shell_port = env_or("NOBLE_OS_QEMU_SHELL_PORT", "2323");
    let qemu_resp_port = env_or("NOBLE_OS_QEMU_RESP_PORT", "6379");

    let mut build_args = vec![
        "build-noble-os".to_string(),
        "--out".to_string(),
        opts.out_elf.to_string_lossy().into_owned(),
        "--vmm".to_string(),
        opts.vmm.as_str().to_string(),
    ];
    if is_executable(&clang_bin) {
        build_args.push("--clang".to_string());
        build_args.push(clang_bin.to_string_lossy().into_owned());
    }
    if is_executable(&lld_bin) {
        build_args.push("--lld".to_string());
        build_args.push(lld_bin.to_string_lossy().into_owned());
    }

    eprintln!(
        "[noble-os] Building Noble OS PVH ELF ({}) -> {} ...",
        opts.vmm.as_str(),
        opts.out_elf.display()
    );
    let build_status = Command::new(&noble_lower_bin)
        .args(&build_args)
        .stdin(Stdio::inherit())
        .stdout(Stdio::null())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|e| format!("failed to spawn {}: {e}", noble_lower_bin.display()))?;
    if !build_status.success() {
        return Err(format!(
            "noble-lower build-noble-os failed with status {build_status}"
        ));
    }

    let tap_present = Path::new("/sys/class/net").join(&tap_name).is_dir();
    let spec = build_noble_os_vmm_args(
        &opts,
        &tap_name,
        tap_present,
        &guest_mac,
        &qemu_shell_port,
        &qemu_resp_port,
    );
    let vmm_bin = match opts.vmm {
        VmmTarget::CloudHypervisor => {
            if !is_executable(&cloud_hypervisor_bin) {
                return Err(format!(
                    "cloud-hypervisor not found at {}",
                    cloud_hypervisor_bin.display()
                ));
            }
            &cloud_hypervisor_bin
        }
        VmmTarget::Qemu => {
            if !is_executable(&qemu_bin) {
                return Err(format!(
                    "qemu-system-x86_64 not found at {}",
                    qemu_bin.display()
                ));
            }
            &qemu_bin
        }
    };

    for line in &spec.notices {
        eprintln!("{line}");
    }
    exec_vmm(vmm_bin, &spec.args)
}

pub fn run_pure_noble_os_chv(args: &[String]) -> Result<(), String> {
    let private_dir = util::TempDirGuard::new("noble-pure-os")?;
    let default_out = private_dir.path().join("noble-pure-os.elf");
    let opts = parse_pure_noble_os_chv_args_with_default(args, &default_out)?;
    if opts.help {
        print!("{}", pure_noble_os_chv_usage());
        return Ok(());
    }
    reject_symlink_destination(&opts.out_elf, "output ELF path")?;

    let repo_root = util::repo_root()?;
    let noble_lower_bin = ensure_noble_lower(&repo_root, opts.rebuild, "pure-noble-os")?;
    let cloud_hypervisor_bin =
        PathBuf::from(env_or("NOBLE_CLOUD_HYPERVISOR_BIN", DEFAULT_CLOUD_HYPERVISOR_BIN));
    let qemu_bin = PathBuf::from(env_or("NOBLE_QEMU_BIN", DEFAULT_QEMU_BIN));

    eprintln!(
        "[pure-noble-os] Emitting 0-C11, 0-Clang, 0-ld.lld Pure Noble OS PVH ELF -> {} ...",
        opts.out_elf.display()
    );
    let build_status = Command::new(&noble_lower_bin)
        .args([
            "build-pure-noble-os",
            "--out",
            &opts.out_elf.to_string_lossy(),
        ])
        .stdin(Stdio::inherit())
        .stdout(Stdio::null())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|e| format!("failed to spawn {}: {e}", noble_lower_bin.display()))?;
    if !build_status.success() {
        return Err(format!(
            "noble-lower build-pure-noble-os failed with status {build_status}"
        ));
    }

    let vmm_args = build_pure_noble_os_vmm_args(&opts);
    match opts.vmm {
        VmmTarget::CloudHypervisor => {
            if !is_executable(&cloud_hypervisor_bin) {
                return Err(format!(
                    "cloud-hypervisor not found at {}",
                    cloud_hypervisor_bin.display()
                ));
            }
            eprintln!("[pure-noble-os] Booting in Cloud Hypervisor 54.0 (serial tty)...");
            exec_vmm(&cloud_hypervisor_bin, &vmm_args)
        }
        VmmTarget::Qemu => {
            if !is_executable(&qemu_bin) {
                return Err(format!(
                    "qemu-system-x86_64 not found at {}",
                    qemu_bin.display()
                ));
            }
            eprintln!("[pure-noble-os] Booting in QEMU 11.1.2 KVM (serial nographic)...");
            exec_vmm(&qemu_bin, &vmm_args)
        }
    }
}

struct WritableCleanupGuard {
    dir: PathBuf,
}

impl WritableCleanupGuard {
    fn new(prefix: &str) -> Result<Self, String> {
        Ok(Self {
            dir: util::create_private_temp_dir(prefix)?,
        })
    }

    fn path(&self) -> &Path {
        &self.dir
    }
}

#[cfg(unix)]
fn make_tree_writable(path: &Path) {
    use std::os::unix::fs::PermissionsExt;
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return;
        }
        let mode = meta.permissions().mode() | 0o200;
        let _ = fs::set_permissions(path, fs::Permissions::from_mode(mode));
        if meta.is_dir() {
            if let Ok(rd) = fs::read_dir(path) {
                for entry in rd.flatten() {
                    make_tree_writable(&entry.path());
                }
            }
        }
    }
}

impl Drop for WritableCleanupGuard {
    fn drop(&mut self) {
        #[cfg(unix)]
        make_tree_writable(&self.dir);
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn is_lower_hex_len(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len
        && s.bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn recompute_v2_release_receipt_blake3(rec: &Map<String, Value>) -> Result<String, String> {
    let mut buf = Vec::new();
    buf.extend_from_slice(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
    buf.push(0);

    const STR_FIELDS: [&str; 14] = [
        "schema",
        "subject_kind",
        "trust_model",
        "artifact_blake3",
        "claim_id",
        "source_closure_blake3",
        "base_closure_blake3",
        "export_blake3",
        "lean_binary_sha256",
        "libleanshared_sha256",
        "leanexport_sha256",
        "nanoda_sha256",
        "con_ron_sha256",
        "leanchecker_paranoid_sha256",
    ];
    for k in STR_FIELDS {
        let val = rec
            .get(k)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("v2 release_receipt field `{k}` must be string"))?;
        let b = val.as_bytes();
        buf.extend_from_slice(&(b.len() as u64).to_le_bytes());
        buf.extend_from_slice(b);
        buf.push(0);
    }

    let stack_bytes = rec
        .get("nanoda_stack_size_bytes")
        .and_then(Value::as_u64)
        .ok_or_else(|| "v2 release_receipt numeric/axioms field invalid".to_string())?;
    let con_ron_decls = rec
        .get("con_ron_declarations_checked")
        .and_then(Value::as_u64)
        .ok_or_else(|| "v2 release_receipt numeric/axioms field invalid".to_string())?;
    let axioms = rec
        .get("axioms")
        .and_then(Value::as_array)
        .ok_or_else(|| "v2 release_receipt numeric/axioms field invalid".to_string())?;

    buf.extend_from_slice(&stack_bytes.to_le_bytes());
    buf.extend_from_slice(&con_ron_decls.to_le_bytes());
    buf.extend_from_slice(&(axioms.len() as u64).to_le_bytes());
    for ax in axioms {
        let ax_str = ax
            .as_str()
            .ok_or_else(|| "v2 release_receipt axiom must be string".to_string())?;
        let ab = ax_str.as_bytes();
        buf.extend_from_slice(&(ab.len() as u64).to_le_bytes());
        buf.extend_from_slice(ab);
        buf.push(0);
    }

    Ok(util::blake3_hex(&buf))
}

fn validate_admission_json(
    adm: &Value,
    expected_elf_blake3: &str,
    active_profile: R5Profile,
) -> Result<String, String> {
    let entries = adm
        .get("entries")
        .and_then(Value::as_array)
        .filter(|arr| arr.len() == 1)
        .ok_or_else(|| "admission receipt missing entries[0] or v2 release_receipt".to_string())?;
    let entry0 = entries[0]
        .as_object()
        .ok_or_else(|| "admission receipt entries[0] is not an object".to_string())?;
    let v2_rec = adm
        .get("release_receipt")
        .and_then(Value::as_object)
        .ok_or_else(|| "admission receipt missing entries[0] or v2 release_receipt".to_string())?;

    let recomputed_v2 = recompute_v2_release_receipt_blake3(v2_rec)?;
    let v2_axioms = v2_rec
        .get("axioms")
        .and_then(Value::as_array)
        .ok_or_else(|| "v2 release_receipt missing axioms array".to_string())?;
    let axioms_ok = v2_axioms
        .iter()
        .all(|a| a.as_str().is_some_and(|s| PERMITTED_AXIOMS.contains(&s)));
    let admitted_digest = adm
        .get("admitted_os_image_digest")
        .and_then(Value::as_str)
        .unwrap_or("");

    let ok_adm = adm.get("passed").and_then(Value::as_bool) == Some(true)
        && adm.get("admitted").and_then(Value::as_bool) == Some(true)
        && adm.get("live_replayed").and_then(Value::as_bool) == Some(true)
        && adm.get("authority_mode").and_then(Value::as_str)
            == Some("live-replayed-admitted-os-image")
        && adm.get("profile").and_then(Value::as_str) == Some(active_profile.as_str())
        && adm.get("image_blake3").and_then(Value::as_str) == Some(expected_elf_blake3)
        && adm.get("dossier_blake3").and_then(Value::as_str) == Some(PINNED_DOSSIER_BLAKE3)
        && adm.get("dossier_approval_blake3").and_then(Value::as_str)
            == Some(PINNED_APPROVAL_BLAKE3)
        && is_lower_hex_len(admitted_digest, 64)
        && entry0.get("composition_theorem").and_then(Value::as_str)
            == Some(active_profile.expected_theorem())
        && entry0.get("live_replayed").and_then(Value::as_bool) == Some(true)
        && v2_rec.get("schema").and_then(Value::as_str) == Some(RELEASE_RECEIPT_SCHEMA)
        && v2_rec.get("subject_kind").and_then(Value::as_str)
            == Some(active_profile.expected_subject_kind())
        && v2_rec.get("trust_model").and_then(Value::as_str) == Some(RELEASE_TRUST_MODEL)
        && v2_rec.get("nanoda_stack_size_bytes").and_then(Value::as_u64)
            == Some(NANODA_STACK_SIZE_BYTES)
        && v2_rec
            .get("con_ron_declarations_checked")
            .and_then(Value::as_u64)
            .is_some_and(|n| n > 0)
        && axioms_ok
        && v2_rec.get("artifact_blake3").and_then(Value::as_str)
            == entry0.get("range_blake3").and_then(Value::as_str)
        && v2_rec.get("artifact_blake3").and_then(Value::as_str).is_some()
        && v2_rec.get("receipt_blake3").and_then(Value::as_str)
            == entry0.get("release_receipt_blake3").and_then(Value::as_str)
        && v2_rec.get("receipt_blake3").and_then(Value::as_str) == Some(recomputed_v2.as_str());

    if !ok_adm {
        return Err("admission receipt field/digest/v2-receipt verification failed".to_string());
    }
    Ok(admitted_digest.to_string())
}

fn line_matches_doorbell(line: &str, prefix: &str, key: &str, expected_id: &str) -> bool {
    let mut search_from = 0;
    while let Some(pos) = line[search_from..].find(prefix) {
        let after_prefix = &line[search_from + pos + prefix.len()..];
        let trimmed = after_prefix.trim_start_matches(|c: char| c.is_ascii_whitespace());
        let had_ws_before_key = trimmed.len() < after_prefix.len();
        if had_ws_before_key {
            if let Some(after_key) = trimmed.strip_prefix(key) {
                let after_ws = after_key.trim_start_matches(|c: char| c.is_ascii_whitespace());
                let had_ws_after_key = after_ws.len() < after_key.len();
                if had_ws_after_key {
                    if let Some(rest) = after_ws.strip_prefix(expected_id) {
                        let boundary = rest
                            .chars()
                            .next()
                            .is_none_or(|ch| !ch.is_ascii_alphanumeric() && ch != '_');
                        if boundary {
                            return true;
                        }
                    }
                }
            }
        }
        search_from += pos + prefix.len();
    }
    false
}

fn bytes_contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

fn tail_chars(s: &str, max_chars: usize) -> String {
    let trimmed = s.trim();
    let count = trimmed.chars().count();
    if count <= max_chars {
        trimmed.to_string()
    } else {
        trimmed.chars().skip(count - max_chars).collect()
    }
}

fn run_qemu_with_timeout(
    qemu_bin: &Path,
    args: &[String],
    stderr_log: &Path,
    timeout_secs: u64,
) -> Result<i32, String> {
    let stderr_file = File::create(stderr_log)
        .map_err(|e| format!("failed to create {}: {e}", stderr_log.display()))?;
    let mut child = Command::new(qemu_bin)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::from(stderr_file))
        .spawn()
        .map_err(|e| format!("failed to spawn {}: {e}", qemu_bin.display()))?;

    let deadline = Instant::now() + Duration::from_secs(timeout_secs);
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                return Ok(status.code().unwrap_or(-1));
            }
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Ok(124);
                }
                thread::sleep(Duration::from_millis(25));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("failed waiting on qemu: {e}"));
            }
        }
    }
}

pub fn run_test_r5_composed_nvme_kvm(args: &[String]) -> Result<(), String> {
    let opts = parse_r5_nvme_kvm_args(args)?;
    if opts.help {
        eprint!("{}", r5_nvme_kvm_usage());
        return Ok(());
    }

    let elf_path = match &opts.elf_path {
        Some(p) if p.is_file() => p.clone(),
        other => {
            let got = other
                .as_ref()
                .map(|p| p.display().to_string())
                .unwrap_or_default();
            return Err(format!(
                "--elf <path> is required and must exist (got '{got}')"
            ));
        }
    };

    if let Some(ref receipt) = opts.admitted_receipt {
        if !receipt.is_file() {
            return Err(format!(
                "--admitted-receipt <path> does not exist (got '{}')",
                receipt.display()
            ));
        }
    }

    if let Some(ref pcc_bin) = opts.noble_pcc_bin {
        if !is_executable(pcc_bin) {
            return Err(format!(
                "--noble-pcc-bin is not executable (got '{}')",
                pcc_bin.display()
            ));
        }
    } else if opts.verify_tamper_control || opts.replay_admission {
        return Err(
            "--replay-admission and --verify-tamper-control require --noble-pcc-bin <path>"
                .to_string(),
        );
    }

    if opts.profile == R5Profile::AuthorizedNvmeSubmit
        && (opts.replay_admission || opts.verify_tamper_control)
    {
        match &opts.candidate_nvme_ssa {
            Some(p) if p.is_file() => {}
            other => {
                let got = other
                    .as_ref()
                    .map(|p| p.display().to_string())
                    .unwrap_or_default();
                return Err(format!(
                    "--profile r5-hw-authorized-nvme-submit requires existing --candidate-nvme-ssa <path> (got '{got}')"
                ));
            }
        }
    } else if let Some(ref cand) = opts.candidate_nvme_ssa {
        if !cand.is_file() {
            return Err(format!(
                "--candidate-nvme-ssa <path> does not exist (got '{}')",
                cand.display()
            ));
        }
    }

    if let Some(ref olean_dir) = opts.olean_dir {
        if !opts.replay_admission && !opts.verify_tamper_control {
            return Err(
                "--olean-dir requires --replay-admission or --verify-tamper-control".to_string(),
            );
        }
        if !olean_dir.is_dir() {
            return Err(format!(
                "--olean-dir does not exist or is not a directory (got '{}')",
                olean_dir.display()
            ));
        }
    }

    let qemu_bin = PathBuf::from(env_or("NOBLE_QEMU_BIN", DEFAULT_QEMU_BIN));
    if !is_executable(&qemu_bin) {
        return Err(format!(
            "QEMU binary not executable at '{}'",
            qemu_bin.display()
        ));
    }

    let repo_root = util::repo_root()?;
    let git_out = util::run_capture("git", &["rev-parse", "HEAD"], Some(&repo_root), &BTreeMap::new())?;
    if !git_out.status.success() {
        return Err(format!(
            "git rev-parse HEAD failed: {}",
            String::from_utf8_lossy(&git_out.stderr)
        ));
    }
    let git_commit = String::from_utf8_lossy(&git_out.stdout).trim().to_string();
    if !is_lower_hex_len(&git_commit, 40) {
        return Err(format!(
            "failed resolving 40-char git HEAD commit (got '{git_commit}')"
        ));
    }

    let noble_pcc_sha256 = match &opts.noble_pcc_bin {
        Some(p) => Some(util::sha256_file_hex(p)?),
        None => None,
    };

    let work_dir = WritableCleanupGuard::new("noble-r5-composed-kvm")?;
    let boot_elf = work_dir.path().join("boot-candidate.elf");
    fs::copy(&elf_path, &boot_elf).map_err(|e| {
        format!(
            "failed copying {} to {}: {e}",
            elf_path.display(),
            boot_elf.display()
        )
    })?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&boot_elf, fs::Permissions::from_mode(0o400))
            .map_err(|e| format!("failed setting 0400 permissions on {}: {e}", boot_elf.display()))?;
    }

    let boot_bytes_pre = fs::read(&boot_elf)
        .map_err(|e| format!("failed reading {}: {e}", boot_elf.display()))?;
    let elf_size_bytes = boot_bytes_pre.len() as u64;
    let elf_blake3_pre = util::blake3_hex(&boot_bytes_pre);
    let elf_sha256_pre = util::sha256_hex(&boot_bytes_pre);
    if !is_lower_hex_len(&elf_blake3_pre, 64) || !is_lower_hex_len(&elf_sha256_pre, 64) {
        return Err("failed pre-boot hashing of read-only candidate ELF".to_string());
    }

    let nvme_raw = work_dir.path().join("nvme-disposable.raw");
    let serial_log = work_dir.path().join("serial.log");
    let trace_log = work_dir.path().join("qemu-nvme-trace.log");
    let stderr_log = work_dir.path().join("qemu-stderr.log");

    let mut replay_exit: i32 = -1;
    let mut replay_stdout = String::new();
    let mut replay_stderr = String::new();
    if opts.replay_admission {
        let pcc_bin = opts
            .noble_pcc_bin
            .as_ref()
            .ok_or_else(|| "--replay-admission requires --noble-pcc-bin".to_string())?;
        let mut replay_args = vec![
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            opts.profile.as_str().to_string(),
            "--elf".to_string(),
            boot_elf.to_string_lossy().into_owned(),
            "--require-live-replay".to_string(),
        ];
        if let Some(ref cand) = opts.candidate_nvme_ssa {
            replay_args.push("--candidate-nvme-ssa".to_string());
            replay_args.push(cand.to_string_lossy().into_owned());
        }
        if let Some(ref olean) = opts.olean_dir {
            replay_args.push("--olean-dir".to_string());
            replay_args.push(olean.to_string_lossy().into_owned());
        }
        let output = Command::new(pcc_bin)
            .args(&replay_args)
            .current_dir(&repo_root)
            .output()
            .map_err(|e| format!("failed spawning {}: {e}", pcc_bin.display()))?;
        replay_exit = output.status.code().unwrap_or(-1);
        replay_stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        replay_stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    }

    let nvme_file = File::create(&nvme_raw)
        .map_err(|e| format!("failed creating {}: {e}", nvme_raw.display()))?;
    nvme_file
        .set_len(NVME_DISPOSABLE_SIZE_BYTES)
        .map_err(|e| format!("failed sizing {}: {e}", nvme_raw.display()))?;
    drop(nvme_file);

    let qemu_exit = if opts.replay_admission && replay_exit != 0 {
        -1
    } else {
        let qemu_args = vec![
            "-accel".to_string(),
            "kvm".to_string(),
            "-cpu".to_string(),
            "host".to_string(),
            "-m".to_string(),
            "128M".to_string(),
            "-display".to_string(),
            "none".to_string(),
            "-monitor".to_string(),
            "none".to_string(),
            "-no-reboot".to_string(),
            "-serial".to_string(),
            format!("file:{}", serial_log.display()),
            "-kernel".to_string(),
            boot_elf.to_string_lossy().into_owned(),
            "-drive".to_string(),
            format!("file={},if=none,id=nvm0,format=raw", nvme_raw.display()),
            "-device".to_string(),
            "nvme,serial=noble0,drive=nvm0".to_string(),
            "-trace".to_string(),
            "pci_nvme_mmio_doorbell_sq".to_string(),
            "-trace".to_string(),
            "pci_nvme_mmio_doorbell_cq".to_string(),
            "-D".to_string(),
            trace_log.to_string_lossy().into_owned(),
        ];
        run_qemu_with_timeout(&qemu_bin, &qemu_args, &stderr_log, opts.timeout_secs)?
    };

    let boot_bytes_post = fs::read(&boot_elf)
        .map_err(|e| format!("failed post-boot reading {}: {e}", boot_elf.display()))?;
    let elf_blake3_post = util::blake3_hex(&boot_bytes_post);
    let elf_sha256_post = util::sha256_hex(&boot_bytes_post);

    // ONLY live replay (`--replay-admission`) on the exact private 0400 boot copy may set
    // `release_admitted = true` and `admission_replayed_on_boot_copy = true`.
    let mut release_admitted = false;
    let mut admission_replayed_on_boot_copy = false;
    let mut admitted_os_image_digest: Option<String> = None;
    let mut admission_replay_error: Option<String> = None;
    let mut external_receipt_digest_matched: Option<bool> = None;
    let mut admission_receipt_error: Option<String> = None;

    if opts.replay_admission {
        let replay_res: Result<String, String> = (|| {
            if replay_exit != 0 {
                return Err(format!(
                    "live replay exited with status {replay_exit}: stderr={:?} stdout={:?}",
                    tail_chars(&replay_stderr, 400),
                    tail_chars(&replay_stdout, 400),
                ));
            }
            let replay_adm: Value = serde_json::from_str(&replay_stdout)
                .map_err(|e| format!("invalid replay admission JSON: {e}"))?;
            validate_admission_json(&replay_adm, &elf_blake3_pre, opts.profile)
        })();
        match replay_res {
            Ok(digest) => {
                admission_replayed_on_boot_copy = true;
                release_admitted = true;
                admitted_os_image_digest = Some(digest);
            }
            Err(err) => {
                admission_replay_error = Some(err);
            }
        }
    }

    if let Some(ref ext_path) = opts.admitted_receipt {
        external_receipt_digest_matched = Some(false);
        let ext_res: Result<(), String> = (|| {
            let ext_raw = fs::read_to_string(ext_path)
                .map_err(|e| format!("failed reading {}: {e}", ext_path.display()))?;
            let ext_adm: Value = serde_json::from_str(&ext_raw)
                .map_err(|e| format!("invalid external admission JSON: {e}"))?;
            let ext_digest = validate_admission_json(&ext_adm, &elf_blake3_pre, opts.profile)?;
            if opts.replay_admission {
                if let Some(ref replayed) = admitted_os_image_digest {
                    if &ext_digest != replayed {
                        return Err(format!(
                            "external receipt admitted_os_image_digest ({ext_digest}) != live-replayed boot copy digest ({replayed})"
                        ));
                    }
                }
            }
            Ok(())
        })();
        match ext_res {
            Ok(()) => external_receipt_digest_matched = Some(true),
            Err(err) => admission_receipt_error = Some(err),
        }
    }

    let admission_receipt_verified = if opts.replay_admission {
        admission_replayed_on_boot_copy
    } else {
        false
    };

    // 1-bit linked-root tamper control via --noble-pcc-bin
    let mut tamper_control_rejected_root_1bit: Option<bool> = None;
    let mut tamper_control_output: Option<String> = None;
    if opts.verify_tamper_control {
        let pcc_bin = opts
            .noble_pcc_bin
            .as_ref()
            .ok_or_else(|| "--verify-tamper-control requires --noble-pcc-bin".to_string())?;
        let tamper_elf = work_dir.path().join("tampered-root-1bit.elf");
        let mut raw = boot_bytes_pre;
        let flip_off = 8192 + 17;
        if flip_off >= raw.len() {
            tamper_control_rejected_root_1bit = Some(false);
            tamper_control_output = Some(format!(
                "ELF too short ({} B) for linked root offset {flip_off}",
                raw.len()
            ));
        } else {
            raw[flip_off] ^= 0x01;
            fs::write(&tamper_elf, &raw)
                .map_err(|e| format!("failed writing {}: {e}", tamper_elf.display()))?;
            let mut tamper_args = vec![
                "verify-release-profile".to_string(),
                "--profile".to_string(),
                opts.profile.as_str().to_string(),
                "--elf".to_string(),
                tamper_elf.to_string_lossy().into_owned(),
                "--require-live-replay".to_string(),
            ];
            if let Some(ref cand) = opts.candidate_nvme_ssa {
                tamper_args.push("--candidate-nvme-ssa".to_string());
                tamper_args.push(cand.to_string_lossy().into_owned());
            }
            if let Some(ref olean) = opts.olean_dir {
                tamper_args.push("--olean-dir".to_string());
                tamper_args.push(olean.to_string_lossy().into_owned());
            }
            let out = Command::new(pcc_bin)
                .args(&tamper_args)
                .current_dir(&repo_root)
                .output()
                .map_err(|e| format!("failed running tamper control: {e}"))?;
            let combined = format!(
                "{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            let rejected = match opts.profile {
                R5Profile::AuthorizedNvmeSubmit => {
                    !out.status.success()
                        && (combined.contains("E_PCC_REGALLOC_BYTES_MISMATCH")
                            || combined.contains("E_LOADER_RANGE_BLAKE3_MISMATCH"))
                }
                R5Profile::ComposedAuthorizedNvme => {
                    !out.status.success() && combined.contains("E_LOADER_RANGE_BLAKE3_MISMATCH")
                }
            };
            tamper_control_rejected_root_1bit = Some(rejected);
            tamper_control_output = Some(tail_chars(&combined, 400));
        }
    }

    let serial_text = fs::read(&serial_log)
        .map(|b| String::from_utf8_lossy(&b).into_owned())
        .unwrap_or_default();
    let trace_text = fs::read(&trace_log)
        .map(|b| String::from_utf8_lossy(&b).into_owned())
        .unwrap_or_default();
    let stderr_text = fs::read(&stderr_log)
        .map(|b| String::from_utf8_lossy(&b).into_owned())
        .unwrap_or_default();

    let mut lba0 = vec![0u8; 512];
    {
        let mut f = File::open(&nvme_raw)
            .map_err(|e| format!("failed opening {}: {e}", nvme_raw.display()))?;
        let n = f
            .read(&mut lba0)
            .map_err(|e| format!("failed reading LBA 0 from {}: {e}", nvme_raw.display()))?;
        lba0.truncate(n);
    }

    let sq1_events: Vec<String> = trace_text
        .lines()
        .filter(|ln| line_matches_doorbell(ln, "pci_nvme_mmio_doorbell_sq", "sqid", "1"))
        .map(ToString::to_string)
        .collect();
    let cq1_events: Vec<String> = trace_text
        .lines()
        .filter(|ln| line_matches_doorbell(ln, "pci_nvme_mmio_doorbell_cq", "cqid", "1"))
        .map(ToString::to_string)
        .collect();

    let serial_lines: Vec<String> = serial_text
        .lines()
        .map(str::trim)
        .filter(|ln| !ln.is_empty())
        .map(ToString::to_string)
        .collect();
    let has_auth_ok = serial_lines.iter().any(|l| l == "AUTH_NVME_WRITE_OK");
    let has_denied = serial_lines.iter().any(|l| l == "UNAUTH_NVME_DENIED");
    let has_fail = serial_lines.iter().any(|l| l == "R5_COMPOSED_FAIL");

    let lba0_prefix_ok = lba0.starts_with(PAYLOAD_A);
    let lba0_no_payload_b = !bytes_contains_subslice(&lba0, PAYLOAD_B);
    let lba0_tail_zero = lba0.len() >= PAYLOAD_A.len()
        && lba0[PAYLOAD_A.len()..].iter().all(|&b| b == 0);

    let mut checks = Map::new();
    checks.insert(
        "elf_immutable_blake3_pre_eq_post".to_string(),
        Value::Bool(elf_blake3_pre.len() == 64 && elf_blake3_pre == elf_blake3_post),
    );
    checks.insert(
        "elf_immutable_sha256_pre_eq_post".to_string(),
        Value::Bool(elf_sha256_pre.len() == 64 && elf_sha256_pre == elf_sha256_post),
    );
    checks.insert("qemu_clean_exit_0".to_string(), Value::Bool(qemu_exit == 0));
    checks.insert(
        "serial_has_auth_nvme_write_ok".to_string(),
        Value::Bool(has_auth_ok),
    );
    checks.insert(
        "serial_has_unauth_nvme_denied".to_string(),
        Value::Bool(has_denied),
    );
    checks.insert("serial_no_fail_marker".to_string(), Value::Bool(!has_fail));
    checks.insert("lba0_has_payload_a".to_string(), Value::Bool(lba0_prefix_ok));
    checks.insert(
        "lba0_zero_bytes_of_payload_b".to_string(),
        Value::Bool(lba0_no_payload_b),
    );
    checks.insert("lba0_tail_zeroed".to_string(), Value::Bool(lba0_tail_zero));
    checks.insert(
        "qemu_trace_sq1_doorbell_count_eq_1".to_string(),
        Value::Bool(sq1_events.len() == 1),
    );
    checks.insert(
        "qemu_trace_cq1_doorbell_count_eq_1".to_string(),
        Value::Bool(cq1_events.len() == 1),
    );
    if opts.replay_admission {
        checks.insert(
            "admission_replayed_on_boot_copy".to_string(),
            Value::Bool(admission_replayed_on_boot_copy),
        );
    }
    if opts.admitted_receipt.is_some() {
        checks.insert(
            "external_receipt_digest_matched".to_string(),
            Value::Bool(external_receipt_digest_matched == Some(true)),
        );
    }
    if opts.verify_tamper_control {
        checks.insert(
            "tamper_control_rejected_root_1bit".to_string(),
            Value::Bool(tamper_control_rejected_root_1bit == Some(true)),
        );
    }

    let passed = checks.values().all(|v| v.as_bool() == Some(true));

    let lba0_first_64 = &lba0[..lba0.len().min(64)];
    let trimmed_prefix = match lba0_first_64.iter().rposition(|&b| b != 0) {
        Some(idx) => &lba0_first_64[..=idx],
        None => &[],
    };
    let lba0_prefix_ascii: String = trimmed_prefix
        .iter()
        .map(|&b| if b.is_ascii() { b as char } else { '\u{FFFD}' })
        .collect();
    let lba0_first_64_hex = util::hex_encode(lba0_first_64);

    let stderr_all: Vec<&str> = stderr_text.lines().collect();
    let stderr_tail: Vec<String> = stderr_all
        .iter()
        .skip(stderr_all.len().saturating_sub(10))
        .map(|s| (*s).to_string())
        .collect();

    let elf_basename = elf_path
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();

    let mut report = Map::new();
    report.insert(
        "schema".to_string(),
        json!("noble-r5-composed-nvme-kvm-smoke/v2"),
    );
    report.insert("profile".to_string(), json!(opts.profile.as_str()));
    report.insert("evidence_class".to_string(), json!("ObservedRun"));
    report.insert("release_admitted".to_string(), json!(release_admitted));
    report.insert(
        "admission_replayed_on_boot_copy".to_string(),
        json!(admission_replayed_on_boot_copy),
    );
    report.insert("passed".to_string(), json!(passed));
    report.insert("git_commit".to_string(), json!(git_commit));
    report.insert("noble_pcc_sha256".to_string(), json!(noble_pcc_sha256));
    report.insert(
        "admitted_os_image_digest".to_string(),
        json!(admitted_os_image_digest),
    );
    report.insert(
        "admission_receipt_verified".to_string(),
        json!(admission_receipt_verified),
    );
    report.insert(
        "admission_replay_error".to_string(),
        json!(admission_replay_error),
    );
    report.insert(
        "external_receipt_digest_matched".to_string(),
        json!(external_receipt_digest_matched),
    );
    report.insert(
        "admission_receipt_error".to_string(),
        json!(admission_receipt_error),
    );
    report.insert(
        "tamper_control_rejected_root_1bit".to_string(),
        json!(tamper_control_rejected_root_1bit),
    );
    report.insert("elf_basename".to_string(), json!(elf_basename));
    report.insert("elf_size_bytes".to_string(), json!(elf_size_bytes));
    report.insert("elf_sha256_pre".to_string(), json!(elf_sha256_pre));
    report.insert("elf_sha256_post".to_string(), json!(elf_sha256_post));
    report.insert("elf_sha256".to_string(), json!(elf_sha256_pre));
    report.insert("elf_blake3_pre".to_string(), json!(elf_blake3_pre));
    report.insert("elf_blake3_post".to_string(), json!(elf_blake3_post));
    report.insert("elf_blake3".to_string(), json!(elf_blake3_pre));
    report.insert("qemu_exit_code".to_string(), json!(qemu_exit));
    report.insert("serial_lines".to_string(), json!(serial_lines));
    report.insert("lba0_prefix_ascii".to_string(), json!(lba0_prefix_ascii));
    report.insert("lba0_first_64_hex".to_string(), json!(lba0_first_64_hex));
    report.insert(
        "qemu_trace_sq1_doorbell_count".to_string(),
        json!(sq1_events.len()),
    );
    report.insert("qemu_trace_sq1_events".to_string(), json!(sq1_events));
    report.insert(
        "qemu_trace_cq1_doorbell_count".to_string(),
        json!(cq1_events.len()),
    );
    report.insert("qemu_trace_cq1_events".to_string(), json!(cq1_events));
    report.insert("checks".to_string(), Value::Object(checks));
    report.insert("qemu_stderr_tail".to_string(), json!(stderr_tail));
    if let Some(ref out) = tamper_control_output {
        if tamper_control_rejected_root_1bit != Some(true) {
            report.insert("tamper_control_output".to_string(), json!(out));
        }
    }

    let rendered = format!(
        "{}\n",
        serde_json::to_string_pretty(&Value::Object(report))
            .map_err(|e| format!("failed serializing report JSON: {e}"))?
    );

    if let Some(ref out_json_path) = opts.out_json {
        if let Some(parent) = out_json_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    format!(
                        "failed creating parent dir {}: {e}",
                        parent.display()
                    )
                })?;
            }
        }
        fs::write(out_json_path, &rendered)
            .map_err(|e| format!("failed writing {}: {e}", out_json_path.display()))?;
    }

    print!("{rendered}");
    if passed {
        Ok(())
    } else {
        Err("R5 composed NVMe KVM verification failed".to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vec_s(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn parse_noble_os_chv_defaults_and_qemu_elf_switch() {
        let chv = parse_noble_os_chv_args(&[], DEFAULT_DISK_PATH).expect("chv defaults");
        assert_eq!(chv.vmm, VmmTarget::CloudHypervisor);
        assert_eq!(chv.out_elf, PathBuf::from(DEFAULT_NOBLE_OS_CHV_ELF));
        assert!(!chv.no_net);
        assert!(!chv.no_disk);

        let qemu = parse_noble_os_chv_args(&vec_s(&["--vmm", "qemu-kvm", "--no-net"]), DEFAULT_DISK_PATH)
            .expect("qemu auto-out");
        assert_eq!(qemu.vmm, VmmTarget::Qemu);
        assert_eq!(qemu.out_elf, PathBuf::from(DEFAULT_NOBLE_OS_QEMU_ELF));
        assert!(qemu.no_net);

        let explicit = parse_noble_os_chv_args(
            &vec_s(&["--vmm=qemu", "--out=/tmp/custom.elf", "--no-disk", "--rebuild"]),
            DEFAULT_DISK_PATH,
        )
        .expect("explicit out");
        assert_eq!(explicit.out_elf, PathBuf::from("/tmp/custom.elf"));
        assert!(explicit.no_disk);
        assert!(explicit.rebuild);

        assert!(parse_noble_os_chv_args(&vec_s(&["--vmm", "bhyve"]), DEFAULT_DISK_PATH).is_err());
        assert!(parse_noble_os_chv_args(&vec_s(&["--unknown"]), DEFAULT_DISK_PATH).is_err());
    }

    #[test]
    fn build_noble_os_vmm_args_handles_net_and_disk() {
        let opts = parse_noble_os_chv_args(&vec_s(&["--disk=/tmp/d.img"]), DEFAULT_DISK_PATH)
            .expect("parse");
        let spec_tap = build_noble_os_vmm_args(&opts, "tap0", true, "52:54:00:12:34:56", "2323", "6379");
        assert!(spec_tap.args.iter().any(|a| a.contains("tap=tap0,mac=52:54:00:12:34:56")));
        assert!(spec_tap.args.iter().any(|a| a == "path=/tmp/d.img,image_type=raw"));

        let spec_no_tap = build_noble_os_vmm_args(&opts, "tap0", false, "52:54:00:12:34:56", "2323", "6379");
        assert!(!spec_no_tap.args.iter().any(|a| a == "--net"));

        let qemu_opts = parse_noble_os_chv_args(&vec_s(&["--vmm", "qemu", "--no-disk"]), DEFAULT_DISK_PATH)
            .expect("parse qemu");
        let spec_q = build_noble_os_vmm_args(&qemu_opts, "tap0", false, "52:54:00:12:34:56", "2323", "6379");
        assert!(spec_q.args.iter().any(|a| a.contains("hostfwd=tcp:127.0.0.1:2323-:2323")));
        assert!(!spec_q.args.iter().any(|a| a == "-drive"));
    }

    #[test]
    fn parse_pure_noble_os_and_r5_args() {
        let pure = parse_pure_noble_os_chv_args(&vec_s(&["--vmm=chv", "--out", "/tmp/p.elf", "--rebuild"]))
            .expect("pure");
        assert_eq!(pure.vmm, VmmTarget::CloudHypervisor);
        assert_eq!(pure.out_elf, PathBuf::from("/tmp/p.elf"));
        assert!(pure.rebuild);

        let r5 = parse_r5_nvme_kvm_args(&vec_s(&[
            "--profile",
            "r5-hw-authorized-nvme-submit",
            "--elf=/tmp/e.elf",
            "--noble-pcc-bin",
            "/bin/true",
            "--replay-admission",
            "--timeout=45",
        ]))
        .expect("r5");
        assert_eq!(r5.profile, R5Profile::AuthorizedNvmeSubmit);
        assert!(r5.replay_admission);
        assert!(r5.verify_tamper_control);
        assert_eq!(r5.timeout_secs, 45);
        assert!(parse_r5_nvme_kvm_args(&vec_s(&["--timeout", "0"])).is_err());
        assert!(parse_r5_nvme_kvm_args(&vec_s(&["--profile", "bogus"])).is_err());
    }

    #[test]
    fn doorbell_matcher_respects_word_boundaries() {
        assert!(line_matches_doorbell(
            "123@456 pci_nvme_mmio_doorbell_sq sqid 1 new_tail 1",
            "pci_nvme_mmio_doorbell_sq",
            "sqid",
            "1"
        ));
        assert!(!line_matches_doorbell(
            "123@456 pci_nvme_mmio_doorbell_sq sqid 10 new_tail 1",
            "pci_nvme_mmio_doorbell_sq",
            "sqid",
            "1"
        ));
        assert!(!line_matches_doorbell(
            "123@456 pci_nvme_mmio_doorbell_sq sqid 0 new_tail 1",
            "pci_nvme_mmio_doorbell_sq",
            "sqid",
            "1"
        ));
        assert!(line_matches_doorbell(
            "pci_nvme_mmio_doorbell_cq   cqid   1",
            "pci_nvme_mmio_doorbell_cq",
            "cqid",
            "1"
        ));
    }

    #[test]
    fn v2_release_receipt_digest_and_admission_validation() {
        let elf_b3 = "a".repeat(64);
        let range_b3 = "b".repeat(64);
        let img_digest = "c".repeat(64);

        let mut rec_obj = Map::new();
        rec_obj.insert("schema".into(), json!(RELEASE_RECEIPT_SCHEMA));
        rec_obj.insert("subject_kind".into(), json!("composed_nvme_auth_e2e"));
        rec_obj.insert("trust_model".into(), json!(RELEASE_TRUST_MODEL));
        rec_obj.insert("artifact_blake3".into(), json!(range_b3));
        rec_obj.insert("claim_id".into(), json!("claim-1"));
        rec_obj.insert("source_closure_blake3".into(), json!("d".repeat(64)));
        rec_obj.insert("base_closure_blake3".into(), json!("e".repeat(64)));
        rec_obj.insert("export_blake3".into(), json!("f".repeat(64)));
        rec_obj.insert("lean_binary_sha256".into(), json!("1".repeat(64)));
        rec_obj.insert("libleanshared_sha256".into(), json!("2".repeat(64)));
        rec_obj.insert("leanexport_sha256".into(), json!("3".repeat(64)));
        rec_obj.insert("nanoda_sha256".into(), json!("4".repeat(64)));
        rec_obj.insert("con_ron_sha256".into(), json!("5".repeat(64)));
        rec_obj.insert("leanchecker_paranoid_sha256".into(), json!("6".repeat(64)));
        rec_obj.insert("nanoda_stack_size_bytes".into(), json!(NANODA_STACK_SIZE_BYTES));
        rec_obj.insert("con_ron_declarations_checked".into(), json!(42));
        rec_obj.insert("axioms".into(), json!(["propext", "Quot.sound"]));

        let digest = recompute_v2_release_receipt_blake3(&rec_obj).expect("recompute");
        rec_obj.insert("receipt_blake3".into(), json!(digest));

        let valid = json!({
            "passed": true,
            "admitted": true,
            "live_replayed": true,
            "authority_mode": "live-replayed-admitted-os-image",
            "profile": "r5-hw-composed-authorized-nvme",
            "image_blake3": elf_b3,
            "dossier_blake3": PINNED_DOSSIER_BLAKE3,
            "dossier_approval_blake3": PINNED_APPROVAL_BLAKE3,
            "admitted_os_image_digest": img_digest,
            "entries": [{
                "composition_theorem": "NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified",
                "live_replayed": true,
                "range_blake3": range_b3,
                "release_receipt_blake3": digest,
            }],
            "release_receipt": Value::Object(rec_obj),
        });

        let got = validate_admission_json(&valid, &elf_b3, R5Profile::ComposedAuthorizedNvme)
            .expect("valid admission");
        assert_eq!(got, img_digest);

        // Unpermitted axiom must fail closed even if digest matches
        let mut bad_axiom = valid.clone();
        bad_axiom["release_receipt"]["axioms"] = json!(["propext", "Lean.ofReduceBool"]);
        let bad_rec = bad_axiom["release_receipt"].as_object().expect("obj").clone();
        let bad_digest = recompute_v2_release_receipt_blake3(&bad_rec).expect("recompute");
        bad_axiom["release_receipt"]["receipt_blake3"] = json!(bad_digest);
        bad_axiom["entries"][0]["release_receipt_blake3"] = json!(bad_digest);
        assert!(validate_admission_json(&bad_axiom, &elf_b3, R5Profile::ComposedAuthorizedNvme).is_err());

        // Wrong nanoda stack size must fail closed
        let mut bad_stack = valid.clone();
        bad_stack["release_receipt"]["nanoda_stack_size_bytes"] = json!(16_777_216u64);
        let bad_rec2 = bad_stack["release_receipt"].as_object().expect("obj").clone();
        let bad_digest2 = recompute_v2_release_receipt_blake3(&bad_rec2).expect("recompute");
        bad_stack["release_receipt"]["receipt_blake3"] = json!(bad_digest2);
        bad_stack["entries"][0]["release_receipt_blake3"] = json!(bad_digest2);
        assert!(validate_admission_json(&bad_stack, &elf_b3, R5Profile::ComposedAuthorizedNvme).is_err());

        // Non-live-replayed admission or wrong image_blake3 must fail closed
        let mut non_live = valid.clone();
        non_live["live_replayed"] = json!(false);
        assert!(validate_admission_json(&non_live, &elf_b3, R5Profile::ComposedAuthorizedNvme).is_err());
        assert!(validate_admission_json(&valid, &"0".repeat(64), R5Profile::ComposedAuthorizedNvme).is_err());

        // Parametric submit profile succeeds with matching subject_kind & theorem
        let mut param = valid.clone();
        param["profile"] = json!("r5-hw-authorized-nvme-submit");
        param["entries"][0]["composition_theorem"] = json!("consumer_parametric_e2e_certified");
        param["release_receipt"]["subject_kind"] = json!("composed_nvme_auth_parametric");
        let p_rec = param["release_receipt"].as_object().expect("obj").clone();
        let p_dig = recompute_v2_release_receipt_blake3(&p_rec).expect("recompute");
        param["release_receipt"]["receipt_blake3"] = json!(p_dig);
        param["entries"][0]["release_receipt_blake3"] = json!(p_dig);
        let got_p = validate_admission_json(&param, &elf_b3, R5Profile::AuthorizedNvmeSubmit)
            .expect("valid parametric admission");
        assert_eq!(got_p, img_digest);
    }

    #[test]
    fn sparse_disk_creation_and_r5_fail_closed_validation() {
        let tmp = util::TempDirGuard::new("xtask-os-vmm-test").expect("tmp");
        let disk = tmp.path().join("nested/disk.img");
        ensure_sparse_disk_image(&disk.to_string_lossy()).expect("create sparse disk");
        assert_eq!(fs::metadata(&disk).expect("meta").len(), DISK_SIZE_BYTES);
        // Existing regular file succeeds without truncating
        ensure_sparse_disk_image(&disk.to_string_lossy()).expect("existing disk");
        // Empty path and directory fail closed
        assert!(ensure_sparse_disk_image("").is_err());
        assert!(ensure_sparse_disk_image(&tmp.path().to_string_lossy()).is_err());

        // Fail-closed R5 validation without launching any VM
        assert!(run_test_r5_composed_nvme_kvm(&[]).is_err());
        let dummy_elf = tmp.path().join("dummy.elf");
        fs::write(&dummy_elf, b"\x7fELF").expect("write dummy");
        assert!(run_test_r5_composed_nvme_kvm(&vec_s(&[
            "--elf",
            &dummy_elf.to_string_lossy(),
            "--replay-admission",
        ]))
        .is_err());
    }
}
