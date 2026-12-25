#![forbid(unsafe_code)]
//! End-to-End Capability Trampoline + Pure `.nssa` Shell Kernel Confinement Suite
//! (Ouroboros Phase 2 Track 4).
//!
//! Parses and lowers `kernels/os/noble_cap_shell_step.nssa` via `noble-lower`
//! (`compile-store-world-superopt` + `compile-store-world-regalloc`, backed by `noble_ssa`),
//! executes the REAL compiled native x86-64 ELF64 `.so` binaries in lockstep through
//! `noble_execd::cap_trampoline::run_cap_trampoline_step` against an in-memory `CapabilityHost`,
//! and verifies all positive capability dispatches plus adversarial confinement controls.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_execd::cap_trampoline::{
    run_cap_trampoline_step, CapEffectOp, CapGrantTable, CapStepOutcome, CapabilityHost,
    GrantedCapHandle, ShellStepKernel, CAP_OP_ALL_BITS, CAP_OP_READ_BIT, CAP_OP_SEAL_STAGE1_BIT,
    CAP_OP_STAT_BIT, CAP_OP_WRITE_OUT_BIT, E_CAP_INVALID_GRANT, E_CAP_MALFORMED_EFFECT,
    E_CAP_PERMISSION_DENIED, E_CAP_UNKNOWN_EFFECT_OP, KERNEL_OP_STEP, SHELL_CTX_BYTES,
    SHELL_IO_BYTES,
};
use noble_execd::error::Failure;

static TEMP_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

const VERB_STORE_READ: u8 = 1;
const VERB_STORE_STATUS: u8 = 2;
const VERB_STAGE1_DISPATCH: u8 = 3;
const VERB_EMIT_REPORT: u8 = 4;

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        let seq = TEMP_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("{prefix}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn resolve_cc() -> String {
    for key in ["NOBLE_CLANG", "NOBLE_HOST_CC", "CC"] {
        if let Ok(val) = std::env::var(key) {
            if !val.is_empty()
                && (Path::new(&val).is_file()
                    || Command::new(&val).arg("--version").output().is_ok())
            {
                return val;
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn run_noble_lower(root: &Path, args: &[&str]) -> std::process::Output {
    if let Ok(target_dir) = std::env::var("CARGO_TARGET_DIR") {
        let prebuilt = PathBuf::from(target_dir).join("debug/noble-lower");
        if prebuilt.is_file() {
            return Command::new(prebuilt)
                .args(args)
                .output()
                .expect("run prebuilt noble-lower");
        }
    }
    let root_prebuilt = root.join("target/debug/noble-lower");
    if root_prebuilt.is_file() {
        return Command::new(root_prebuilt)
            .args(args)
            .output()
            .expect("run workspace noble-lower");
    }
    let mut cmd = Command::new("cargo");
    cmd.arg("--offline")
        .arg("run")
        .arg("--manifest-path")
        .arg(root.join("Cargo.toml"))
        .args(["-p", "noble-lower", "--bin", "noble-lower", "--"])
        .args(args);
    cmd.output().expect("cargo run noble-lower")
}

struct CompiledShellKernel {
    ssa_blake3: String,
    superopt_text_bytes: usize,
    regalloc_text_bytes: usize,
    superopt_elf: PathBuf,
    regalloc_elf: PathBuf,
}

fn compile_cap_shell_kernel(root: &Path, out_dir: &Path) -> CompiledShellKernel {
    let nssa_path = root.join("kernels/os/noble_cap_shell_step.nssa");
    assert!(
        nssa_path.is_file(),
        "missing kernel: {}",
        nssa_path.display()
    );

    let super_bin = out_dir.join("noble_cap_shell_step_superopt.bin");
    let super_elf = out_dir.join("noble_cap_shell_step_superopt.so");
    let reg_bin = out_dir.join("noble_cap_shell_step_regalloc.bin");
    let reg_elf = out_dir.join("noble_cap_shell_step_regalloc.so");

    let nssa_s = nssa_path.to_str().expect("utf8 nssa path");
    let super_bin_s = super_bin.to_str().expect("utf8 super bin");
    let super_elf_s = super_elf.to_str().expect("utf8 super elf");
    let reg_bin_s = reg_bin.to_str().expect("utf8 reg bin");
    let reg_elf_s = reg_elf.to_str().expect("utf8 reg elf");

    let out_super = run_noble_lower(
        root,
        &[
            "compile-store-world-superopt",
            "--ssa",
            nssa_s,
            "--out-bin",
            super_bin_s,
            "--out-elf",
            super_elf_s,
        ],
    );
    assert!(
        out_super.status.success(),
        "noble-lower compile-store-world-superopt failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out_super.stdout),
        String::from_utf8_lossy(&out_super.stderr)
    );
    let super_json: serde_json::Value =
        serde_json::from_slice(&out_super.stdout).expect("parse superopt json");
    assert_eq!(super_json["fn_name"].as_str(), Some("noble_cap_shell_step"));
    let ssa_blake3 = super_json["ssa_blake3"]
        .as_str()
        .expect("ssa_blake3")
        .to_string();
    assert_eq!(ssa_blake3.len(), 64, "canonical BLAKE3 hex length");
    let superopt_text_bytes =
        usize::try_from(super_json["text_bytes"].as_u64().expect("text_bytes")).expect("usize");
    assert!(superopt_text_bytes > 0);
    assert_eq!(
        fs::read(&super_bin).expect("read super.bin").len(),
        superopt_text_bytes
    );
    assert_eq!(
        &fs::read(&super_elf).expect("read super.so")[0..4],
        b"\x7fELF"
    );

    let out_reg = run_noble_lower(
        root,
        &[
            "compile-store-world-regalloc",
            "--ssa",
            nssa_s,
            "--out-bin",
            reg_bin_s,
            "--out-elf",
            reg_elf_s,
        ],
    );
    assert!(
        out_reg.status.success(),
        "noble-lower compile-store-world-regalloc failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out_reg.stdout),
        String::from_utf8_lossy(&out_reg.stderr)
    );
    let reg_json: serde_json::Value =
        serde_json::from_slice(&out_reg.stdout).expect("parse regalloc json");
    assert_eq!(
        reg_json["ssa_blake3"].as_str(),
        Some(ssa_blake3.as_str()),
        "superopt and regalloc must hash identical alpha-normalized ssa_blake3"
    );
    let regalloc_text_bytes = usize::try_from(
        reg_json["regalloc_text_len"]
            .as_u64()
            .expect("regalloc_text_len"),
    )
    .expect("usize");
    assert!(regalloc_text_bytes > 0);
    assert_eq!(
        fs::read(&reg_bin).expect("read reg.bin").len(),
        regalloc_text_bytes
    );
    assert_eq!(&fs::read(&reg_elf).expect("read reg.so")[0..4], b"\x7fELF");

    CompiledShellKernel {
        ssa_blake3,
        superopt_text_bytes,
        regalloc_text_bytes,
        superopt_elf: super_elf,
        regalloc_elf: reg_elf,
    }
}

/// Persistent lockstep x86-64 native `.nssa` runner backed by standard `dlopen`/`dlsym`
/// (zero `unsafe` in Rust, zero raw memory-protection calls).
struct NativeX86NssaShellKernel {
    child: Child,
    stdin: ChildStdin,
    stdout: ChildStdout,
}

impl NativeX86NssaShellKernel {
    fn spawn(compiled: &CompiledShellKernel, work_dir: &Path) -> Self {
        let runner_c = work_dir.join("dlopen_shell_step_runner.c");
        let runner_bin = work_dir.join("dlopen_shell_step_runner");
        let c_src = r#"
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef int64_t (*shell_step_fn)(uint8_t*, uint8_t*, int64_t, int64_t);

int main(int argc, char** argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: runner <superopt.so> <regalloc.so>\n");
        return 2;
    }
    void* h_sup = dlopen(argv[1], RTLD_NOW);
    if (!h_sup) { fprintf(stderr, "dlopen superopt: %s\n", dlerror()); return 3; }
    void* h_reg = dlopen(argv[2], RTLD_NOW);
    if (!h_reg) { fprintf(stderr, "dlopen regalloc: %s\n", dlerror()); return 4; }
    shell_step_fn fn_sup = (shell_step_fn)dlsym(h_sup, "noble_cap_shell_step");
    shell_step_fn fn_reg = (shell_step_fn)dlsym(h_reg, "noble_cap_shell_step");
    if (!fn_sup || !fn_reg) {
        fprintf(stderr, "dlsym noble_cap_shell_step failed\n");
        return 5;
    }

    uint8_t req[1040];
    while (fread(req, 1, sizeof(req), stdin) == sizeof(req)) {
        uint8_t ctx_sup[512], ctx_reg[512];
        uint8_t io_sup[512], io_reg[512];
        int64_t op = 0, in_len = 0;
        memcpy(ctx_sup, req, 512);
        memcpy(ctx_reg, req, 512);
        memcpy(io_sup, req + 512, 512);
        memcpy(io_reg, req + 512, 512);
        memcpy(&op, req + 1024, 8);
        memcpy(&in_len, req + 1032, 8);

        int64_t rc_sup = fn_sup(ctx_sup, io_sup, op, in_len);
        int64_t rc_reg = fn_reg(ctx_reg, io_reg, op, in_len);

        if (memcmp(io_sup, req + 512, 512) != 0 || memcmp(io_reg, req + 512, 512) != 0) {
            fprintf(stderr, "kernel mutated read-only %%io buffer\n");
            return 6;
        }
        if (rc_sup != rc_reg || memcmp(ctx_sup, ctx_reg, 512) != 0) {
            fprintf(stderr, "superopt vs regalloc parity mismatch: rc %lld vs %lld\n",
                    (long long)rc_sup, (long long)rc_reg);
            return 7;
        }
        uint8_t resp[520];
        memcpy(resp, &rc_sup, 8);
        memcpy(resp + 8, ctx_sup, 512);
        if (fwrite(resp, 1, sizeof(resp), stdout) != sizeof(resp)) {
            return 8;
        }
        fflush(stdout);
    }

    dlclose(h_reg);
    dlclose(h_sup);
    return 0;
}
"#;
        fs::write(&runner_c, c_src).expect("write runner C source");
        let cc = resolve_cc();
        let compile = Command::new(&cc)
            .args(["-O2", "-Wall", "-Wextra"])
            .arg(&runner_c)
            .args(["-ldl", "-o"])
            .arg(&runner_bin)
            .output()
            .expect("compile dlopen runner");
        assert!(
            compile.status.success(),
            "C runner compilation failed:\nstderr: {}",
            String::from_utf8_lossy(&compile.stderr)
        );

        let mut child = Command::new(&runner_bin)
            .arg(&compiled.superopt_elf)
            .arg(&compiled.regalloc_elf)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("spawn native x86-64 shell step runner");
        let stdin = child.stdin.take().expect("child stdin");
        let stdout = child.stdout.take().expect("child stdout");
        Self {
            child,
            stdin,
            stdout,
        }
    }
}

impl ShellStepKernel for NativeX86NssaShellKernel {
    fn step(
        &mut self,
        ctx: &mut [u8; SHELL_CTX_BYTES],
        io: &[u8; SHELL_IO_BYTES],
        op: i64,
        in_len: i64,
    ) -> i64 {
        let mut req = [0u8; 1040];
        req[0..512].copy_from_slice(ctx);
        req[512..1024].copy_from_slice(io);
        req[1024..1032].copy_from_slice(&op.to_le_bytes());
        req[1032..1040].copy_from_slice(&in_len.to_le_bytes());
        self.stdin
            .write_all(&req)
            .expect("write native step request");
        self.stdin.flush().expect("flush native step request");

        let mut resp = [0u8; 520];
        self.stdout
            .read_exact(&mut resp)
            .expect("read native step response");
        let rc = i64::from_le_bytes(resp[0..8].try_into().expect("rc bytes"));
        ctx.copy_from_slice(&resp[8..520]);
        rc
    }
}

impl Drop for NativeX86NssaShellKernel {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// In-memory capability host recording every authorized host call.
struct InMemoryCapHost {
    store: BTreeMap<Vec<u8>, Vec<u8>>,
    reports: Vec<(u16, Vec<u8>)>,
    sealed: Vec<(u16, Vec<u8>)>,
    call_count: usize,
}

impl InMemoryCapHost {
    fn new() -> Self {
        let mut store = BTreeMap::new();
        store.insert(
            b"store/manifest.json".to_vec(),
            b"{\"tier\":\"T1_NATIVE_BYTES\"}".to_vec(),
        );
        store.insert(
            b"pkgs/stage1.npkg".to_vec(),
            b"NPKG-STAGE1-PAYLOAD".to_vec(),
        );
        Self {
            store,
            reports: Vec::new(),
            sealed: Vec::new(),
            call_count: 0,
        }
    }
}

impl CapabilityHost for InMemoryCapHost {
    fn cap_read(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<Vec<u8>, Failure> {
        assert!(cap.permits(CapEffectOp::CapRead));
        self.call_count += 1;
        self.store
            .get(key)
            .cloned()
            .ok_or_else(|| Failure::new("E_HOST_NOT_FOUND", "key not found"))
    }

    fn cap_write_out(&mut self, cap: &GrantedCapHandle, payload: &[u8]) -> Result<usize, Failure> {
        assert!(cap.permits(CapEffectOp::CapWriteOut));
        self.call_count += 1;
        self.reports.push((cap.slot(), payload.to_vec()));
        Ok(payload.len())
    }

    fn cap_stat(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<u64, Failure> {
        assert!(cap.permits(CapEffectOp::CapStat));
        self.call_count += 1;
        let val = self
            .store
            .get(key)
            .ok_or_else(|| Failure::new("E_HOST_NOT_FOUND", "key not found"))?;
        Ok(u64::try_from(val.len()).expect("len u64"))
    }

    fn cap_seal_stage1(&mut self, cap: &GrantedCapHandle, key: &[u8]) -> Result<[u8; 32], Failure> {
        assert!(cap.permits(CapEffectOp::CapSealStage1));
        self.call_count += 1;
        self.sealed.push((cap.slot(), key.to_vec()));
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"noble-stage1-seal/v1");
        hasher.update(&cap.slot().to_le_bytes());
        hasher.update(key);
        Ok(*hasher.finalize().as_bytes())
    }
}

fn encode_frame(verb: u8, cap_slot: u16, path: &[u8]) -> ([u8; SHELL_IO_BYTES], i64) {
    let mut io = [0u8; SHELL_IO_BYTES];
    io[0] = verb;
    io[1..3].copy_from_slice(&cap_slot.to_le_bytes());
    io[3] = u8::try_from(path.len()).expect("path len fits u8");
    io[4..4 + path.len()].copy_from_slice(path);
    (io, i64::try_from(4 + path.len()).expect("frame len i64"))
}

struct SpoofedEffectKernel {
    rc: i64,
    raw_effect_op: u64,
    raw_slot: u64,
    raw_arg_len: u64,
    arg_bytes: Vec<u8>,
}

impl ShellStepKernel for SpoofedEffectKernel {
    fn step(
        &mut self,
        ctx: &mut [u8; SHELL_CTX_BYTES],
        _io: &[u8; SHELL_IO_BYTES],
        _op: i64,
        _in_len: i64,
    ) -> i64 {
        ctx.fill(0);
        ctx[0..8].copy_from_slice(&self.raw_effect_op.to_le_bytes());
        ctx[8..16].copy_from_slice(&self.raw_slot.to_le_bytes());
        ctx[16..24].copy_from_slice(&self.raw_arg_len.to_le_bytes());
        let copy_len = self.arg_bytes.len().min(64);
        ctx[24..24 + copy_len].copy_from_slice(&self.arg_bytes[..copy_len]);
        self.rc
    }
}

#[test]
fn cap_trampoline_runs_compiled_nssa_shell_positive_cases() {
    let tmp = TempDirGuard::new("noble-cap-trampoline-pos");
    let compiled = compile_cap_shell_kernel(&repo_root(), tmp.path());
    assert!(!compiled.ssa_blake3.is_empty());
    assert!(compiled.superopt_text_bytes > 0);
    assert!(compiled.regalloc_text_bytes > 0);

    let mut kernel = NativeX86NssaShellKernel::spawn(&compiled, tmp.path());
    let mut host = InMemoryCapHost::new();
    let mut grants = CapGrantTable::empty();
    grants.grant(1, CAP_OP_READ_BIT).expect("grant read slot 1");
    grants
        .grant(2, CAP_OP_STAT_BIT)
        .expect("grant status slot 2");
    grants
        .grant(0x0105, CAP_OP_SEAL_STAGE1_BIT)
        .expect("grant stage1 slot 0x0105");
    grants
        .grant(4, CAP_OP_WRITE_OUT_BIT)
        .expect("grant report slot 4");
    assert_eq!(grants.len(), 4);
    assert!(!grants.is_empty());

    // 1. StoreRead -> CapRead
    let mut ctx = [0xAAu8; SHELL_CTX_BYTES];
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"store/manifest.json");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("StoreRead succeeds");
    assert_eq!(
        out,
        CapStepOutcome::Read {
            slot: 1,
            data: b"{\"tier\":\"T1_NATIVE_BYTES\"}".to_vec(),
        }
    );
    // Verify tail padding [24+len..88) is deterministically zeroed.
    assert!(ctx[24 + b"store/manifest.json".len()..88]
        .iter()
        .all(|&b| b == 0));

    // 2. StoreStatus -> CapStat
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STORE_STATUS, 2, b"pkgs/stage1.npkg");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("StoreStatus succeeds");
    assert_eq!(
        out,
        CapStepOutcome::Stat {
            slot: 2,
            byte_len: 19,
        }
    );

    // 3. Stage1Dispatch -> CapSealStage1 (with 16-bit LE slot 0x0105)
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STAGE1_DISPATCH, 0x0105, b"pkgs/stage1.npkg");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("Stage1Dispatch succeeds");
    let mut expected_hasher = blake3::Hasher::new();
    expected_hasher.update(b"noble-stage1-seal/v1");
    expected_hasher.update(&0x0105u16.to_le_bytes());
    expected_hasher.update(b"pkgs/stage1.npkg");
    assert_eq!(
        out,
        CapStepOutcome::SealedStage1 {
            slot: 0x0105,
            digest: *expected_hasher.finalize().as_bytes(),
        }
    );
    assert_eq!(host.sealed, vec![(0x0105, b"pkgs/stage1.npkg".to_vec())]);

    // 4. EmitReport -> CapWriteOut (including max 64-byte sanitized payload)
    ctx.fill(0xAA);
    let max_payload = [b'R'; 64];
    let (io, in_len) = encode_frame(VERB_EMIT_REPORT, 4, &max_payload);
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("EmitReport succeeds");
    assert_eq!(
        out,
        CapStepOutcome::WroteOut {
            slot: 4,
            bytes_written: 64,
        }
    );
    assert_eq!(host.reports, vec![(4, max_payload.to_vec())]);

    // 5. Empty path (path_len == 0) on EmitReport succeeds cleanly.
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_EMIT_REPORT, 4, b"");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("empty report succeeds");
    assert_eq!(
        out,
        CapStepOutcome::WroteOut {
            slot: 4,
            bytes_written: 0,
        }
    );
    assert_eq!(host.call_count, 5);
}

#[test]
fn cap_trampoline_rejects_adversarial_nssa_inputs_and_spoofed_effects() {
    let tmp = TempDirGuard::new("noble-cap-trampoline-adv");
    let compiled = compile_cap_shell_kernel(&repo_root(), tmp.path());
    let mut kernel = NativeX86NssaShellKernel::spawn(&compiled, tmp.path());
    let mut host = InMemoryCapHost::new();

    let mut grants = CapGrantTable::empty();
    grants
        .grant(1, CAP_OP_ALL_BITS)
        .expect("grant all ops on slot 1");
    grants
        .grant(2, CAP_OP_READ_BIT)
        .expect("grant read-only on slot 2");

    // 1. Path traversal `../etc/passwd` -> -3, DenyForbidden, zeroed key bytes, 0 host calls
    let mut ctx = [0xAAu8; SHELL_CTX_BYTES];
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"../etc/passwd");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("kernel denies path traversal");
    assert_eq!(
        out,
        CapStepOutcome::Denied {
            kernel_rc: -3,
            effect_op: CapEffectOp::DenyForbidden,
        }
    );
    assert!(ctx[24..88].iter().all(|&b| b == 0));

    // 2. Mid-path traversal `a/b/../c` -> -3, DenyForbidden
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"a/b/../c");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("kernel denies nested traversal");
    assert_eq!(
        out,
        CapStepOutcome::Denied {
            kernel_rc: -3,
            effect_op: CapEffectOp::DenyForbidden,
        }
    );
    assert!(ctx[24..88].iter().all(|&b| b == 0));

    // 3. Absolute path `/etc/shadow` -> -3, DenyForbidden
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"/etc/shadow");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("kernel denies absolute path");
    assert_eq!(
        out,
        CapStepOutcome::Denied {
            kernel_rc: -3,
            effect_op: CapEffectOp::DenyForbidden,
        }
    );
    assert!(ctx[24..88].iter().all(|&b| b == 0));

    // 4. NUL injection `ok\0hidden` -> -3, DenyForbidden
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"ok\0hidden");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("kernel denies NUL injection");
    assert_eq!(
        out,
        CapStepOutcome::Denied {
            kernel_rc: -3,
            effect_op: CapEffectOp::DenyForbidden,
        }
    );
    assert!(ctx[24..88].iter().all(|&b| b == 0));

    // 5. Backslash injection `dir\file` -> -3, DenyForbidden
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"dir\\file");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("kernel denies backslash");
    assert_eq!(
        out,
        CapStepOutcome::Denied {
            kernel_rc: -3,
            effect_op: CapEffectOp::DenyForbidden,
        }
    );
    assert!(ctx[24..88].iter().all(|&b| b == 0));

    // 5b. Non-ASCII byte `key\x80val` -> -3, DenyForbidden
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"key\x80val");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("kernel denies non-ASCII byte");
    assert_eq!(
        out,
        CapStepOutcome::Denied {
            kernel_rc: -3,
            effect_op: CapEffectOp::DenyForbidden,
        }
    );
    assert!(ctx[24..88].iter().all(|&b| b == 0));

    // 6. Unknown verb `99` -> -2, DenyForbidden
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(99, 1, b"store/manifest.json");
    let out = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect("kernel denies unknown verb");
    assert_eq!(
        out,
        CapStepOutcome::Denied {
            kernel_rc: -2,
            effect_op: CapEffectOp::DenyForbidden,
        }
    );
    assert!(ctx[24..88].iter().all(|&b| b == 0));

    // 7. Bad lengths: truncated (< 4), oversized path_len (65), mismatched trailing bytes -> -1
    for (io, bad_len) in [
        ([VERB_STORE_READ; SHELL_IO_BYTES], 3i64),
        (
            {
                let mut b = [0u8; SHELL_IO_BYTES];
                b[0] = VERB_STORE_READ;
                b[1] = 1;
                b[3] = 65;
                b
            },
            69i64,
        ),
        (encode_frame(VERB_STORE_READ, 1, b"ok").0, 10i64),
        ([0u8; SHELL_IO_BYTES], -1i64),
    ] {
        ctx.fill(0xAA);
        let out = run_cap_trampoline_step(
            &mut kernel,
            &mut host,
            &grants,
            &mut ctx,
            &io,
            KERNEL_OP_STEP,
            bad_len,
        )
        .expect("kernel denies bad len");
        assert_eq!(
            out,
            CapStepOutcome::Denied {
                kernel_rc: -1,
                effect_op: CapEffectOp::DenyForbidden,
            }
        );
        assert!(ctx[24..88].iter().all(|&b| b == 0));
    }

    // 8. Bad %op != 1 -> -44, DenyForbidden
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STORE_READ, 1, b"store/manifest.json");
    let out = run_cap_trampoline_step(&mut kernel, &mut host, &grants, &mut ctx, &io, 7, in_len)
        .expect("kernel denies bad op");
    assert_eq!(
        out,
        CapStepOutcome::Denied {
            kernel_rc: -44,
            effect_op: CapEffectOp::DenyForbidden,
        }
    );
    assert!(ctx[24..88].iter().all(|&b| b == 0));

    // 9. Ungranted cap_slot (slot 99) -> E_CAP_PERMISSION_DENIED
    ctx.fill(0xAA);
    let (io, in_len) = encode_frame(VERB_STORE_READ, 99, b"store/manifest.json");
    let err = run_cap_trampoline_step(
        &mut kernel,
        &mut host,
        &grants,
        &mut ctx,
        &io,
        KERNEL_OP_STEP,
        in_len,
    )
    .expect_err("ungranted slot must fail closed");
    assert_eq!(err.code(), E_CAP_PERMISSION_DENIED);

    // 10. Insufficient ops_mask: slot 2 has READ only, requesting Stat/WriteOut/SealStage1 fails
    for verb in [VERB_STORE_STATUS, VERB_STAGE1_DISPATCH, VERB_EMIT_REPORT] {
        ctx.fill(0xAA);
        let (io, in_len) = encode_frame(verb, 2, b"pkgs/stage1.npkg");
        let err = run_cap_trampoline_step(
            &mut kernel,
            &mut host,
            &grants,
            &mut ctx,
            &io,
            KERNEL_OP_STEP,
            in_len,
        )
        .expect_err("insufficient ops_mask must fail closed");
        assert_eq!(err.code(), E_CAP_PERMISSION_DENIED);
    }

    // 11. Spoofed raw effect opcode `99` -> E_CAP_UNKNOWN_EFFECT_OP
    let mut spoof_op = SpoofedEffectKernel {
        rc: 0,
        raw_effect_op: 99,
        raw_slot: 1,
        raw_arg_len: 4,
        arg_bytes: b"test".to_vec(),
    };
    let err = run_cap_trampoline_step(
        &mut spoof_op,
        &mut host,
        &grants,
        &mut ctx,
        &[0u8; SHELL_IO_BYTES],
        KERNEL_OP_STEP,
        4,
    )
    .expect_err("spoofed opcode 99 must fail closed");
    assert_eq!(err.code(), E_CAP_UNKNOWN_EFFECT_OP);

    // 12. Malformed arg_len (65) / out-of-range slot (70000) / non-zero rc with CapRead
    for mut bad_k in [
        SpoofedEffectKernel {
            rc: 0,
            raw_effect_op: 1,
            raw_slot: 1,
            raw_arg_len: 65,
            arg_bytes: Vec::new(),
        },
        SpoofedEffectKernel {
            rc: 0,
            raw_effect_op: 1,
            raw_slot: 70_000,
            raw_arg_len: 4,
            arg_bytes: b"test".to_vec(),
        },
        SpoofedEffectKernel {
            rc: -5,
            raw_effect_op: 1,
            raw_slot: 1,
            raw_arg_len: 4,
            arg_bytes: b"test".to_vec(),
        },
    ] {
        let err = run_cap_trampoline_step(
            &mut bad_k,
            &mut host,
            &grants,
            &mut ctx,
            &[0u8; SHELL_IO_BYTES],
            KERNEL_OP_STEP,
            4,
        )
        .expect_err("malformed kernel output must fail closed");
        assert_eq!(err.code(), E_CAP_MALFORMED_EFFECT);
    }

    // 13. ExitOk (5) succeeds with zero host calls
    let mut exit_k = SpoofedEffectKernel {
        rc: 0,
        raw_effect_op: 5,
        raw_slot: 0,
        raw_arg_len: 0,
        arg_bytes: Vec::new(),
    };
    let out = run_cap_trampoline_step(
        &mut exit_k,
        &mut host,
        &grants,
        &mut ctx,
        &[0u8; SHELL_IO_BYTES],
        KERNEL_OP_STEP,
        4,
    )
    .expect("ExitOk succeeds");
    assert_eq!(out, CapStepOutcome::ExitOk);

    // 14. Grant table invalid masks, duplicate slots, and capacity overflow fail closed
    assert_eq!(grants.grant(10, 0).unwrap_err().code(), E_CAP_INVALID_GRANT);
    assert_eq!(
        grants.grant(10, 0x80).unwrap_err().code(),
        E_CAP_INVALID_GRANT
    );
    assert_eq!(
        grants.grant(1, CAP_OP_READ_BIT).unwrap_err().code(),
        E_CAP_INVALID_GRANT
    );
    let mut cap_table = CapGrantTable::empty();
    let max_grants = noble_execd::cap_trampoline::MAX_CAP_GRANTS as u16;
    for slot in 0u16..max_grants {
        cap_table
            .grant(slot, CAP_OP_READ_BIT)
            .expect("grant within capacity");
    }
    assert_eq!(
        cap_table
            .grant(max_grants, CAP_OP_READ_BIT)
            .unwrap_err()
            .code(),
        E_CAP_INVALID_GRANT
    );

    // ZERO host capabilities may ever have been invoked across ALL adversarial cases!
    assert_eq!(
        host.call_count, 0,
        "adversarial confinement cases must invoke ZERO host capabilities"
    );
}
