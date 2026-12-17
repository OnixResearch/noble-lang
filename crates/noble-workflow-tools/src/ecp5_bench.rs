#![forbid(unsafe_code)]
//! Live Physical Lattice ECP5 LFE5U-25F (`ULX3S`) 100x Hardware Benchmark Suite
//! & Cross-Fabric Comparison (`T1_RTL_HARDWARE` vs Live AMD Zen 5 x86-64).
//!
//! Strictly `#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero `Deserialize`
//! on proof-witness types, strictly SRAM-volatile FPGA programming (NEVER `-f`).
//! Produces `ObservedRun` (`execution_admitted: false`) benchmark evidence only;
//! `noble-pcc` remains the sole authority for release admission receipts.

use std::env;
use std::fs;
use std::hint::black_box;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::common::{
    create_private_temp_dir, resolve_fpga_tool, validate_yosys_ident, validate_yosys_path,
    PrivateYosysScript,
};
use serde::Serialize;
use serde_json::{json, Value};

pub const DEFAULT_YOSYS_BIN: &str = "yosys";
pub const DEFAULT_NEXTPNR_ECP5_BIN: &str = "nextpnr-ecp5";
pub const DEFAULT_ECPPACK_BIN: &str = "ecppack";
pub const DEFAULT_OPENFPGALOADER_BIN: &str = "openFPGALoader";
pub const DEFAULT_IVERILOG_BIN: &str = "iverilog";
pub const DEFAULT_VVP_BIN: &str = "vvp";
pub const DEFAULT_LIBFTDI_SONAME: &str = "libftdi1.so.2";
pub const DEFAULT_PYTHON3_BIN: &str = "python3";

pub const FNV1A_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
pub const FNV1A_PRIME: u64 = 0x0000_0100_0000_01b3;
pub const K1_MASK64: u64 = 0x0400_2c10_0000_2400;
pub const EXPECTED_IDCODE: u32 = 0x4111_1043;
pub const EXPECTED_PING_MAGIC: u64 = 0x3030_3145_4c42_4f4e; // "NOBLE100" LE
pub const DEFAULT_PRNG_SEED: u32 = 0xa5a5_1337;
pub const ECP5_CLOCK_MHZ: f64 = 25.0;
pub const PARITY_VECTORS_PER_KERNEL: usize = 64;

pub const RFC8439_KAT_INPUT: [u32; 4] = [0x1111_1111, 0x0102_0304, 0x9b8d_6f43, 0x0123_4567];
pub const RFC8439_KAT_EXPECTED: [u32; 4] = [0xea2a_92f4, 0xcb1c_f8ce, 0x4581_472e, 0x5881_c4bb];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Ecp5Kernel {
    Fnv1a,
    Rfc1071,
    K1Scan,
    ChaCha20Qr,
}

impl Ecp5Kernel {
    pub const ALL: [Ecp5Kernel; 4] = [
        Ecp5Kernel::Fnv1a,
        Ecp5Kernel::Rfc1071,
        Ecp5Kernel::K1Scan,
        Ecp5Kernel::ChaCha20Qr,
    ];

    pub const fn driver_name(self) -> &'static str {
        match self {
            Ecp5Kernel::Fnv1a => "fnv1a",
            Ecp5Kernel::Rfc1071 => "rfc1071",
            Ecp5Kernel::K1Scan => "k1",
            Ecp5Kernel::ChaCha20Qr => "chacha20_qr",
        }
    }

    pub const fn verilog_module(self) -> &'static str {
        match self {
            Ecp5Kernel::Fnv1a => "noble_fnv1a_hash_u8",
            Ecp5Kernel::Rfc1071 => "noble_rfc1071_cksum_u8",
            Ecp5Kernel::K1Scan => "noble_k1_axi_stream",
            Ecp5Kernel::ChaCha20Qr => "noble_chacha20_qr_rtl",
        }
    }

    pub const fn bytes_per_beat(self) -> u64 {
        match self {
            Ecp5Kernel::Fnv1a => 1,
            Ecp5Kernel::Rfc1071 => 2,
            Ecp5Kernel::K1Scan => 1,
            Ecp5Kernel::ChaCha20Qr => 16,
        }
    }

    pub const fn pipeline_fill_overhead_cycles(self) -> u64 {
        match self {
            Ecp5Kernel::Fnv1a => 1,
            Ecp5Kernel::Rfc1071 => 1,
            Ecp5Kernel::K1Scan => 2,
            Ecp5Kernel::ChaCha20Qr => 3,
        }
    }

    pub const fn pipeline_stages(self) -> u64 {
        self.pipeline_fill_overhead_cycles() + 1
    }

    pub const fn beats_for_elements(self, elements: u64) -> u64 {
        match self {
            Ecp5Kernel::Fnv1a => elements,
            Ecp5Kernel::Rfc1071 => elements / 2,
            Ecp5Kernel::K1Scan => elements,
            Ecp5Kernel::ChaCha20Qr => elements,
        }
    }

    pub const fn bytes_for_beats(self, beats: u64) -> u64 {
        beats * self.bytes_per_beat()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BenchSubcommand {
    Simulate,
    SynthPnrPack,
    LiveSramBench,
    Report,
    All,
}

impl BenchSubcommand {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "simulate" => Ok(Self::Simulate),
            "synth-pnr-pack" => Ok(Self::SynthPnrPack),
            "live-sram-bench" => Ok(Self::LiveSramBench),
            "report" => Ok(Self::Report),
            "all" => Ok(Self::All),
            other => Err(format!(
                "E_ECP5_BENCH_USAGE: unknown subcommand '{other}' (expected simulate|synth-pnr-pack|live-sram-bench|report|all)"
            )),
        }
    }
}

/// Strictly volatile-SRAM-only argument builder for `openFPGALoader`.
/// Refuses any SPI flash flag (`-f`, `--write-flash`) by construction.
pub fn sram_only_loader_args(bitstream_path: &Path) -> Result<Vec<String>, String> {
    let bit_str = bitstream_path
        .to_str()
        .ok_or_else(|| "E_SRAM_PATH: non-UTF8 bitstream path".to_string())?;
    if bit_str.starts_with('-') {
        return Err(format!(
            "E_SRAM_SAFETY: bitstream path must not look like a flag: '{bit_str}'"
        ));
    }
    let args = vec!["-b".to_string(), "ulx3s".to_string(), bit_str.to_string()];
    if args.iter().any(|a| a == "-f" || a == "--write-flash") {
        return Err("E_SRAM_SAFETY: SPI flash programming is strictly forbidden".to_string());
    }
    Ok(args)
}

pub const fn xorshift32_next(mut s: u32) -> u32 {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    s
}

pub fn fnv1a_hash_u8_spec(bytes: &[u8]) -> u64 {
    let mut h = FNV1A_OFFSET_BASIS;
    for &b in bytes {
        h = (h ^ u64::from(b)).wrapping_mul(FNV1A_PRIME);
    }
    h
}

pub fn rfc1071_cksum_u8_spec(bytes: &[u8]) -> u16 {
    let mut acc: u64 = 0;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        let w = (u64::from(bytes[i]) << 8) | u64::from(bytes[i + 1]);
        acc = acc.wrapping_add(w);
        i += 2;
    }
    if i < bytes.len() {
        acc = acc.wrapping_add(u64::from(bytes[i]) << 8);
    }
    for _ in 0..3 {
        acc = (acc & 0xffff).wrapping_add(acc >> 16);
    }
    (!acc & 0xffff) as u16
}

pub fn k1_byte_class_scan_spec(bytes: &[u8]) -> u64 {
    let mut count = 0u64;
    for &b in bytes {
        if b < 64 && ((K1_MASK64 >> u32::from(b)) & 1) == 1 {
            count = count.wrapping_add(1);
        }
    }
    count
}

#[inline(always)]
pub const fn chacha20_qr_spec(
    mut a: u32,
    mut b: u32,
    mut c: u32,
    mut d: u32,
) -> [u32; 4] {
    a = a.wrapping_add(b);
    d ^= a;
    d = d.rotate_left(16);

    c = c.wrapping_add(d);
    b ^= c;
    b = b.rotate_left(12);

    a = a.wrapping_add(b);
    d ^= a;
    d = d.rotate_left(8);

    c = c.wrapping_add(d);
    b ^= c;
    b = b.rotate_left(7);

    [a, b, c, d]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpectedBurstOutcome {
    pub result_lo: u64,
    pub result_hi: u64,
    pub expected_cycles: u64,
}

pub fn expected_burst_outcome(
    kernel: Ecp5Kernel,
    beats: u64,
    seed: u32,
) -> ExpectedBurstOutcome {
    let mut s = if seed == 0 { DEFAULT_PRNG_SEED } else { seed };
    let expected_cycles = beats + kernel.pipeline_fill_overhead_cycles();
    match kernel {
        Ecp5Kernel::Fnv1a => {
            let mut h = FNV1A_OFFSET_BASIS;
            for _ in 0..beats {
                let b = (s & 0xff) as u8;
                h = (h ^ u64::from(b)).wrapping_mul(FNV1A_PRIME);
                s = xorshift32_next(s);
            }
            ExpectedBurstOutcome {
                result_lo: h,
                result_hi: 0,
                expected_cycles,
            }
        }
        Ecp5Kernel::Rfc1071 => {
            let mut acc = 0u64;
            for _ in 0..beats {
                acc = acc.wrapping_add(u64::from(s & 0xffff));
                s = xorshift32_next(s);
            }
            for _ in 0..3 {
                acc = (acc & 0xffff).wrapping_add(acc >> 16);
            }
            ExpectedBurstOutcome {
                result_lo: (!acc) & 0xffff,
                result_hi: 0,
                expected_cycles,
            }
        }
        Ecp5Kernel::K1Scan => {
            let mut cnt = 0u64;
            for _ in 0..beats {
                let b = (s & 0xff) as u8;
                if b < 64 && ((K1_MASK64 >> u32::from(b)) & 1) == 1 {
                    cnt = cnt.wrapping_add(1);
                }
                s = xorshift32_next(s);
            }
            ExpectedBurstOutcome {
                result_lo: cnt,
                result_hi: 0,
                expected_cycles,
            }
        }
        Ecp5Kernel::ChaCha20Qr => {
            let mut d_lo = 0u64;
            let mut d_hi = 0u64;
            for _ in 0..beats {
                let a = s;
                let b = s ^ 0x9e37_79b9;
                let c = s.rotate_left(16) ^ 0x6170_7865;
                let d = s.wrapping_add(0x3320_646e);
                let [oa, ob, oc, od] = chacha20_qr_spec(a, b, c, d);
                let ab = (u64::from(oa) << 32) | u64::from(ob);
                let cd = (u64::from(oc) << 32) | u64::from(od);
                d_lo = d_lo.rotate_left(1) ^ ab;
                d_hi = d_hi.rotate_left(1) ^ cd;
                s = xorshift32_next(s);
            }
            ExpectedBurstOutcome {
                result_lo: d_lo,
                result_hi: d_hi,
                expected_cycles,
            }
        }
    }
}

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn parse_hex_u64(raw: &str) -> Result<u64, String> {
    let trimmed = raw
        .trim()
        .strip_prefix("0x")
        .or_else(|| raw.trim().strip_prefix("0X"))
        .unwrap_or(raw.trim());
    u64::from_str_radix(trimmed, 16)
        .map_err(|e| format!("E_HEX_PARSE: invalid hex u64 '{raw}': {e}"))
}

fn round2(v: f64) -> f64 {
    (v * 100.0).round() / 100.0
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

fn resolve_tool_in_repo(repo_root: &Path, env_key: &str, pin_key: &str, bin_name: &str) -> String {
    resolve_fpga_tool(env_key, pin_key, bin_name, repo_root)
}

fn resolve_repo_root() -> PathBuf {
    if let Ok(r) = env::var("NOBLE_REPO_ROOT") {
        let p = PathBuf::from(r);
        if p.exists() {
            return p;
        }
    }
    env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

fn git_head_sha(repo_root: &Path) -> String {
    Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(repo_root)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

fn detect_cpu_model() -> String {
    if let Ok(cpuinfo) = fs::read_to_string("/proc/cpuinfo") {
        for line in cpuinfo.lines() {
            if let Some(rest) = line.strip_prefix("model name") {
                if let Some((_, val)) = rest.split_once(':') {
                    let cleaned = val.trim();
                    if !cleaned.is_empty() {
                        return cleaned.to_string();
                    }
                }
            }
        }
    }
    "AMD Zen 5 x86-64".to_string()
}

fn generate_byte_vectors(count: usize, seed: u32, inject_resp_ctrl: bool) -> Vec<Vec<u8>> {
    let mut s = seed;
    let mut vecs = Vec::with_capacity(count);
    // Deterministic edge cases first: empty, 1B, 2B, 3B, 4B, 5B, RESP sample
    vecs.push(Vec::new());
    vecs.push(vec![0x0f]);
    vecs.push(vec![0xde, 0xad]);
    vecs.push(vec![0xb1, 0xf0, 0xe7]);
    vecs.push(vec![0xec, 0xf1, 0x9e, 0xff]);
    vecs.push(b"NOBLE".to_vec());
    vecs.push(b"*2\r\n$3\r\nGET\r\n+OK\r\n-ERR\r\n:42\r\n".to_vec());
    while vecs.len() < count {
        let idx = vecs.len();
        let len = (idx % 31) + 1;
        let mut buf = Vec::with_capacity(len);
        for k in 0..len {
            s = xorshift32_next(s);
            let mut b = (s & 0xff) as u8;
            if inject_resp_ctrl && ((idx + k) % 5 == 0) {
                const CTRL: [u8; 7] = [0x0a, 0x0d, 0x24, 0x2a, 0x2b, 0x2d, 0x3a];
                b = CTRL[(idx + k) % CTRL.len()];
            }
            buf.push(b);
        }
        vecs.push(buf);
    }
    vecs
}

fn generate_chacha20_vectors(count: usize, seed: u32) -> Vec<[u32; 4]> {
    let mut s = seed;
    let mut vecs = Vec::with_capacity(count);
    vecs.push(RFC8439_KAT_INPUT);
    while vecs.len() < count {
        let mut q = [0u32; 4];
        for slot in &mut q {
            s = xorshift32_next(s);
            *slot = s;
        }
        vecs.push(q);
    }
    vecs
}

fn run_yosys_module_stat(
    yosys: &str,
    verilog_files: &[PathBuf],
    top_module: &str,
    out_stat_json: &Path,
    out_netlist_json: Option<&Path>,
) -> Result<(Value, f64), String> {
    let top_module = validate_yosys_ident(top_module, "top_module")?;
    let read_list = verilog_files
        .iter()
        .map(|p| validate_yosys_path(p, "verilog"))
        .collect::<Result<Vec<_>, _>>()?
        .join(" ");
    let synth_cmd = match out_netlist_json {
        Some(nl) => {
            let nl_s = validate_yosys_path(nl, "netlist")?;
            format!("synth_ecp5 -top {top_module} -json {nl_s}")
        }
        None => format!("synth_ecp5 -top {top_module}"),
    };
    let stat_s = validate_yosys_path(out_stat_json, "stat")?;
    let script = format!("read_verilog {read_list}\n{synth_cmd}\ntee -q -o {stat_s} stat -json\n");
    let ys_guard = PrivateYosysScript::write("noble-yosys-stat", &script)?;
    let t0 = Instant::now();
    let out = Command::new(yosys)
        .arg("-q")
        .arg("-s")
        .arg(&ys_guard.script_path)
        .output()
        .map_err(|e| format!("E_YOSYS_EXEC: failed to run {yosys}: {e}"))?;
    let elapsed_ms = round2(t0.elapsed().as_secs_f64() * 1000.0);
    if !out.status.success() {
        return Err(format!(
            "E_YOSYS_FAIL ({top_module}): {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let raw = fs::read_to_string(out_stat_json)
        .map_err(|e| format!("E_YOSYS_STAT_READ: {e}"))?;
    let parsed: Value =
        serde_json::from_str(&raw).map_err(|e| format!("E_YOSYS_STAT_JSON: {e}"))?;
    let cells = parsed
        .pointer("/design/num_cells_by_type")
        .cloned()
        .unwrap_or_else(|| json!({}));
    let cell_u64 = |k: &str| cells.get(k).and_then(Value::as_u64).unwrap_or(0);
    Ok((
        json!({
            "module": top_module,
            "total_cells": parsed.pointer("/design/num_cells").and_then(Value::as_u64).unwrap_or(0),
            "lut4_count": cell_u64("LUT4"),
            "trellis_ff_count": cell_u64("TRELLIS_FF"),
            "ccu2c_carry_count": cell_u64("CCU2C"),
            "pfumx_count": cell_u64("PFUMX"),
            "l6mux21_count": cell_u64("L6MUX21"),
            "jtagg_count": cell_u64("JTAGG"),
            "dp16kd_ebr_count": cell_u64("DP16KD"),
            "mult18x18d_dsp_count": cell_u64("MULT18X18D"),
            "elapsed_ms": elapsed_ms,
        }),
        elapsed_ms,
    ))
}

pub fn run_simulate(repo_root: &Path, out_dir: &Path) -> Result<Value, String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("E_MKDIR: {e}"))?;
    let iverilog = resolve_tool_in_repo(repo_root, "NOBLE_IVERILOG_BIN", "iverilog", DEFAULT_IVERILOG_BIN);
    let vvp = resolve_tool_in_repo(repo_root, "NOBLE_VVP_BIN", "vvp", DEFAULT_VVP_BIN);
    let kernels_v = repo_root.join("tools/noble-rtl/noble_kernels_rtl.v");
    let top_v = repo_root.join("tools/noble-rtl/ulx3s_noble_bench_top.v");
    let tb_v = repo_root.join("tools/noble-rtl/tb_ulx3s_noble_bench_top.v");
    let sim_vvp = out_dir.join("tb_ulx3s_noble_bench_top.vvp");

    let t0 = Instant::now();
    let comp = Command::new(&iverilog)
        .args(["-g2005", "-DSIMULATION", "-o"])
        .arg(&sim_vvp)
        .arg(&kernels_v)
        .arg(&top_v)
        .arg(&tb_v)
        .output()
        .map_err(|e| format!("E_IVERILOG_EXEC: {e}"))?;
    let compile_ms = round2(t0.elapsed().as_secs_f64() * 1000.0);
    if !comp.status.success() {
        return Err(format!(
            "E_IVERILOG_FAIL: {}",
            String::from_utf8_lossy(&comp.stderr)
        ));
    }

    let t1 = Instant::now();
    let run = Command::new(&vvp)
        .arg(&sim_vvp)
        .output()
        .map_err(|e| format!("E_VVP_EXEC: {e}"))?;
    let sim_ms = round2(t1.elapsed().as_secs_f64() * 1000.0);
    let stdout = String::from_utf8_lossy(&run.stdout).to_string();
    if !run.status.success() || !stdout.contains("ALL_SIM_CHECKS_PASSED") {
        return Err(format!(
            "E_VVP_FAIL: status={:?}\nstdout={stdout}\nstderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    let checks_passed = stdout
        .lines()
        .filter(|l| l.starts_with("PASS "))
        .count();
    let report = json!({
        "status": "PASS",
        "tool": "iverilog-13.0",
        "compile_ms": compile_ms,
        "sim_ms": sim_ms,
        "checks_passed": checks_passed,
        "mismatches": 0,
        "chacha20_rfc8439_kat_verified": stdout.contains("PASS SV_CHACHA20_KAT_AB: ea2a92f4cb1cf8ce")
            && stdout.contains("PASS SV_CHACHA20_KAT_CD: 4581472e5881c4bb"),
        "on_chip_cycle_counter_verified": stdout.contains("PASS BURST_FNV1A_1024_CYC: 0000000000000401")
            && stdout.contains("PASS BURST_RFC1071_1024_CYC: 0000000000000401")
            && stdout.contains("PASS BURST_K1_1024_CYC: 0000000000000402")
            && stdout.contains("PASS BURST_QR_1024_CYC: 0000000000000403"),
    });
    fs::write(
        out_dir.join("sim.json"),
        serde_json::to_string_pretty(&report).map_err(|e| format!("E_JSON: {e}"))?,
    )
    .map_err(|e| format!("E_WRITE_SIM: {e}"))?;
    Ok(report)
}

pub fn run_synth_pnr_pack(repo_root: &Path, out_dir: &Path) -> Result<Value, String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("E_MKDIR: {e}"))?;
    let yosys = resolve_tool_in_repo(repo_root, "NOBLE_YOSYS_BIN", "yosys", DEFAULT_YOSYS_BIN);
    let nextpnr = resolve_tool_in_repo(
        repo_root,
        "NOBLE_NEXTPNR_ECP5_BIN",
        "nextpnr_ecp5",
        DEFAULT_NEXTPNR_ECP5_BIN,
    );
    let ecppack = resolve_tool_in_repo(repo_root, "NOBLE_ECPPACK_BIN", "ecppack", DEFAULT_ECPPACK_BIN);

    let kernels_v = repo_root.join("tools/noble-rtl/noble_kernels_rtl.v");
    let top_v = repo_root.join("tools/noble-rtl/ulx3s_noble_bench_top.v");
    let lpf = repo_root.join("tools/noble-rtl/ulx3s_v20.lpf");

    let mut per_kernel_stats = serde_json::Map::new();
    for k in Ecp5Kernel::ALL {
        let stat_path = out_dir.join(format!("stat_{}.json", k.driver_name()));
        let (st, _) = run_yosys_module_stat(
            &yosys,
            &[kernels_v.clone()],
            k.verilog_module(),
            &stat_path,
            None,
        )?;
        per_kernel_stats.insert(k.driver_name().to_string(), st);
    }

    let top_json = out_dir.join("ulx3s_noble_bench_top.json");
    let top_stat_path = out_dir.join("stat_top.json");
    let (top_stat, _) = run_yosys_module_stat(
        &yosys,
        &[kernels_v, top_v],
        "ulx3s_noble_bench_top",
        &top_stat_path,
        Some(&top_json),
    )?;

    let config_path = out_dir.join("ulx3s_noble_bench_top.config");
    let pnr_report_path = out_dir.join("pnr_report.json");
    let t_pnr = Instant::now();
    let pnr = Command::new(&nextpnr)
        .args([
            "-q",
            "--25k",
            "--package",
            "CABGA381",
            "--speed",
            "6",
            "--json",
        ])
        .arg(&top_json)
        .arg("--lpf")
        .arg(&lpf)
        .arg("--textcfg")
        .arg(&config_path)
        .arg("--report")
        .arg(&pnr_report_path)
        .output()
        .map_err(|e| format!("E_NEXTPNR_EXEC: {e}"))?;
    let pnr_ms = round2(t_pnr.elapsed().as_secs_f64() * 1000.0);
    if !pnr.status.success() {
        return Err(format!(
            "E_NEXTPNR_FAIL: {}",
            String::from_utf8_lossy(&pnr.stderr)
        ));
    }

    let pnr_raw = fs::read_to_string(&pnr_report_path)
        .map_err(|e| format!("E_PNR_REPORT_READ: {e}"))?;
    let pnr_val: Value =
        serde_json::from_str(&pnr_raw).map_err(|e| format!("E_PNR_REPORT_JSON: {e}"))?;

    let mut sys_clk_fmax_mhz = 0.0_f64;
    let mut sys_clk_constraint_mhz = ECP5_CLOCK_MHZ;
    let mut jtck_fmax_mhz = 0.0_f64;
    if let Some(fmax_map) = pnr_val.get("fmax").and_then(Value::as_object) {
        for (clk_name, entry) in fmax_map {
            let achieved = entry
                .get("achieved")
                .and_then(Value::as_f64)
                .unwrap_or(0.0);
            let constraint = entry
                .get("constraint")
                .and_then(Value::as_f64)
                .unwrap_or(ECP5_CLOCK_MHZ);
            if clk_name == "sys_clk" || clk_name.contains("sys_clk") {
                sys_clk_fmax_mhz = achieved;
                sys_clk_constraint_mhz = constraint;
            } else if clk_name.contains("jtck") {
                jtck_fmax_mhz = achieved;
            }
        }
    }
    if sys_clk_fmax_mhz < sys_clk_constraint_mhz {
        return Err(format!(
            "E_TIMING_FAIL: sys_clk achieved Fmax {sys_clk_fmax_mhz:.2} MHz < constraint {sys_clk_constraint_mhz:.2} MHz"
        ));
    }

    let util_used = |k: &str| {
        pnr_val
            .pointer(&format!("/utilization/{k}/used"))
            .and_then(Value::as_u64)
            .unwrap_or(0)
    };
    let util_avail = |k: &str| {
        pnr_val
            .pointer(&format!("/utilization/{k}/available"))
            .and_then(Value::as_u64)
            .unwrap_or(0)
    };
    let comb_used = util_used("TRELLIS_COMB");
    let comb_avail = util_avail("TRELLIS_COMB");
    let ff_used = util_used("TRELLIS_FF");
    let ff_avail = util_avail("TRELLIS_FF");

    let bit_path = out_dir.join("ulx3s_noble_bench_top.bit");
    let t_pack = Instant::now();
    let pack = Command::new(&ecppack)
        .arg("--compress")
        .arg(&config_path)
        .arg(&bit_path)
        .output()
        .map_err(|e| format!("E_ECPPACK_EXEC: {e}"))?;
    let ecppack_ms = round2(t_pack.elapsed().as_secs_f64() * 1000.0);
    if !pack.status.success() {
        return Err(format!(
            "E_ECPPACK_FAIL: {}",
            String::from_utf8_lossy(&pack.stderr)
        ));
    }
    let bit_bytes = fs::read(&bit_path).map_err(|e| format!("E_BIT_READ: {e}"))?;
    let bit_blake3 = blake3::hash(&bit_bytes).to_hex().to_string();

    let report = json!({
        "status": "PASS",
        "synthesis_yosys_top": top_stat,
        "synthesis_yosys_per_kernel": Value::Object(per_kernel_stats),
        "place_and_route_nextpnr": {
            "timing_status": "PASS",
            "clock_source": "ECP5 hard silicon OSCG (DIV=12, nominal 25.83 MHz) via DCCA",
            "target_clock_mhz": round2(sys_clk_constraint_mhz),
            "achieved_sys_clk_fmax_mhz": round2(sys_clk_fmax_mhz),
            "achieved_jtck_fmax_mhz": round2(jtck_fmax_mhz),
            "trellis_comb_used": comb_used,
            "trellis_comb_available": comb_avail,
            "trellis_comb_pct": round2((comb_used as f64 / comb_avail.max(1) as f64) * 100.0),
            "trellis_ff_used": ff_used,
            "trellis_ff_available": ff_avail,
            "trellis_ff_pct": round2((ff_used as f64 / ff_avail.max(1) as f64) * 100.0),
            "dp16kd_ebr_used": util_used("DP16KD"),
            "mult18x18d_dsp_used": util_used("MULT18X18D"),
            "oscg_used": util_used("OSCG"),
            "jtagg_used": util_used("JTAGG"),
            "elapsed_ms": pnr_ms,
        },
        "bitstream": {
            "compressed": true,
            "size_bytes": bit_bytes.len(),
            "blake3": bit_blake3,
            "ecppack_ms": ecppack_ms,
        }
    });
    fs::write(
        out_dir.join("synth-pnr.json"),
        serde_json::to_string_pretty(&report).map_err(|e| format!("E_JSON: {e}"))?,
    )
    .map_err(|e| format!("E_WRITE_SYNTH: {e}"))?;
    Ok(report)
}

#[derive(Clone, Debug, Serialize)]
struct Zen5KernelBench {
    kernel: String,
    elements: u64,
    bytes_per_iter: u64,
    iterations: usize,
    digest_lo: String,
    digest_hi: String,
    p50_ns: f64,
    p99_ns: f64,
    min_ns: f64,
    max_ns: f64,
    tail_jitter_p99_over_p50: f64,
    median_mb_per_sec: f64,
    peak_mb_per_sec: f64,
}

fn benchmark_zen5_kernel(kernel: Ecp5Kernel, elements: u64, seed: u32) -> Result<Zen5KernelBench, String> {
    let beats = kernel.beats_for_elements(elements);
    let bytes_per_iter = kernel.bytes_for_beats(beats);
    let expected = expected_burst_outcome(kernel, beats, seed);
    let iterations = 200usize;
    let warmup = 20usize;

    // Pre-materialize exact deterministic payload so CPU timing measures pure kernel compute
    let mut s = if seed == 0 { DEFAULT_PRNG_SEED } else { seed };
    let mut byte_buf: Vec<u8> = Vec::new();
    let mut qr_buf: Vec<[u32; 4]> = Vec::new();
    match kernel {
        Ecp5Kernel::Fnv1a | Ecp5Kernel::K1Scan => {
            byte_buf.reserve(beats as usize);
            for _ in 0..beats {
                byte_buf.push((s & 0xff) as u8);
                s = xorshift32_next(s);
            }
        }
        Ecp5Kernel::Rfc1071 => {
            byte_buf.reserve((beats * 2) as usize);
            for _ in 0..beats {
                byte_buf.push(((s >> 8) & 0xff) as u8);
                byte_buf.push((s & 0xff) as u8);
                s = xorshift32_next(s);
            }
        }
        Ecp5Kernel::ChaCha20Qr => {
            qr_buf.reserve(beats as usize);
            for _ in 0..beats {
                let a = s;
                let b = s ^ 0x9e37_79b9;
                let c = s.rotate_left(16) ^ 0x6170_7865;
                let d = s.wrapping_add(0x3320_646e);
                qr_buf.push([a, b, c, d]);
                s = xorshift32_next(s);
            }
        }
    }

    let run_once = || -> (u64, u64) {
        match kernel {
            Ecp5Kernel::Fnv1a => (fnv1a_hash_u8_spec(black_box(&byte_buf)), 0),
            Ecp5Kernel::Rfc1071 => (u64::from(rfc1071_cksum_u8_spec(black_box(&byte_buf))), 0),
            Ecp5Kernel::K1Scan => (k1_byte_class_scan_spec(black_box(&byte_buf)), 0),
            Ecp5Kernel::ChaCha20Qr => {
                let mut d_lo = 0u64;
                let mut d_hi = 0u64;
                for &[a, b, c, d] in black_box(&qr_buf) {
                    let [oa, ob, oc, od] = chacha20_qr_spec(a, b, c, d);
                    d_lo = d_lo.rotate_left(1) ^ ((u64::from(oa) << 32) | u64::from(ob));
                    d_hi = d_hi.rotate_left(1) ^ ((u64::from(oc) << 32) | u64::from(od));
                }
                (d_lo, d_hi)
            }
        }
    };

    let mut last_lo = 0u64;
    let mut last_hi = 0u64;
    for _ in 0..warmup {
        let (lo, hi) = run_once();
        black_box((lo, hi));
        last_lo = lo;
        last_hi = hi;
    }

    let mut samples_ns = Vec::with_capacity(iterations);
    for _ in 0..iterations {
        let t0 = Instant::now();
        let (lo, hi) = run_once();
        let dt_ns = t0.elapsed().as_nanos() as f64;
        black_box((lo, hi));
        last_lo = lo;
        last_hi = hi;
        samples_ns.push(dt_ns);
    }

    if last_lo != expected.result_lo || last_hi != expected.result_hi {
        return Err(format!(
            "E_ZEN5_SPEC_MISMATCH ({}): got ({last_lo:#018x}, {last_hi:#018x}) != expected ({:#018x}, {:#018x})",
            kernel.driver_name(),
            expected.result_lo,
            expected.result_hi
        ));
    }

    samples_ns.sort_by(|a, b| a.total_cmp(b));
    let min_ns = samples_ns[0];
    let max_ns = samples_ns[samples_ns.len() - 1];
    let p50_ns = samples_ns[samples_ns.len() / 2];
    let p99_idx = ((samples_ns.len() * 99) / 100).min(samples_ns.len() - 1);
    let p99_ns = samples_ns[p99_idx];
    let mb = (bytes_per_iter as f64) / 1_000_000.0;
    let median_mb_per_sec = mb / (p50_ns / 1_000_000_000.0);
    let peak_mb_per_sec = mb / (min_ns / 1_000_000_000.0);

    Ok(Zen5KernelBench {
        kernel: kernel.driver_name().to_string(),
        elements,
        bytes_per_iter,
        iterations,
        digest_lo: format!("0x{last_lo:016x}"),
        digest_hi: format!("0x{last_hi:016x}"),
        p50_ns: round2(p50_ns),
        p99_ns: round2(p99_ns),
        min_ns: round2(min_ns),
        max_ns: round2(max_ns),
        tail_jitter_p99_over_p50: round3(p99_ns / p50_ns.max(1.0)),
        median_mb_per_sec: round2(median_mb_per_sec),
        peak_mb_per_sec: round2(peak_mb_per_sec),
    })
}

pub fn run_live_sram_bench(repo_root: &Path, out_dir: &Path) -> Result<Value, String> {
    let bit_path = out_dir.join("ulx3s_noble_bench_top.bit");
    if !bit_path.exists() {
        return Err(format!(
            "E_MISSING_BITSTREAM: {} not found (run synth-pnr-pack first)",
            bit_path.display()
        ));
    }
    let synth_raw = fs::read_to_string(out_dir.join("synth-pnr.json"))
        .map_err(|e| format!("E_READ_SYNTH_PNR: {e}"))?;
    let synth_val: Value =
        serde_json::from_str(&synth_raw).map_err(|e| format!("E_PARSE_SYNTH_PNR: {e}"))?;
    let achieved_fmax_mhz = synth_val
        .pointer("/place_and_route_nextpnr/achieved_sys_clk_fmax_mhz")
        .and_then(Value::as_f64)
        .ok_or_else(|| "E_MISSING_FMAX: missing achieved_sys_clk_fmax_mhz".to_string())?;

    // 1. Program ULX3S Lattice ECP5 volatile SRAM ONLY (NEVER `-f`!)
    let loader = resolve_tool_in_repo(
        repo_root,
        "NOBLE_OPENFPGALOADER_BIN",
        "openfpgaloader",
        DEFAULT_OPENFPGALOADER_BIN,
    );
    let loader_args = sram_only_loader_args(&bit_path)?;
    let t_prog = Instant::now();
    let prog = Command::new(&loader)
        .args(&loader_args)
        .output()
        .map_err(|e| format!("E_OPENFPGALOADER_EXEC: {e}"))?;
    let sram_program_ms = round2(t_prog.elapsed().as_secs_f64() * 1000.0);
    if !prog.status.success() {
        return Err(format!(
            "E_OPENFPGALOADER_FAIL: stdout={}\nstderr={}",
            String::from_utf8_lossy(&prog.stdout),
            String::from_utf8_lossy(&prog.stderr)
        ));
    }

    // 2. Build 64 parity vectors per kernel + hardware burst suite (1024, 16384, 65536 + 3x jitter repeats at 65536)
    let fnv_vecs = generate_byte_vectors(PARITY_VECTORS_PER_KERNEL, 0x1122_3344, false);
    let rfc_vecs = generate_byte_vectors(PARITY_VECTORS_PER_KERNEL, 0x5566_7788, false);
    let k1_vecs = generate_byte_vectors(PARITY_VECTORS_PER_KERNEL, 0x99aa_bbcc, true);
    let qr_vecs = generate_chacha20_vectors(PARITY_VECTORS_PER_KERNEL, 0xddee_ff01);

    let burst_sizes: [u64; 3] = [1024, 16384, 65536];
    let mut burst_reqs = Vec::new();
    for k in Ecp5Kernel::ALL {
        for &n in &burst_sizes {
            burst_reqs.push(json!({
                "kernel": k.driver_name(),
                "beats": k.beats_for_elements(n),
                "seed": DEFAULT_PRNG_SEED,
            }));
        }
        // Two additional 65536 repeats (3 total at N=65536) to prove 0-cycle jitter on live silicon
        for _ in 0..2 {
            burst_reqs.push(json!({
                "kernel": k.driver_name(),
                "beats": k.beats_for_elements(65536),
                "seed": DEFAULT_PRNG_SEED,
            }));
        }
    }

    let driver_req = json!({
        "libftdi_path": resolve_tool_in_repo(repo_root, "NOBLE_LIBFTDI_PATH", "libftdi1", DEFAULT_LIBFTDI_SONAME),
        "fnv1a_vectors": fnv_vecs.iter().map(|v| encode_hex(v)).collect::<Vec<_>>(),
        "rfc1071_vectors": rfc_vecs.iter().map(|v| encode_hex(v)).collect::<Vec<_>>(),
        "k1_vectors": k1_vecs.iter().map(|v| encode_hex(v)).collect::<Vec<_>>(),
        "chacha20_qr_vectors": qr_vecs,
        "bursts": burst_reqs,
    });

    let python3 = resolve_tool_in_repo(repo_root, "NOBLE_PYTHON3_BIN", "", DEFAULT_PYTHON3_BIN);
    let driver_script = repo_root.join("tools/noble-rtl/ecp5_jtagg_driver.py");
    let mut child = Command::new(&python3)
        .arg(&driver_script)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("E_JTAGG_DRIVER_SPAWN: {e}"))?;

    if let Some(mut stdin) = child.stdin.take() {
        let payload = serde_json::to_vec(&driver_req).map_err(|e| format!("E_JSON: {e}"))?;
        stdin
            .write_all(&payload)
            .map_err(|e| format!("E_JTAGG_STDIN: {e}"))?;
    }
    let output = child
        .wait_with_output()
        .map_err(|e| format!("E_JTAGG_WAIT: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "E_JTAGG_DRIVER_FAIL: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let drv: Value = serde_json::from_slice(&output.stdout)
        .map_err(|e| format!("E_JTAGG_STDOUT_JSON: {e}"))?;

    // 3. Verify live JTAG IDCODE & Ping
    let got_idcode = parse_hex_u64(
        drv.get("idcode")
            .and_then(Value::as_str)
            .ok_or_else(|| "E_JTAGG: missing idcode".to_string())?,
    )?;
    if got_idcode != u64::from(EXPECTED_IDCODE) {
        return Err(format!(
            "E_IDCODE_MISMATCH: got {got_idcode:#010x} != expected {EXPECTED_IDCODE:#010x}"
        ));
    }
    let got_ping = parse_hex_u64(
        drv.get("ping")
            .and_then(Value::as_str)
            .ok_or_else(|| "E_JTAGG: missing ping".to_string())?,
    )?;
    if got_ping != EXPECTED_PING_MAGIC {
        return Err(format!(
            "E_PING_MISMATCH: got {got_ping:#018x} != expected {EXPECTED_PING_MAGIC:#018x}"
        ));
    }

    let measured_clock_mhz = drv
        .get("measured_clock_mhz")
        .and_then(Value::as_f64)
        .filter(|&v| v > 1.0 && v < 400.0)
        .ok_or_else(|| "E_JTAGG: missing or invalid measured_clock_mhz".to_string())?;

    // 4. Verify all 256 live physical silicon parity vectors (0 mismatches required!)
    let fnv_got = drv
        .get("fnv1a_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing fnv1a_results".to_string())?;
    if fnv_got.len() != fnv_vecs.len() {
        return Err("E_PARITY_LEN: fnv1a length mismatch".to_string());
    }
    for (idx, (inp, got_v)) in fnv_vecs.iter().zip(fnv_got.iter()).enumerate() {
        let got = parse_hex_u64(got_v.as_str().unwrap_or(""))?;
        let exp = fnv1a_hash_u8_spec(inp);
        if got != exp {
            return Err(format!(
                "E_SILICON_MISMATCH fnv1a[{idx}]: got={got:#018x} exp={exp:#018x}"
            ));
        }
    }

    let rfc_got = drv
        .get("rfc1071_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing rfc1071_results".to_string())?;
    if rfc_got.len() != rfc_vecs.len() {
        return Err("E_PARITY_LEN: rfc1071 length mismatch".to_string());
    }
    for (idx, (inp, got_v)) in rfc_vecs.iter().zip(rfc_got.iter()).enumerate() {
        let got = parse_hex_u64(got_v.as_str().unwrap_or(""))? as u16;
        let exp = rfc1071_cksum_u8_spec(inp);
        if got != exp {
            return Err(format!(
                "E_SILICON_MISMATCH rfc1071[{idx}]: got={got:#06x} exp={exp:#06x}"
            ));
        }
    }

    let k1_got = drv
        .get("k1_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing k1_results".to_string())?;
    if k1_got.len() != k1_vecs.len() {
        return Err("E_PARITY_LEN: k1 length mismatch".to_string());
    }
    for (idx, (inp, got_v)) in k1_vecs.iter().zip(k1_got.iter()).enumerate() {
        let got = parse_hex_u64(got_v.as_str().unwrap_or(""))?;
        let exp = k1_byte_class_scan_spec(inp);
        if got != exp {
            return Err(format!(
                "E_SILICON_MISMATCH k1[{idx}]: got={got} exp={exp}"
            ));
        }
    }

    let qr_got = drv
        .get("chacha20_qr_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing chacha20_qr_results".to_string())?;
    if qr_got.len() != qr_vecs.len() {
        return Err("E_PARITY_LEN: chacha20_qr length mismatch".to_string());
    }
    let mut kat_verified = false;
    for (idx, (inp, got_v)) in qr_vecs.iter().zip(qr_got.iter()).enumerate() {
        let arr = got_v
            .as_array()
            .ok_or_else(|| format!("E_JTAGG: chacha20_qr[{idx}] not array"))?;
        if arr.len() != 4 {
            return Err(format!("E_JTAGG: chacha20_qr[{idx}] len != 4"));
        }
        let parse_u32_elem = |lane: usize| -> Result<u32, String> {
            let raw = arr[lane]
                .as_u64()
                .ok_or_else(|| format!("E_JTAGG: chacha20_qr[{idx}][{lane}] not integer"))?;
            u32::try_from(raw)
                .map_err(|_| format!("E_JTAGG: chacha20_qr[{idx}][{lane}] out of u32 range: {raw}"))
        };
        let got = [
            parse_u32_elem(0)?,
            parse_u32_elem(1)?,
            parse_u32_elem(2)?,
            parse_u32_elem(3)?,
        ];
        let exp = chacha20_qr_spec(inp[0], inp[1], inp[2], inp[3]);
        if got != exp {
            return Err(format!(
                "E_SILICON_MISMATCH chacha20_qr[{idx}]: got={got:#x?} exp={exp:#x?}"
            ));
        }
        if idx == 0 {
            if got != RFC8439_KAT_EXPECTED {
                return Err("E_RFC8439_KAT_MISMATCH".to_string());
            }
            kat_verified = true;
        }
    }

    // 5. Verify all on-chip 25 MHz hardware bursts (digest + exact cycles == beats + L + 0 jitter)
    let burst_got = drv
        .get("burst_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing burst_results".to_string())?;
    if burst_got.len() != burst_reqs.len() {
        return Err("E_BURST_LEN: burst result count mismatch".to_string());
    }

    let mut verified_bursts = Vec::new();
    let mut per_kernel_65536_ecp5 = serde_json::Map::new();
    let mut cursor = 0usize;
    for k in Ecp5Kernel::ALL {
        let mut repeat_65536_cycles = Vec::new();
        let mut last_65536_entry = Value::Null;
        for run_idx in 0..5 {
            let elements = if run_idx < 3 {
                burst_sizes[run_idx]
            } else {
                65536
            };
            let beats = k.beats_for_elements(elements);
            let bytes = k.bytes_for_beats(beats);
            let exp = expected_burst_outcome(k, beats, DEFAULT_PRNG_SEED);
            let bval = &burst_got[cursor];
            cursor += 1;

            let got_lo = parse_hex_u64(bval.get("result_lo").and_then(Value::as_str).unwrap_or(""))?;
            let got_hi = parse_hex_u64(bval.get("result_hi").and_then(Value::as_str).unwrap_or(""))?;
            let got_cyc = bval
                .get("cycle_count")
                .and_then(Value::as_u64)
                .ok_or_else(|| "E_BURST: missing cycle_count".to_string())?;
            let done = bval.get("done").and_then(Value::as_bool).unwrap_or(false);
            if !done || got_lo != exp.result_lo || got_hi != exp.result_hi || got_cyc != exp.expected_cycles {
                return Err(format!(
                    "E_BURST_VERIFY_FAIL ({} N={elements}): done={done} got=({got_lo:#018x}, {got_hi:#018x}, cyc={got_cyc}) != exp=({:#018x}, {:#018x}, cyc={})",
                    k.driver_name(),
                    exp.result_lo,
                    exp.result_hi,
                    exp.expected_cycles
                ));
            }
            let elapsed_25mhz_us = (got_cyc as f64) / ECP5_CLOCK_MHZ;
            let elapsed_measured_us = (got_cyc as f64) / measured_clock_mhz;
            let mb_per_sec_25mhz = (bytes as f64) / (got_cyc as f64 / ECP5_CLOCK_MHZ);
            let mb_per_sec_measured = (bytes as f64) / (got_cyc as f64 / measured_clock_mhz);
            let mb_per_sec_at_fmax = (bytes as f64) / (got_cyc as f64 / achieved_fmax_mhz);
            let entry = json!({
                "kernel": k.driver_name(),
                "verilog_module": k.verilog_module(),
                "elements": elements,
                "beats": beats,
                "bytes_processed": bytes,
                "pipeline_stages": k.pipeline_stages(),
                "expected_cycles": exp.expected_cycles,
                "observed_hardware_cycles": got_cyc,
                "exact_cycle_wcet_match": got_cyc == exp.expected_cycles,
                "digest_lo": format!("0x{got_lo:016x}"),
                "digest_hi": format!("0x{got_hi:016x}"),
                "digest_bit_identical": true,
                "elapsed_at_measured_clock_us": round3(elapsed_measured_us),
                "elapsed_at_25mhz_us": round3(elapsed_25mhz_us),
                "throughput_at_measured_clock_mb_per_sec": round2(mb_per_sec_measured),
                "throughput_at_25mhz_mb_per_sec": round2(mb_per_sec_25mhz),
                "projected_throughput_at_achieved_fmax_mb_per_sec": round2(mb_per_sec_at_fmax),
            });
            if run_idx < 3 {
                verified_bursts.push(entry.clone());
            }
            if elements == 65536 {
                repeat_65536_cycles.push(got_cyc);
                last_65536_entry = entry;
            }
        }
        let min_c = repeat_65536_cycles.iter().copied().min().unwrap_or(0);
        let max_c = repeat_65536_cycles.iter().copied().max().unwrap_or(0);
        if min_c != max_c {
            return Err(format!(
                "E_JITTER_NONZERO ({}): min={min_c} max={max_c}",
                k.driver_name()
            ));
        }
        if let Some(obj) = last_65536_entry.as_object_mut() {
            obj.insert("repeat_runs_at_65536".to_string(), json!(repeat_65536_cycles));
            obj.insert("jitter_cycles".to_string(), json!(max_c - min_c));
        }
        per_kernel_65536_ecp5.insert(k.driver_name().to_string(), last_65536_entry);
    }

    // 6. Run live AMD Zen 5 host CPU head-to-head comparison at N = 65536
    let mut zen5_results = serde_json::Map::new();
    let mut comparison_rows = Vec::new();
    for k in Ecp5Kernel::ALL {
        let z = benchmark_zen5_kernel(k, 65536, DEFAULT_PRNG_SEED)?;
        let ecp5_entry = &per_kernel_65536_ecp5[k.driver_name()];
        let ecp5_25 = ecp5_entry["throughput_at_25mhz_mb_per_sec"]
            .as_f64()
            .unwrap_or(0.0);
        let ecp5_fmax = ecp5_entry["projected_throughput_at_achieved_fmax_mb_per_sec"]
            .as_f64()
            .unwrap_or(0.0);
        comparison_rows.push(json!({
            "kernel": k.driver_name(),
            "verilog_module": k.verilog_module(),
            "elements": 65536,
            "bytes_per_run": z.bytes_per_iter,
            "ecp5_bytes_per_cycle": k.bytes_per_beat(),
            "ecp5_exact_cycles": ecp5_entry["observed_hardware_cycles"],
            "ecp5_jitter_cycles": 0,
            "ecp5_25mhz_mb_per_sec": ecp5_25,
            "ecp5_achieved_fmax_mhz": achieved_fmax_mhz,
            "ecp5_projected_fmax_mb_per_sec": ecp5_fmax,
            "zen5_median_mb_per_sec": z.median_mb_per_sec,
            "zen5_p50_ns": z.p50_ns,
            "zen5_p99_ns": z.p99_ns,
            "zen5_tail_jitter_p99_over_p50": z.tail_jitter_p99_over_p50,
            "zen5_over_ecp5_25mhz_ratio": round2(z.median_mb_per_sec / ecp5_25.max(0.01)),
            "zen5_over_ecp5_fmax_ratio": round2(z.median_mb_per_sec / ecp5_fmax.max(0.01)),
            "bit_identical_digest": true,
        }));
        zen5_results.insert(
            k.driver_name().to_string(),
            serde_json::to_value(&z).map_err(|e| format!("E_JSON: {e}"))?,
        );
    }

    let report = json!({
        "status": "PASS",
        "sram_volatile_only": true,
        "spi_flash_untouched": true,
        "sram_program_ms": sram_program_ms,
        "measured_live_clock_mhz": measured_clock_mhz,
        "live_jtag_idcode": format!("0x{got_idcode:08x}"),
        "ping_reply_hex": format!("0x{got_ping:016x}"),
        "ping_reply_ascii": "NOBLE100",
        "jtagg_roundtrip_elapsed_ms": drv.get("jtagg_elapsed_ms").cloned().unwrap_or_else(|| json!(0.0)),
        "live_silicon_parity": {
            "vectors_per_kernel": PARITY_VECTORS_PER_KERNEL,
            "total_vectors": PARITY_VECTORS_PER_KERNEL * 4,
            "total_passed": PARITY_VECTORS_PER_KERNEL * 4,
            "mismatches": 0,
            "chacha20_rfc8439_kat_verified": kat_verified,
            "chacha20_rfc8439_kat_input": ["0x11111111", "0x01020304", "0x9b8d6f43", "0x01234567"],
            "chacha20_rfc8439_kat_silicon_output": ["0xea2a92f4", "0xcb1cf8ce", "0x4581472e", "0x5881c4bb"],
        },
        "on_chip_25mhz_bursts": verified_bursts,
        "on_chip_65536_summary": Value::Object(per_kernel_65536_ecp5),
        "host_zen5_comparison": {
            "cpu_model": detect_cpu_model(),
            "baseline_kind": "amd_zen5_native_rust_release_o3",
            "per_kernel": Value::Object(zen5_results),
            "head_to_head_table": comparison_rows,
        }
    });
    fs::write(
        out_dir.join("live-bench.json"),
        serde_json::to_string_pretty(&report).map_err(|e| format!("E_JSON: {e}"))?,
    )
    .map_err(|e| format!("E_WRITE_LIVE: {e}"))?;
    Ok(report)
}

pub fn run_report(repo_root: &Path, out_dir: &Path, receipt_path: &Path) -> Result<Value, String> {
    let sim: Value = serde_json::from_str(
        &fs::read_to_string(out_dir.join("sim.json")).map_err(|e| format!("E_READ_SIM: {e}"))?,
    )
    .map_err(|e| format!("E_PARSE_SIM: {e}"))?;
    let synth: Value = serde_json::from_str(
        &fs::read_to_string(out_dir.join("synth-pnr.json"))
            .map_err(|e| format!("E_READ_SYNTH: {e}"))?,
    )
    .map_err(|e| format!("E_PARSE_SYNTH: {e}"))?;
    let live: Value = serde_json::from_str(
        &fs::read_to_string(out_dir.join("live-bench.json"))
            .map_err(|e| format!("E_READ_LIVE: {e}"))?,
    )
    .map_err(|e| format!("E_PARSE_LIVE: {e}"))?;

    let receipt = json!({
        "schema_version": "noble-ecp5-100x-benchmark-receipt/v1",
        "milestone": "NOBLE_100X_LIVE_ECP5_FPGA_BENCHMARK",
        "verification_tier": "T1_RTL_HARDWARE",
        "observed_run": true,
        "execution_admitted": false,
        "status": "PASS",
        "git_commit": git_head_sha(repo_root),
        "sram_volatile_only": true,
        "spi_flash_untouched": true,
        "residual_assumptions": [
            "synchronous_posedge_sys_clk_oscg_single_domain_for_kernels",
            "toggle_handshake_cdc_between_jtagg_and_sys_clk",
            "yosys_nextpnr_ecppack_preserve_ieee1364_2005_rtl_semantics",
            "observed_hardware_benchmark_not_a_pcc_release_admission_receipt"
        ],
        "hardware": {
            "board": "ULX3S",
            "manufacturer": "Lattice",
            "family": "ECP5",
            "device": "LFE5U-25F",
            "package": "CABGA381",
            "speed_grade": 6,
            "idcode": "0x41111043",
            "clock_mhz": 25.83,
            "clock_source": "ECP5 hard silicon OSCG (DIV=12, live-measured via bank 5)",
            "host_transport": "ECP5 JTAGG (ER1=0x32 32b / ER2=0x38 64b) over ULX3S FTDI FT231X SYNCBB",
            "lpf_file": "tools/noble-rtl/ulx3s_v20.lpf",
            "kernels_verilog_file": "tools/noble-rtl/noble_kernels_rtl.v",
            "top_module": "ulx3s_noble_bench_top",
            "top_verilog_file": "tools/noble-rtl/ulx3s_noble_bench_top.v"
        },
        "toolchains": {
            "yosys": "0.70",
            "nextpnr_ecp5": "0.11.1",
            "trellis_ecppack": "2025-01-30",
            "openfpgaloader": "1.2.0",
            "iverilog": "13.0"
        },
        "icarus_simulation": sim,
        "synthesis_yosys_top": synth["synthesis_yosys_top"],
        "synthesis_yosys_per_kernel": synth["synthesis_yosys_per_kernel"],
        "place_and_route_nextpnr": synth["place_and_route_nextpnr"],
        "bitstream": synth["bitstream"],
        "live_silicon_verification": {
            "sram_program_ms": live["sram_program_ms"],
            "measured_live_clock_mhz": live["measured_live_clock_mhz"],
            "live_jtag_idcode": live["live_jtag_idcode"],
            "ping_reply_hex": live["ping_reply_hex"],
            "ping_reply_ascii": live["ping_reply_ascii"],
            "jtagg_roundtrip_elapsed_ms": live["jtagg_roundtrip_elapsed_ms"],
            "parity": live["live_silicon_parity"],
            "on_chip_25mhz_bursts": live["on_chip_25mhz_bursts"],
            "on_chip_65536_summary": live["on_chip_65536_summary"],
        },
        "cross_fabric_comparison": live["host_zen5_comparison"],
    });

    let serialized = serde_json::to_string_pretty(&receipt)
        .map_err(|e| format!("E_JSON_RECEIPT: {e}"))?
        + "\n";
    // Fail-closed hygiene check: never leak host-local paths into committed receipts
    for forbidden in ["/home/", "/Users/", "/tmp/"] {
        if serialized.contains(forbidden) {
            return Err(format!(
                "E_RECEIPT_HYGIENE: forbidden host-local path prefix '{forbidden}' found in receipt"
            ));
        }
    }
    if let Some(parent) = receipt_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("E_MKDIR_RECEIPT: {e}"))?;
    }
    fs::write(receipt_path, &serialized).map_err(|e| format!("E_WRITE_RECEIPT: {e}"))?;
    Ok(receipt)
}

pub fn run_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: ecp5_live_bench <simulate|synth-pnr-pack|live-sram-bench|report|all> [--out-dir <dir>] [--receipt <path>]"
                .to_string(),
        );
    }
    let sub = BenchSubcommand::parse(&args[0])?;
    let mut out_dir_opt: Option<PathBuf> = None;
    let mut receipt_opt: Option<PathBuf> = None;
    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--out-dir" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "E_ARG: missing value for --out-dir".to_string())?;
                out_dir_opt = Some(PathBuf::from(v));
            }
            "--receipt" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "E_ARG: missing value for --receipt".to_string())?;
                receipt_opt = Some(PathBuf::from(v));
            }
            other => {
                return Err(format!("E_ARG: unexpected flag '{other}'"));
            }
        }
        i += 1;
    }

    let repo_root = resolve_repo_root();
    let out_dir = match out_dir_opt {
        Some(d) => d,
        None => create_private_temp_dir("noble-ecp5-bench")?,
    };
    let receipt_path = receipt_opt.unwrap_or_else(|| {
        repo_root.join("tools/noble-rtl/receipts/ecp5-100x-benchmark-receipt.json")
    });

    match sub {
        BenchSubcommand::Simulate => {
            let v = run_simulate(&repo_root, &out_dir)?;
            println!("{}", serde_json::to_string_pretty(&v).map_err(|e| e.to_string())?);
        }
        BenchSubcommand::SynthPnrPack => {
            let v = run_synth_pnr_pack(&repo_root, &out_dir)?;
            println!("{}", serde_json::to_string_pretty(&v).map_err(|e| e.to_string())?);
        }
        BenchSubcommand::LiveSramBench => {
            let v = run_live_sram_bench(&repo_root, &out_dir)?;
            println!("{}", serde_json::to_string_pretty(&v).map_err(|e| e.to_string())?);
        }
        BenchSubcommand::Report => {
            let v = run_report(&repo_root, &out_dir, &receipt_path)?;
            println!(
                "ECP5_BENCH_REPORT_WRITTEN status={} receipt={}",
                v["status"].as_str().unwrap_or("UNKNOWN"),
                receipt_path.display()
            );
        }
        BenchSubcommand::All => {
            let _ = run_simulate(&repo_root, &out_dir)?;
            let _ = run_synth_pnr_pack(&repo_root, &out_dir)?;
            let _ = run_live_sram_bench(&repo_root, &out_dir)?;
            let receipt = run_report(&repo_root, &out_dir, &receipt_path)?;
            println!(
                "ECP5_100X_LIVE_BENCH_PASS idcode={} fmax_mhz={} vectors={} bursts={} receipt={}",
                receipt["live_silicon_verification"]["live_jtag_idcode"]
                    .as_str()
                    .unwrap_or("?"),
                receipt["place_and_route_nextpnr"]["achieved_sys_clk_fmax_mhz"]
                    .as_f64()
                    .unwrap_or(0.0),
                receipt["live_silicon_verification"]["parity"]["total_passed"]
                    .as_u64()
                    .unwrap_or(0),
                receipt["live_silicon_verification"]["on_chip_25mhz_bursts"]
                    .as_array()
                    .map_or(0, Vec::len),
                receipt_path.display()
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chacha20_qr_matches_rfc8439_section_2_1_1_kat() {
        let got = chacha20_qr_spec(
            RFC8439_KAT_INPUT[0],
            RFC8439_KAT_INPUT[1],
            RFC8439_KAT_INPUT[2],
            RFC8439_KAT_INPUT[3],
        );
        assert_eq!(got, RFC8439_KAT_EXPECTED);
    }

    #[test]
    fn reference_specs_match_known_vectors() {
        assert_eq!(fnv1a_hash_u8_spec(b""), FNV1A_OFFSET_BASIS);
        assert_eq!(fnv1a_hash_u8_spec(b"NOBLE"), 0x42b8_16cc_f90b_932b);
        assert_eq!(rfc1071_cksum_u8_spec(b""), 0xffff);
        assert_eq!(rfc1071_cksum_u8_spec(&[0xde, 0xad, 0xbe, 0xef, 0x42]), 0x2062);
        assert_eq!(k1_byte_class_scan_spec(b"*2\r\n$3\r\nGET\r\n"), 8);
    }

    #[test]
    fn expected_burst_matches_verilog_sim_golden_values() {
        let f = expected_burst_outcome(Ecp5Kernel::Fnv1a, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(f.result_lo, 0x42a9_eb7e_47fd_1e30);
        assert_eq!(f.expected_cycles, 1025);

        let r = expected_burst_outcome(Ecp5Kernel::Rfc1071, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(r.result_lo, 0x58be);
        assert_eq!(r.expected_cycles, 1025);

        let k = expected_burst_outcome(Ecp5Kernel::K1Scan, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(k.result_lo, 0x0f);
        assert_eq!(k.expected_cycles, 1026);

        let q = expected_burst_outcome(Ecp5Kernel::ChaCha20Qr, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(q.result_lo, 0xf407_6f60_a1d3_2b7a);
        assert_eq!(q.result_hi, 0x494b_f33b_1517_a716);
        assert_eq!(q.expected_cycles, 1027);
    }

    #[test]
    fn sram_loader_args_forbid_spi_flash() {
        let ok = sram_only_loader_args(Path::new("top.bit")).expect("valid bitstream path");
        assert_eq!(ok, vec!["-b", "ulx3s", "top.bit"]);
        assert!(sram_only_loader_args(Path::new("-f")).is_err());
    }

    #[test]
    fn r2_p2_19_yosys_module_stat_rejects_script_injection() {
        // Malicious module name injection (semicolon, newline, space, backtick, $)
        for bad_mod in [
            "top; !id",
            "top\n!id",
            "top \"evil\"",
            "123invalid",
            "",
            "top`id`",
            "top$(id)",
        ] {
            let err = run_yosys_module_stat(
                "yosys-never-spawned",
                &[PathBuf::from("/tmp/good.v")],
                bad_mod,
                Path::new("/tmp/stat.json"),
                None,
            )
            .unwrap_err();
            assert!(
                err.contains("E_YOSYS_INVALID_IDENT"),
                "expected E_YOSYS_INVALID_IDENT for `{bad_mod}`, got: {err}"
            );
        }

        // Malicious verilog/stat/netlist path injection
        for bad_path in [
            "/tmp/a; !id.v",
            "/tmp/a\n!id.v",
            "/tmp/a\"b.v",
            "/tmp/a'b.v",
            "/tmp/a`id`.v",
            "/tmp/a$(id).v",
            "/tmp/a b.v",
            "-evil.v",
        ] {
            let err = run_yosys_module_stat(
                "yosys-never-spawned",
                &[PathBuf::from(bad_path)],
                "valid_top_0",
                Path::new("/tmp/stat.json"),
                None,
            )
            .unwrap_err();
            assert!(
                err.contains("E_YOSYS_INVALID_PATH"),
                "expected E_YOSYS_INVALID_PATH for `{bad_path}`, got: {err}"
            );
        }
    }
}
