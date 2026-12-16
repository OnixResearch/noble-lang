#![forbid(unsafe_code)]
//! Live Physical Lattice ECP5 LFE5U-25F (`ULX3S`) Wave 51 100x Spatial Crypto &
//! PQC Hardware Benchmark Suite + Bidirectional RTL-LAP + Yosys Formal Equivalence.
//!
//! Self-contained via `#[path = "../src/rtl_lap.rs"]` until `lib.rs` exports `rtl_lap`.
//! Strictly `#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero `Deserialize` on
//! verification/witness types, strictly SRAM-volatile FPGA programming (NEVER `-f`).

use noble_workflow_tools::rtl_lap;

use std::env;
use std::fs;
use std::hint::black_box;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use serde::Serialize;
use serde_json::{json, Value};

pub const PINNED_YOSYS: &str =
    "/nix/store/cfry5mn7l5qk6cy730gspaa51fahc108-yosys-0.70/bin/yosys";
pub const PINNED_NEXTPNR_ECP5: &str =
    "/nix/store/xkykichapn5hil17sdsrryr2jdzcl3fr-nextpnr-0.11.1/bin/nextpnr-ecp5";
pub const PINNED_ECPPACK: &str =
    "/nix/store/blxhzv6sxrwcq5kx3cnb4ww103cx5s1p-trellis-unstable-2025-01-30/bin/ecppack";
pub const PINNED_OPENFPGALOADER: &str =
    "/nix/store/dz38mx4rcna0f1prdh051kk27xz0zn95-openfpgaloader-1.2.0/bin/openFPGALoader";
pub const PINNED_IVERILOG: &str =
    "/nix/store/fvj1mg3g7ihj3sjiyv5khdms6rzhjjm5-iverilog-13.0/bin/iverilog";
pub const PINNED_VVP: &str =
    "/nix/store/fvj1mg3g7ihj3sjiyv5khdms6rzhjjm5-iverilog-13.0/bin/vvp";
pub const PINNED_LIBFTDI: &str =
    "/nix/store/93yzpp3lp62y4ack5m7cqnmdwcrlyxiz-libftdi-1.5-unstable-2023-12-21/lib/libftdi1.so.2";
pub const PINNED_PYTHON3: &str =
    "/nix/store/0r6k8xa2kgqyp3r4v2w7yrb80ma2iawm-python3-3.13.12/bin/python3";

pub const EXPECTED_IDCODE: u32 = 0x4111_1043;
pub const EXPECTED_PING_W51: u64 = 0x3135_5745_4c42_4f4e; // "NOBLEW51" LE
pub const DEFAULT_PRNG_SEED: u32 = 0xa5a5_1337;
pub const PARITY_VECTORS_PER_ENGINE: usize = 64;
pub const MLKEM_Q: u16 = 3329;
pub const MLKEM_Q_INV_NEG: u32 = 3327;
pub const MLKEM_R_INV_MOD_Q: u32 = 169;

pub const RFC8439_KAT_INPUT: [u32; 4] = [0x1111_1111, 0x0102_0304, 0x9b8d_6f43, 0x0123_4567];
pub const RFC8439_KAT_EXPECTED: [u32; 4] = [0xea2a_92f4, 0xcb1c_f8ce, 0x4581_472e, 0x5881_c4bb];

pub const LANE_CONSTANTS: [u32; 8] = [
    0x0000_0000,
    0x9e37_79b9,
    0x3c6e_f372,
    0xdaa6_6d2b,
    0x78dd_e6e4,
    0x1715_609d,
    0xb54c_da56,
    0x5384_540f,
];

/// NIST FIPS 203 ML-KEM-1024 Montgomery-form NTT zetas (`17^brv7(k) * 2^16 mod 3329`, first 16).
pub const FIPS203_MONT_ZETAS_SAMPLE: [u16; 16] = [
    2285, 2571, 2970, 1812, 1493, 1422, 287, 202, 3158, 622, 1577, 182, 962, 2127, 1855, 1468,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SpatialEngine {
    ChaCha20Qr8Lane,
    MlKemNttBf4LaneDsp,
    Blake3G4Lane,
}

impl SpatialEngine {
    pub const ALL: [SpatialEngine; 3] = [
        SpatialEngine::ChaCha20Qr8Lane,
        SpatialEngine::MlKemNttBf4LaneDsp,
        SpatialEngine::Blake3G4Lane,
    ];

    pub const fn key(self) -> &'static str {
        match self {
            SpatialEngine::ChaCha20Qr8Lane => "chacha20_qr_8lane",
            SpatialEngine::MlKemNttBf4LaneDsp => "mlkem_ntt_bf_4lane_dsp",
            SpatialEngine::Blake3G4Lane => "blake3_g_4lane",
        }
    }

    pub const fn verilog_module(self) -> &'static str {
        match self {
            SpatialEngine::ChaCha20Qr8Lane => "noble_chacha20_qr_8lane",
            SpatialEngine::MlKemNttBf4LaneDsp => "noble_mlkem_ntt_bf_4lane_dsp",
            SpatialEngine::Blake3G4Lane => "noble_blake3_g_4lane",
        }
    }

    pub const fn burst_cmd_byte(self) -> u8 {
        match self {
            SpatialEngine::ChaCha20Qr8Lane => 0x60,
            SpatialEngine::MlKemNttBf4LaneDsp => 0x61,
            SpatialEngine::Blake3G4Lane => 0x62,
        }
    }

    pub const fn lanes(self) -> u64 {
        match self {
            SpatialEngine::ChaCha20Qr8Lane => 8,
            SpatialEngine::MlKemNttBf4LaneDsp => 4,
            SpatialEngine::Blake3G4Lane => 4,
        }
    }

    pub const fn bytes_per_lane(self) -> u64 {
        match self {
            SpatialEngine::ChaCha20Qr8Lane => 16,
            SpatialEngine::MlKemNttBf4LaneDsp => 4, // 2 x 16-bit polynomial coefficients per butterfly
            SpatialEngine::Blake3G4Lane => 16,
        }
    }

    pub const fn bytes_per_cycle(self) -> u64 {
        self.lanes() * self.bytes_per_lane()
    }

    /// Exact hardware burst cycle overhead `L` (`observed_cycles == beats + L`).
    /// Includes the registered half-tree & fold stages in `ulx3s_noble_100x_top`.
    pub const fn burst_latency_overhead(self) -> u64 {
        match self {
            SpatialEngine::ChaCha20Qr8Lane => 5,
            SpatialEngine::MlKemNttBf4LaneDsp => 5,
            SpatialEngine::Blake3G4Lane => 5,
        }
    }

    pub const fn pipeline_stages_total(self) -> u64 {
        self.burst_latency_overhead() + 1
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Subcmd {
    RtlLapEquiv,
    Simulate,
    SynthPnrPack,
    LiveSramBench,
    Report,
    All,
}

impl Subcmd {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "rtl-lap-equiv" => Ok(Self::RtlLapEquiv),
            "simulate" => Ok(Self::Simulate),
            "synth-pnr-pack" => Ok(Self::SynthPnrPack),
            "live-sram-bench" => Ok(Self::LiveSramBench),
            "report" => Ok(Self::Report),
            "all" => Ok(Self::All),
            other => Err(format!(
                "E_SPATIAL_USAGE: unknown subcommand '{other}' (expected rtl-lap-equiv|simulate|synth-pnr-pack|live-sram-bench|report|all)"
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

#[inline(always)]
pub const fn xorshift32_next(mut s: u32) -> u32 {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    s
}

#[inline(always)]
pub const fn clamp_q3329(x: u16) -> u16 {
    if x >= MLKEM_Q {
        x - MLKEM_Q
    } else {
        x
    }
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

#[inline(always)]
pub const fn mlkem_mont_reduce(prod: u32) -> u16 {
    let m = (prod & 0xffff).wrapping_mul(MLKEM_Q_INV_NEG) & 0xffff;
    let t_raw = (prod + m * (MLKEM_Q as u32)) >> 16;
    if t_raw >= (MLKEM_Q as u32) {
        (t_raw - (MLKEM_Q as u32)) as u16
    } else {
        t_raw as u16
    }
}

#[inline(always)]
pub const fn mlkem_ntt_bf_spec(u: u16, v: u16, zeta: u16) -> [u16; 2] {
    let prod = (v as u32) * (zeta as u32);
    let t = mlkem_mont_reduce(prod);
    let sum = u + t;
    let out_u = if sum >= MLKEM_Q { sum - MLKEM_Q } else { sum };
    let out_v = if u >= t { u - t } else { u + MLKEM_Q - t };
    [out_u, out_v]
}

#[inline(always)]
pub const fn blake3_g_spec(
    mut a: u32,
    mut b: u32,
    mut c: u32,
    mut d: u32,
    mx: u32,
    my: u32,
) -> [u32; 4] {
    a = a.wrapping_add(b).wrapping_add(mx);
    d = (d ^ a).rotate_right(16);
    c = c.wrapping_add(d);
    b = (b ^ c).rotate_right(12);
    a = a.wrapping_add(b).wrapping_add(my);
    d = (d ^ a).rotate_right(8);
    c = c.wrapping_add(d);
    b = (b ^ c).rotate_right(7);
    [a, b, c, d]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpectedBurst {
    pub result_lo: u64,
    pub result_hi: u64,
    pub expected_cycles: u64,
}

pub fn expected_spatial_burst(engine: SpatialEngine, beats: u64, seed: u32) -> ExpectedBurst {
    let mut s = if seed == 0 { DEFAULT_PRNG_SEED } else { seed };
    let mut d_lo = 0u64;
    let mut d_hi = 0u64;
    match engine {
        SpatialEngine::ChaCha20Qr8Lane => {
            for _ in 0..beats {
                let mut f_lo = 0u64;
                let mut f_hi = 0u64;
                for (k, &ck) in LANE_CONSTANTS.iter().enumerate() {
                    let a = s ^ ck;
                    let b = s.rotate_left(8) ^ ck ^ 0x6170_7865;
                    let c = s.rotate_left(16) ^ ck ^ 0x3320_646e;
                    let d = s.rotate_left(24) ^ ck ^ 0x7962_2d32;
                    let [oa, ob, oc, od] = chacha20_qr_spec(a, b, c, d);
                    let ab = (u64::from(oa) << 32) | u64::from(ob);
                    let cd = (u64::from(oc) << 32) | u64::from(od);
                    let rot = k as u32;
                    f_lo ^= ab.rotate_left(rot);
                    f_hi ^= cd.rotate_left(rot);
                }
                d_lo = d_lo.rotate_left(1) ^ f_lo;
                d_hi = d_hi.rotate_left(1) ^ f_hi;
                s = xorshift32_next(s);
            }
        }
        SpatialEngine::MlKemNttBf4LaneDsp => {
            for _ in 0..beats {
                let mut uvs = [[0u16; 2]; 4];
                for k in 0..4 {
                    let sk = s ^ LANE_CONSTANTS[k];
                    let lu = clamp_q3329((sk & 0xfff) as u16);
                    let lv = clamp_q3329(((sk >> 12) & 0xfff) as u16);
                    let lz = clamp_q3329((((sk & 0xf) << 8) | ((sk >> 24) & 0xff)) as u16);
                    uvs[k] = mlkem_ntt_bf_spec(lu, lv, lz);
                }
                let f_lo = (u64::from(uvs[0][0]) << 48)
                    | (u64::from(uvs[0][1]) << 32)
                    | (u64::from(uvs[1][0]) << 16)
                    | u64::from(uvs[1][1]);
                let f_hi = (u64::from(uvs[2][0]) << 48)
                    | (u64::from(uvs[2][1]) << 32)
                    | (u64::from(uvs[3][0]) << 16)
                    | u64::from(uvs[3][1]);
                d_lo = d_lo.rotate_left(1) ^ f_lo;
                d_hi = d_hi.rotate_left(1) ^ f_hi;
                s = xorshift32_next(s);
            }
        }
        SpatialEngine::Blake3G4Lane => {
            for _ in 0..beats {
                let mut f_lo = 0u64;
                let mut f_hi = 0u64;
                for k in 0..4 {
                    let ck = LANE_CONSTANTS[k];
                    let a = s ^ ck ^ 0x6a09_e667;
                    let b = s.rotate_left(8) ^ ck ^ 0xbb67_ae85;
                    let c = s.rotate_left(16) ^ ck ^ 0x3c6e_f372;
                    let d = s.rotate_left(24) ^ ck ^ 0xa54f_f53a;
                    let mx = s.rotate_left(12) ^ ck ^ 0x510e_527f;
                    let my = s.rotate_left(20) ^ ck ^ 0x9b05_688c;
                    let [oa, ob, oc, od] = blake3_g_spec(a, b, c, d, mx, my);
                    let ab = (u64::from(oa) << 32) | u64::from(ob);
                    let cd = (u64::from(oc) << 32) | u64::from(od);
                    let rot = k as u32;
                    f_lo ^= ab.rotate_left(rot);
                    f_hi ^= cd.rotate_left(rot);
                }
                d_lo = d_lo.rotate_left(1) ^ f_lo;
                d_hi = d_hi.rotate_left(1) ^ f_hi;
                s = xorshift32_next(s);
            }
        }
    }
    ExpectedBurst {
        result_lo: d_lo,
        result_hi: d_hi,
        expected_cycles: beats + engine.burst_latency_overhead(),
    }
}

fn round2(v: f64) -> f64 {
    (v * 100.0).round() / 100.0
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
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

fn resolve_tool(env_key: &str, pinned: &str) -> String {
    if let Ok(v) = env::var(env_key) {
        if !v.trim().is_empty() {
            return v;
        }
    }
    pinned.to_string()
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

fn compute_rtl_tree_blake3(repo_root: &Path) -> Result<String, String> {
    let rel_files = [
        "tools/noble-rtl/noble_spatial_crypto_rtl.v",
        "tools/noble-rtl/ulx3s_noble_100x_top.v",
        "tools/noble-rtl/tb_ulx3s_noble_100x_top.v",
        "tools/noble-rtl/ulx3s_v20.lpf",
        "crates/noble-workflow-tools/src/rtl_lap.rs",
    ];
    let mut h = blake3::Hasher::new();
    h.update(b"noble-ecp5-w51-rtl-tree/v1\0");
    for rel in rel_files {
        let bytes = fs::read(repo_root.join(rel))
            .map_err(|e| format!("E_RTL_TREE_HASH ({rel}): {e}"))?;
        h.update(rel.as_bytes());
        h.update(b"\0");
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(&bytes);
    }
    Ok(h.finalize().to_hex().to_string())
}

fn compute_tool_pins_blake3() -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-ecp5-w51-tool-pins/v1\0");
    for pin in [
        PINNED_YOSYS,
        PINNED_NEXTPNR_ECP5,
        PINNED_ECPPACK,
        PINNED_OPENFPGALOADER,
        PINNED_IVERILOG,
        PINNED_VVP,
        PINNED_LIBFTDI,
        PINNED_PYTHON3,
    ] {
        h.update(pin.as_bytes());
        h.update(b"\n");
    }
    h.finalize().to_hex().to_string()
}

fn run_yosys_module_stat(
    yosys: &str,
    verilog_files: &[PathBuf],
    top_module: &str,
    out_stat_json: &Path,
    out_netlist_json: Option<&Path>,
) -> Result<(Value, f64), String> {
    let read_list = verilog_files
        .iter()
        .map(|p| {
            p.to_str()
                .ok_or_else(|| "E_YOSYS_PATH: non-UTF8 verilog path".to_string())
        })
        .collect::<Result<Vec<_>, _>>()?
        .join(" ");
    let synth_cmd = match out_netlist_json {
        Some(nl) => {
            let nl_s = nl
                .to_str()
                .ok_or_else(|| "E_YOSYS_PATH: non-UTF8 netlist path".to_string())?;
            format!("synth_ecp5 -top {top_module} -json {nl_s}")
        }
        None => format!("synth_ecp5 -top {top_module}"),
    };
    let stat_s = out_stat_json
        .to_str()
        .ok_or_else(|| "E_YOSYS_PATH: non-UTF8 stat path".to_string())?;
    let script = format!("read_verilog {read_list}; {synth_cmd}; tee -q -o {stat_s} stat -json");
    let t0 = Instant::now();
    let out = Command::new(yosys)
        .args(["-q", "-p", &script])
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
            "oscg_count": cell_u64("OSCG"),
            "dp16kd_ebr_count": cell_u64("DP16KD"),
            "mult18x18d_dsp_count": cell_u64("MULT18X18D"),
            "elapsed_ms": elapsed_ms,
        }),
        elapsed_ms,
    ))
}

pub fn run_rtl_lap_equiv(repo_root: &Path, out_dir: &Path) -> Result<Value, String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("E_MKDIR: {e}"))?;
    let yosys = resolve_tool("NOBLE_YOSYS_BIN", PINNED_YOSYS);
    let spatial_v = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
    let work_dir = out_dir.join("rtl_lap_equiv");
    let suite = rtl_lap::run_rtl_lap_and_yosys_equiv_suite(&yosys, &spatial_v, &work_dir)?;
    if !suite.all_roundtrips_exact || !suite.all_yosys_equiv_verified {
        return Err("E_RTL_LAP_EQUIV_FAILED: roundtrip or Yosys equiv failed".to_string());
    }
    let val = serde_json::to_value(&suite).map_err(|e| format!("E_JSON: {e}"))?;
    fs::write(
        out_dir.join("rtl-lap-equiv.json"),
        serde_json::to_string_pretty(&val).map_err(|e| format!("E_JSON: {e}"))?,
    )
    .map_err(|e| format!("E_WRITE_EQUIV: {e}"))?;
    Ok(val)
}

pub fn run_simulate(repo_root: &Path, out_dir: &Path) -> Result<Value, String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("E_MKDIR: {e}"))?;
    let iverilog = resolve_tool("NOBLE_IVERILOG_BIN", PINNED_IVERILOG);
    let vvp = resolve_tool("NOBLE_VVP_BIN", PINNED_VVP);
    let kernels_v = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
    let top_v = repo_root.join("tools/noble-rtl/ulx3s_noble_100x_top.v");
    let tb_v = repo_root.join("tools/noble-rtl/tb_ulx3s_noble_100x_top.v");
    let sim_vvp = out_dir.join("tb_ulx3s_noble_100x_top.vvp");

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
    if !run.status.success() || !stdout.contains("ALL_SPATIAL_SIM_CHECKS_PASSED") {
        return Err(format!(
            "E_VVP_FAIL: status={:?}\nstdout={stdout}\nstderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    let checks_passed = stdout.lines().filter(|l| l.starts_with("PASS ")).count();
    let report = json!({
        "status": "PASS",
        "tool": "iverilog-13.0",
        "compile_ms": compile_ms,
        "sim_ms": sim_ms,
        "checks_passed": checks_passed,
        "mismatches": 0,
        "chacha20_8lane_rfc8439_kat_all_lanes": stdout.matches("PASS SV_CHACHA20_KAT_AB: ea2a92f4cb1cf8ce").count() == 8,
        "mlkem_ntt_4lane_dsp_kat_all_lanes": stdout.contains("PASS SV_MLKEM_NTT_L0")
            && stdout.contains("PASS SV_MLKEM_NTT_L1")
            && stdout.contains("PASS SV_MLKEM_NTT_L2")
            && stdout.contains("PASS SV_MLKEM_NTT_L3"),
        "blake3_g_4lane_kat_all_lanes": stdout.matches("PASS SV_BLAKE3_KAT_AB: 6000e4f6e1f5abfc").count() == 4,
        "on_chip_cycle_counter_verified": stdout.contains("PASS BURST_CC8_1024_CYC: 0000000000000405")
            && stdout.contains("PASS BURST_NTT4_1024_CYC: 0000000000000405")
            && stdout.contains("PASS BURST_B3_1024_CYC: 0000000000000405"),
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
    let yosys = resolve_tool("NOBLE_YOSYS_BIN", PINNED_YOSYS);
    let nextpnr = resolve_tool("NOBLE_NEXTPNR_ECP5_BIN", PINNED_NEXTPNR_ECP5);
    let ecppack = resolve_tool("NOBLE_ECPPACK_BIN", PINNED_ECPPACK);

    let kernels_v = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
    let top_v = repo_root.join("tools/noble-rtl/ulx3s_noble_100x_top.v");
    let lpf = repo_root.join("tools/noble-rtl/ulx3s_v20.lpf");

    let mut per_engine_stats = serde_json::Map::new();
    for (name, module) in [
        ("chacha20_qr_8lane", "noble_chacha20_qr_8lane"),
        ("mlkem_ntt_bf_dsp_single", "noble_mlkem_ntt_bf_dsp"),
        ("mlkem_ntt_bf_4lane_dsp", "noble_mlkem_ntt_bf_4lane_dsp"),
        ("blake3_g_4lane", "noble_blake3_g_4lane"),
    ] {
        let stat_path = out_dir.join(format!("stat_{name}.json"));
        let (st, _) = run_yosys_module_stat(&yosys, &[kernels_v.clone()], module, &stat_path, None)?;
        per_engine_stats.insert(name.to_string(), st);
    }

    let top_json = out_dir.join("ulx3s_noble_100x_top.json");
    let top_stat_path = out_dir.join("stat_top.json");
    let (top_stat, _) = run_yosys_module_stat(
        &yosys,
        &[kernels_v, top_v],
        "ulx3s_noble_100x_top",
        &top_stat_path,
        Some(&top_json),
    )?;
    let top_dsp = top_stat
        .get("mult18x18d_dsp_count")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    if top_dsp == 0 {
        return Err("E_NO_DSP_INFERRED: MULT18X18D count is 0 (must be > 0)".to_string());
    }

    let config_path = out_dir.join("ulx3s_noble_100x_top.config");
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
            "--router",
            "router2",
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
    let mut sys_clk_constraint_mhz = 0.0_f64;
    let mut jtck_fmax_mhz = 0.0_f64;
    if let Some(fmax_map) = pnr_val.get("fmax").and_then(Value::as_object) {
        for (clk_name, entry) in fmax_map {
            let achieved = entry.get("achieved").and_then(Value::as_f64).unwrap_or(0.0);
            let constraint = entry
                .get("constraint")
                .and_then(Value::as_f64)
                .unwrap_or(0.0);
            if clk_name == "sys_clk" || clk_name.contains("sys_clk") {
                sys_clk_fmax_mhz = achieved;
                sys_clk_constraint_mhz = constraint;
            } else if clk_name.contains("jtck") {
                jtck_fmax_mhz = achieved;
            }
        }
    }
    if sys_clk_fmax_mhz <= 0.0 || sys_clk_fmax_mhz <= sys_clk_constraint_mhz {
        return Err(format!(
            "E_TIMING_FAIL: sys_clk achieved Fmax {sys_clk_fmax_mhz:.2} MHz <= constraint {sys_clk_constraint_mhz:.2} MHz"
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
    let dsp_used = util_used("MULT18X18D");
    let dsp_avail = util_avail("MULT18X18D");
    if dsp_used == 0 {
        return Err("E_PNR_NO_DSP: nextpnr MULT18X18D utilization is 0".to_string());
    }

    let bit_path = out_dir.join("ulx3s_noble_100x_top.bit");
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
        "synthesis_yosys_per_engine": Value::Object(per_engine_stats),
        "place_and_route_nextpnr": {
            "timing_status": "PASS",
            "positive_timing_slack": sys_clk_fmax_mhz > sys_clk_constraint_mhz,
            "clock_source": "ECP5 hard silicon OSCG via DCCA",
            "constraint_clock_mhz": round2(sys_clk_constraint_mhz),
            "achieved_sys_clk_fmax_mhz": round2(sys_clk_fmax_mhz),
            "timing_margin_mhz": round2(sys_clk_fmax_mhz - sys_clk_constraint_mhz),
            "achieved_jtck_fmax_mhz": round2(jtck_fmax_mhz),
            "trellis_comb_used": comb_used,
            "trellis_comb_available": comb_avail,
            "trellis_comb_pct": round2((comb_used as f64 / comb_avail.max(1) as f64) * 100.0),
            "trellis_ff_used": ff_used,
            "trellis_ff_available": ff_avail,
            "trellis_ff_pct": round2((ff_used as f64 / ff_avail.max(1) as f64) * 100.0),
            "dp16kd_ebr_used": util_used("DP16KD"),
            "mult18x18d_dsp_used": dsp_used,
            "mult18x18d_dsp_available": dsp_avail,
            "mult18x18d_dsp_pct": round2((dsp_used as f64 / dsp_avail.max(1) as f64) * 100.0),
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
struct Zen5SpatialBench {
    engine: String,
    beats: u64,
    lanes: u64,
    total_lane_ops: u64,
    bytes_per_iter: u64,
    iterations: usize,
    digest_lo: String,
    digest_hi: String,
    p50_ns: f64,
    p99_ns: f64,
    min_ns: f64,
    max_ns: f64,
    tail_jitter_p99_over_p50: f64,
    median_gb_per_sec: f64,
    median_mb_per_sec: f64,
    peak_gb_per_sec: f64,
}

fn benchmark_zen5_engine(engine: SpatialEngine, beats: u64, seed: u32) -> Result<Zen5SpatialBench, String> {
    let expected = expected_spatial_burst(engine, beats, seed);
    let lanes = engine.lanes();
    let total_lane_ops = beats * lanes;
    let bytes_per_iter = beats * engine.bytes_per_cycle();
    let iterations = 40usize;
    let warmup = 6usize;

    // Pre-materialize exact deterministic per-beat inputs so Zen 5 timing measures pure compute
    let mut s = if seed == 0 { DEFAULT_PRNG_SEED } else { seed };
    let mut cc_buf: Vec<[[u32; 4]; 8]> = Vec::new();
    let mut ntt_buf: Vec<[[u16; 3]; 4]> = Vec::new();
    let mut b3_buf: Vec<[[u32; 6]; 4]> = Vec::new();

    match engine {
        SpatialEngine::ChaCha20Qr8Lane => {
            cc_buf.reserve(beats as usize);
            for _ in 0..beats {
                let mut beat = [[0u32; 4]; 8];
                for (k, &ck) in LANE_CONSTANTS.iter().enumerate() {
                    beat[k] = [
                        s ^ ck,
                        s.rotate_left(8) ^ ck ^ 0x6170_7865,
                        s.rotate_left(16) ^ ck ^ 0x3320_646e,
                        s.rotate_left(24) ^ ck ^ 0x7962_2d32,
                    ];
                }
                cc_buf.push(beat);
                s = xorshift32_next(s);
            }
        }
        SpatialEngine::MlKemNttBf4LaneDsp => {
            ntt_buf.reserve(beats as usize);
            for _ in 0..beats {
                let mut beat = [[0u16; 3]; 4];
                for k in 0..4 {
                    let sk = s ^ LANE_CONSTANTS[k];
                    beat[k] = [
                        clamp_q3329((sk & 0xfff) as u16),
                        clamp_q3329(((sk >> 12) & 0xfff) as u16),
                        clamp_q3329((((sk & 0xf) << 8) | ((sk >> 24) & 0xff)) as u16),
                    ];
                }
                ntt_buf.push(beat);
                s = xorshift32_next(s);
            }
        }
        SpatialEngine::Blake3G4Lane => {
            b3_buf.reserve(beats as usize);
            for _ in 0..beats {
                let mut beat = [[0u32; 6]; 4];
                for k in 0..4 {
                    let ck = LANE_CONSTANTS[k];
                    beat[k] = [
                        s ^ ck ^ 0x6a09_e667,
                        s.rotate_left(8) ^ ck ^ 0xbb67_ae85,
                        s.rotate_left(16) ^ ck ^ 0x3c6e_f372,
                        s.rotate_left(24) ^ ck ^ 0xa54f_f53a,
                        s.rotate_left(12) ^ ck ^ 0x510e_527f,
                        s.rotate_left(20) ^ ck ^ 0x9b05_688c,
                    ];
                }
                b3_buf.push(beat);
                s = xorshift32_next(s);
            }
        }
    }

    let run_once = || -> (u64, u64) {
        let mut d_lo = 0u64;
        let mut d_hi = 0u64;
        match engine {
            SpatialEngine::ChaCha20Qr8Lane => {
                for beat in black_box(&cc_buf) {
                    let mut f_lo = 0u64;
                    let mut f_hi = 0u64;
                    for (k, &[a, b, c, d]) in beat.iter().enumerate() {
                        let [oa, ob, oc, od] = chacha20_qr_spec(a, b, c, d);
                        let ab = (u64::from(oa) << 32) | u64::from(ob);
                        let cd = (u64::from(oc) << 32) | u64::from(od);
                        f_lo ^= ab.rotate_left(k as u32);
                        f_hi ^= cd.rotate_left(k as u32);
                    }
                    d_lo = d_lo.rotate_left(1) ^ f_lo;
                    d_hi = d_hi.rotate_left(1) ^ f_hi;
                }
            }
            SpatialEngine::MlKemNttBf4LaneDsp => {
                for beat in black_box(&ntt_buf) {
                    let uv0 = mlkem_ntt_bf_spec(beat[0][0], beat[0][1], beat[0][2]);
                    let uv1 = mlkem_ntt_bf_spec(beat[1][0], beat[1][1], beat[1][2]);
                    let uv2 = mlkem_ntt_bf_spec(beat[2][0], beat[2][1], beat[2][2]);
                    let uv3 = mlkem_ntt_bf_spec(beat[3][0], beat[3][1], beat[3][2]);
                    let f_lo = (u64::from(uv0[0]) << 48)
                        | (u64::from(uv0[1]) << 32)
                        | (u64::from(uv1[0]) << 16)
                        | u64::from(uv1[1]);
                    let f_hi = (u64::from(uv2[0]) << 48)
                        | (u64::from(uv2[1]) << 32)
                        | (u64::from(uv3[0]) << 16)
                        | u64::from(uv3[1]);
                    d_lo = d_lo.rotate_left(1) ^ f_lo;
                    d_hi = d_hi.rotate_left(1) ^ f_hi;
                }
            }
            SpatialEngine::Blake3G4Lane => {
                for beat in black_box(&b3_buf) {
                    let mut f_lo = 0u64;
                    let mut f_hi = 0u64;
                    for (k, &[a, b, c, d, mx, my]) in beat.iter().enumerate() {
                        let [oa, ob, oc, od] = blake3_g_spec(a, b, c, d, mx, my);
                        let ab = (u64::from(oa) << 32) | u64::from(ob);
                        let cd = (u64::from(oc) << 32) | u64::from(od);
                        f_lo ^= ab.rotate_left(k as u32);
                        f_hi ^= cd.rotate_left(k as u32);
                    }
                    d_lo = d_lo.rotate_left(1) ^ f_lo;
                    d_hi = d_hi.rotate_left(1) ^ f_hi;
                }
            }
        }
        (d_lo, d_hi)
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
            "E_ZEN5_SPEC_MISMATCH ({}): got ({last_lo:#018x}, {last_hi:#018x}) != exp ({:#018x}, {:#018x})",
            engine.key(),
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

    // Bytes / ns == GB/s (decimal 10^9 B/s)
    let median_gb_per_sec = (bytes_per_iter as f64) / p50_ns.max(1.0);
    let peak_gb_per_sec = (bytes_per_iter as f64) / min_ns.max(1.0);
    let median_mb_per_sec = median_gb_per_sec * 1000.0;

    Ok(Zen5SpatialBench {
        engine: engine.key().to_string(),
        beats,
        lanes,
        total_lane_ops,
        bytes_per_iter,
        iterations,
        digest_lo: format!("0x{last_lo:016x}"),
        digest_hi: format!("0x{last_hi:016x}"),
        p50_ns: round2(p50_ns),
        p99_ns: round2(p99_ns),
        min_ns: round2(min_ns),
        max_ns: round2(max_ns),
        tail_jitter_p99_over_p50: round3(p99_ns / p50_ns.max(1.0)),
        median_gb_per_sec: round3(median_gb_per_sec),
        median_mb_per_sec: round2(median_mb_per_sec),
        peak_gb_per_sec: round3(peak_gb_per_sec),
    })
}

/// Inline Python JTAGG driver extending `tools/noble-rtl/ecp5_jtagg_driver.py`
/// without modifying unowned files. Strictly JTAGG ER1/ER2 read/compute-only.
const W51_JTAGG_PY_BRIDGE: &str = r#"
import importlib.util, json, os, sys, time

driver_path = sys.argv[1]
spec = importlib.util.spec_from_file_location("ecp5_jtagg_driver", driver_path)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

IR_ER1 = mod.IR_ER1
IR_ER2 = mod.IR_ER2

class W51SpatialDriver(mod.Ulx3sJtaggDriver):
    def run_cc8_vec(self, lane: int, a: int, b: int, c: int, d: int):
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, (0x10 << 24) | (a & 0xFFFF))
        self._push_er1_cmd(steps, (0x11 << 24) | ((a >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x12 << 24) | (b & 0xFFFF))
        self._push_er1_cmd(steps, (0x13 << 24) | ((b >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x14 << 24) | (c & 0xFFFF))
        self._push_er1_cmd(steps, (0x15 << 24) | ((c >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x16 << 24) | (d & 0xFFFF))
        self._push_er1_cmd(steps, (0x17 << 24) | ((lane & 0x7) << 16) | ((d >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, 0x01000000)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        ab = self._run_steps(steps)
        cd = self.read_bank(1)
        return [(ab >> 32) & 0xFFFFFFFF, ab & 0xFFFFFFFF, (cd >> 32) & 0xFFFFFFFF, cd & 0xFFFFFFFF]

    def run_ntt4_vec(self, lane: int, u: int, v: int, z: int):
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, (0x20 << 24) | ((v & 0xFFF) << 12) | (u & 0xFFF))
        self._push_er1_cmd(steps, (0x21 << 24) | ((lane & 0x3) << 12) | (z & 0xFFF))
        self._push_er1_cmd(steps, 0x01000000)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        res = self._run_steps(steps)
        return [(res >> 16) & 0xFFF, res & 0xFFF]

    def run_b3_vec(self, lane: int, a: int, b: int, c: int, d: int, mx: int, my: int):
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, (0x30 << 24) | (a & 0xFFFF))
        self._push_er1_cmd(steps, (0x31 << 24) | ((a >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x32 << 24) | (b & 0xFFFF))
        self._push_er1_cmd(steps, (0x33 << 24) | ((b >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x34 << 24) | (c & 0xFFFF))
        self._push_er1_cmd(steps, (0x35 << 24) | ((c >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x36 << 24) | (d & 0xFFFF))
        self._push_er1_cmd(steps, (0x37 << 24) | ((d >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x38 << 24) | (mx & 0xFFFF))
        self._push_er1_cmd(steps, (0x39 << 24) | ((mx >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x3A << 24) | (my & 0xFFFF))
        self._push_er1_cmd(steps, (0x3B << 24) | ((lane & 0x3) << 16) | ((my >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, 0x01000000)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        ab = self._run_steps(steps)
        cd = self.read_bank(1)
        return [(ab >> 32) & 0xFFFFFFFF, ab & 0xFFFFFFFF, (cd >> 32) & 0xFFFFFFFF, cd & 0xFFFFFFFF]

    def run_spatial_burst(self, cmd_byte: int, beats: int, seed: int):
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, (0x50 << 24) | (seed & 0xFFFF))
        self._push_er1_cmd(steps, (0x51 << 24) | ((seed >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, ((cmd_byte & 0xFF) << 24) | (beats & 0xFFFFFF))
        self._run_steps(steps)

        deadline = time.monotonic() + 5.0
        status = 0
        while True:
            status = self.read_bank(3)
            if (status & 0x1) and not (status & 0x2):
                break
            if time.monotonic() > deadline:
                raise TimeoutError(f"W51 burst timed out cmd=0x{cmd_byte:02x} beats={beats} status=0x{status:016x}")
            time.sleep(0.002)

        return {
            "cmd_byte": cmd_byte,
            "beats": beats,
            "result_lo": f"0x{self.read_bank(0):016x}",
            "result_hi": f"0x{self.read_bank(1):016x}",
            "cycle_count": self.read_bank(2),
            "status": f"0x{status:016x}",
            "done": bool(status & 0x1),
            "busy": bool(status & 0x2),
        }

req = json.load(sys.stdin)
drv = W51SpatialDriver(libftdi_path=req["libftdi_path"])
try:
    t0 = time.monotonic()
    idcode = drv.read_idcode()
    drv.soft_reset()
    ping_val = drv.ping()
    fabric_info = drv.read_bank(6)
    measured_clock_mhz = drv.measure_clock_mhz(0.30)

    cc_res = [drv.run_cc8_vec(v[0], v[1], v[2], v[3], v[4]) for v in req["cc8_vectors"]]
    ntt_res = [drv.run_ntt4_vec(v[0], v[1], v[2], v[3]) for v in req["ntt4_vectors"]]
    b3_res = [drv.run_b3_vec(v[0], v[1], v[2], v[3], v[4], v[5], v[6]) for v in req["b3_vectors"]]

    drv.soft_reset()
    burst_res = [
        drv.run_spatial_burst(int(b["cmd_byte"]), int(b["beats"]), int(b["seed"]))
        for b in req["bursts"]
    ]
    out = {
        "idcode": f"0x{idcode:08x}",
        "ping": f"0x{ping_val:016x}",
        "fabric_info": f"0x{fabric_info:016x}",
        "measured_clock_mhz": measured_clock_mhz,
        "cc8_results": cc_res,
        "ntt4_results": ntt_res,
        "b3_results": b3_res,
        "burst_results": burst_res,
        "jtagg_elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
    }
    json.dump(out, sys.stdout, indent=2)
    sys.stdout.write("\n")
finally:
    drv.close()
"#;

fn generate_cc8_parity_vectors() -> Vec<[u32; 5]> {
    let mut vecs = Vec::with_capacity(PARITY_VECTORS_PER_ENGINE);
    // First 8 vectors: RFC 8439 §2.1.1 KAT independently on EVERY lane 0..7!
    for lane in 0u32..8 {
        vecs.push([
            lane,
            RFC8439_KAT_INPUT[0],
            RFC8439_KAT_INPUT[1],
            RFC8439_KAT_INPUT[2],
            RFC8439_KAT_INPUT[3],
        ]);
    }
    let mut s = 0xddee_ff01u32;
    while vecs.len() < PARITY_VECTORS_PER_ENGINE {
        let lane = (vecs.len() % 8) as u32;
        s = xorshift32_next(s);
        let a = s;
        s = xorshift32_next(s);
        let b = s;
        s = xorshift32_next(s);
        let c = s;
        s = xorshift32_next(s);
        let d = s;
        vecs.push([lane, a, b, c, d]);
    }
    vecs
}

fn generate_ntt4_parity_vectors() -> Vec<[u16; 4]> {
    let mut vecs = Vec::with_capacity(PARITY_VECTORS_PER_ENGINE);
    // Corner cases & FIPS 203 Montgomery zetas across all 4 DSP lanes
    let corners: [[u16; 3]; 8] = [
        [1000, 2000, 2285],
        [500, 3000, 2571],
        [3328, 3328, 3328],
        [0, 1234, 2970],
        [0, 0, 0],
        [1, 1, 2285],
        [3328, 1, 2285],
        [1664, 1665, 1812],
    ];
    for (idx, c) in corners.iter().enumerate() {
        vecs.push([(idx % 4) as u16, c[0], c[1], c[2]]);
    }
    let mut s = 0x7331_3329u32;
    while vecs.len() < PARITY_VECTORS_PER_ENGINE {
        let idx = vecs.len();
        let lane = (idx % 4) as u16;
        s = xorshift32_next(s);
        let u = clamp_q3329((s & 0xfff) as u16);
        let v = clamp_q3329(((s >> 12) & 0xfff) as u16);
        let z = if idx < 24 {
            FIPS203_MONT_ZETAS_SAMPLE[idx % FIPS203_MONT_ZETAS_SAMPLE.len()]
        } else {
            clamp_q3329((((s & 0xf) << 8) | ((s >> 24) & 0xff)) as u16)
        };
        vecs.push([lane, u, v, z]);
    }
    vecs
}

fn generate_b3_parity_vectors() -> Vec<[u32; 7]> {
    let mut vecs = Vec::with_capacity(PARITY_VECTORS_PER_ENGINE);
    // First 4 vectors: BLAKE3 IV KAT independently on ALL 4 lanes 0..3
    for lane in 0u32..4 {
        vecs.push([
            lane,
            0x6a09_e667,
            0xbb67_ae85,
            0x3c6e_f372,
            0xa54f_f53a,
            0x1234_5678,
            0x9abc_def0,
        ]);
    }
    let mut s = 0x4233_b301u32;
    while vecs.len() < PARITY_VECTORS_PER_ENGINE {
        let lane = (vecs.len() % 4) as u32;
        s = xorshift32_next(s);
        let a = s;
        s = xorshift32_next(s);
        let b = s;
        s = xorshift32_next(s);
        let c = s;
        s = xorshift32_next(s);
        let d = s;
        s = xorshift32_next(s);
        let mx = s;
        s = xorshift32_next(s);
        let my = s;
        vecs.push([lane, a, b, c, d, mx, my]);
    }
    vecs
}

pub fn run_live_sram_bench(repo_root: &Path, out_dir: &Path) -> Result<Value, String> {
    let bit_path = out_dir.join("ulx3s_noble_100x_top.bit");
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
    let loader = resolve_tool("NOBLE_OPENFPGALOADER_BIN", PINNED_OPENFPGALOADER);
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

    // 2. Build 192 live silicon parity vectors + bursts (1024, 16384, 65536 + 2 repeats at 65536)
    let cc8_vecs = generate_cc8_parity_vectors();
    let ntt4_vecs = generate_ntt4_parity_vectors();
    let b3_vecs = generate_b3_parity_vectors();

    let burst_sizes: [u64; 3] = [1024, 16384, 65536];
    let mut burst_reqs = Vec::new();
    for eng in SpatialEngine::ALL {
        for &n in &burst_sizes {
            burst_reqs.push(json!({
                "cmd_byte": eng.burst_cmd_byte(),
                "beats": n,
                "seed": DEFAULT_PRNG_SEED,
            }));
        }
        // Two extra N=65536 runs (3 total) to prove 0-cycle hardware jitter on live silicon
        for _ in 0..2 {
            burst_reqs.push(json!({
                "cmd_byte": eng.burst_cmd_byte(),
                "beats": 65536u64,
                "seed": DEFAULT_PRNG_SEED,
            }));
        }
    }

    let driver_req = json!({
        "libftdi_path": resolve_tool("NOBLE_LIBFTDI_PATH", PINNED_LIBFTDI),
        "cc8_vectors": cc8_vecs,
        "ntt4_vectors": ntt4_vecs,
        "b3_vectors": b3_vecs,
        "bursts": burst_reqs,
    });

    let python3 = resolve_tool("NOBLE_PYTHON3_BIN", PINNED_PYTHON3);
    let base_driver_py = repo_root.join("tools/noble-rtl/ecp5_jtagg_driver.py");
    let mut child = Command::new(&python3)
        .arg("-c")
        .arg(W51_JTAGG_PY_BRIDGE)
        .arg(&base_driver_py)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("E_JTAGG_SPAWN: {e}"))?;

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
            "E_JTAGG_FAIL: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let drv: Value = serde_json::from_slice(&output.stdout)
        .map_err(|e| format!("E_JTAGG_JSON: {e}"))?;

    // 3. Verify IDCODE, Ping, Fabric Info & Live OSCG Frequency vs Achieved Fmax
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
    if got_ping != EXPECTED_PING_W51 {
        return Err(format!(
            "E_PING_MISMATCH: got {got_ping:#018x} != expected {EXPECTED_PING_W51:#018x}"
        ));
    }
    let fabric_info = parse_hex_u64(
        drv.get("fabric_info")
            .and_then(Value::as_str)
            .ok_or_else(|| "E_JTAGG: missing fabric_info".to_string())?,
    )?;
    let oscg_div = (fabric_info & 0xffff) as u32;
    let measured_clock_mhz = drv
        .get("measured_clock_mhz")
        .and_then(Value::as_f64)
        .filter(|&v| v > 10.0 && v < 400.0)
        .ok_or_else(|| "E_JTAGG: invalid measured_clock_mhz".to_string())?;
    if achieved_fmax_mhz <= measured_clock_mhz {
        return Err(format!(
            "E_LIVE_TIMING_MARGIN_FAIL: achieved Fmax {achieved_fmax_mhz:.2} MHz <= live measured OSCG {measured_clock_mhz:.3} MHz"
        ));
    }

    // 4. Verify ALL 192 Live Physical Silicon Parity Vectors (0 mismatches required!)
    let cc_got = drv
        .get("cc8_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing cc8_results".to_string())?;
    if cc_got.len() != cc8_vecs.len() {
        return Err("E_PARITY_LEN: cc8_results length mismatch".to_string());
    }
    let mut kat_lanes_verified = 0u32;
    for (idx, (inp, got_v)) in cc8_vecs.iter().zip(cc_got.iter()).enumerate() {
        let arr = got_v
            .as_array()
            .ok_or_else(|| format!("E_JTAGG: cc8[{idx}] not array"))?;
        if arr.len() != 4 {
            return Err(format!("E_JTAGG: cc8[{idx}] len != 4"));
        }
        let mut got = [0u32; 4];
        for lane_i in 0..4 {
            let raw = arr[lane_i]
                .as_u64()
                .ok_or_else(|| format!("E_JTAGG: cc8[{idx}][{lane_i}] not integer"))?;
            got[lane_i] = u32::try_from(raw)
                .map_err(|_| format!("E_JTAGG: cc8[{idx}][{lane_i}] out of u32 range"))?;
        }
        let exp = chacha20_qr_spec(inp[1], inp[2], inp[3], inp[4]);
        if got != exp {
            return Err(format!(
                "E_SILICON_MISMATCH cc8[{idx}] lane={}: got={got:#x?} exp={exp:#x?}",
                inp[0]
            ));
        }
        if idx < 8 {
            if got != RFC8439_KAT_EXPECTED {
                return Err(format!("E_RFC8439_KAT_MISMATCH on lane {idx}"));
            }
            kat_lanes_verified += 1;
        }
    }

    let ntt_got = drv
        .get("ntt4_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing ntt4_results".to_string())?;
    if ntt_got.len() != ntt4_vecs.len() {
        return Err("E_PARITY_LEN: ntt4_results length mismatch".to_string());
    }
    for (idx, (inp, got_v)) in ntt4_vecs.iter().zip(ntt_got.iter()).enumerate() {
        let arr = got_v
            .as_array()
            .ok_or_else(|| format!("E_JTAGG: ntt4[{idx}] not array"))?;
        if arr.len() != 2 {
            return Err(format!("E_JTAGG: ntt4[{idx}] len != 2"));
        }
        let got_u = u16::try_from(
            arr[0]
                .as_u64()
                .ok_or_else(|| format!("E_JTAGG: ntt4[{idx}][0] not int"))?,
        )
        .map_err(|_| format!("E_JTAGG: ntt4[{idx}][0] overflow"))?;
        let got_v_val = u16::try_from(
            arr[1]
                .as_u64()
                .ok_or_else(|| format!("E_JTAGG: ntt4[{idx}][1] not int"))?,
        )
        .map_err(|_| format!("E_JTAGG: ntt4[{idx}][1] overflow"))?;
        let exp = mlkem_ntt_bf_spec(inp[1], inp[2], inp[3]);
        if [got_u, got_v_val] != exp {
            return Err(format!(
                "E_SILICON_MISMATCH ntt4[{idx}] lane={}: got=[{got_u}, {got_v_val}] exp={exp:?}",
                inp[0]
            ));
        }
    }

    let b3_got = drv
        .get("b3_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing b3_results".to_string())?;
    if b3_got.len() != b3_vecs.len() {
        return Err("E_PARITY_LEN: b3_results length mismatch".to_string());
    }
    for (idx, (inp, got_v)) in b3_vecs.iter().zip(b3_got.iter()).enumerate() {
        let arr = got_v
            .as_array()
            .ok_or_else(|| format!("E_JTAGG: b3[{idx}] not array"))?;
        if arr.len() != 4 {
            return Err(format!("E_JTAGG: b3[{idx}] len != 4"));
        }
        let mut got = [0u32; 4];
        for lane_i in 0..4 {
            let raw = arr[lane_i]
                .as_u64()
                .ok_or_else(|| format!("E_JTAGG: b3[{idx}][{lane_i}] not integer"))?;
            got[lane_i] = u32::try_from(raw)
                .map_err(|_| format!("E_JTAGG: b3[{idx}][{lane_i}] out of u32 range"))?;
        }
        let exp = blake3_g_spec(inp[1], inp[2], inp[3], inp[4], inp[5], inp[6]);
        if got != exp {
            return Err(format!(
                "E_SILICON_MISMATCH b3[{idx}] lane={}: got={got:#x?} exp={exp:#x?}",
                inp[0]
            ));
        }
    }

    // 5. Verify ALL High-Frequency On-Chip Hardware Bursts (exact digest + exact cycles + 0 jitter)
    let burst_got = drv
        .get("burst_results")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_JTAGG: missing burst_results".to_string())?;
    if burst_got.len() != burst_reqs.len() {
        return Err("E_BURST_LEN: burst result count mismatch".to_string());
    }

    let mut verified_bursts = Vec::new();
    let mut per_engine_65536 = serde_json::Map::new();
    let mut cursor = 0usize;
    for eng in SpatialEngine::ALL {
        let mut repeat_65536_cycles = Vec::new();
        let mut last_65536_entry = Value::Null;
        for run_idx in 0..5 {
            let beats = if run_idx < 3 {
                burst_sizes[run_idx]
            } else {
                65536
            };
            let bytes = beats * eng.bytes_per_cycle();
            let total_lane_ops = beats * eng.lanes();
            let exp = expected_spatial_burst(eng, beats, DEFAULT_PRNG_SEED);
            let bval = &burst_got[cursor];
            cursor += 1;

            let got_lo =
                parse_hex_u64(bval.get("result_lo").and_then(Value::as_str).unwrap_or(""))?;
            let got_hi =
                parse_hex_u64(bval.get("result_hi").and_then(Value::as_str).unwrap_or(""))?;
            let got_cyc = bval
                .get("cycle_count")
                .and_then(Value::as_u64)
                .ok_or_else(|| "E_BURST: missing cycle_count".to_string())?;
            let done = bval.get("done").and_then(Value::as_bool).unwrap_or(false);
            if !done
                || got_lo != exp.result_lo
                || got_hi != exp.result_hi
                || got_cyc != exp.expected_cycles
            {
                return Err(format!(
                    "E_BURST_VERIFY_FAIL ({} N={beats}): done={done} got=({got_lo:#018x}, {got_hi:#018x}, cyc={got_cyc}) != exp=({:#018x}, {:#018x}, cyc={})",
                    eng.key(),
                    exp.result_lo,
                    exp.result_hi,
                    exp.expected_cycles
                ));
            }
            let elapsed_live_us = (got_cyc as f64) / measured_clock_mhz;
            // (bytes / (cycles / MHz)) == MB/s; divide by 1000 for GB/s
            let mb_per_sec_live = (bytes as f64) / elapsed_live_us;
            let gb_per_sec_live = mb_per_sec_live / 1000.0;
            let mb_per_sec_fmax = (bytes as f64) / ((got_cyc as f64) / achieved_fmax_mhz);
            let gb_per_sec_fmax = mb_per_sec_fmax / 1000.0;
            let mops_per_sec_live = (total_lane_ops as f64) / elapsed_live_us;
            let entry = json!({
                "engine": eng.key(),
                "verilog_module": eng.verilog_module(),
                "lanes": eng.lanes(),
                "bytes_per_cycle": eng.bytes_per_cycle(),
                "beats": beats,
                "total_lane_ops": total_lane_ops,
                "bytes_processed": bytes,
                "pipeline_stages": eng.pipeline_stages_total(),
                "expected_cycles": exp.expected_cycles,
                "observed_hardware_cycles": got_cyc,
                "exact_cycle_wcet_match": got_cyc == exp.expected_cycles,
                "digest_lo": format!("0x{got_lo:016x}"),
                "digest_hi": format!("0x{got_hi:016x}"),
                "digest_bit_identical": true,
                "elapsed_at_live_oscg_us": round3(elapsed_live_us),
                "throughput_live_oscg_mb_per_sec": round2(mb_per_sec_live),
                "throughput_live_oscg_gb_per_sec": round3(gb_per_sec_live),
                "throughput_live_oscg_mops_per_sec": round2(mops_per_sec_live),
                "projected_throughput_at_fmax_gb_per_sec": round3(gb_per_sec_fmax),
            });
            if run_idx < 3 {
                verified_bursts.push(entry.clone());
            }
            if beats == 65536 {
                repeat_65536_cycles.push(got_cyc);
                last_65536_entry = entry;
            }
        }
        let min_c = repeat_65536_cycles.iter().copied().min().unwrap_or(0);
        let max_c = repeat_65536_cycles.iter().copied().max().unwrap_or(0);
        if min_c != max_c {
            return Err(format!(
                "E_JITTER_NONZERO ({}): min={min_c} max={max_c}",
                eng.key()
            ));
        }
        if let Some(obj) = last_65536_entry.as_object_mut() {
            obj.insert("repeat_runs_at_65536".to_string(), json!(repeat_65536_cycles));
            obj.insert("jitter_cycles".to_string(), json!(max_c - min_c));
        }
        per_engine_65536.insert(eng.key().to_string(), last_65536_entry);
    }

    // 6. Live AMD Zen 5 `--release` comparison on the EXACT same 3 workloads (N = 65536 beats)
    let mut zen5_results = serde_json::Map::new();
    let mut comparison_rows = Vec::new();
    for eng in SpatialEngine::ALL {
        let z = benchmark_zen5_engine(eng, 65536, DEFAULT_PRNG_SEED)?;
        let ecp5_entry = &per_engine_65536[eng.key()];
        let ecp5_live_gbs = ecp5_entry["throughput_live_oscg_gb_per_sec"]
            .as_f64()
            .unwrap_or(0.0);
        let ecp5_fmax_gbs = ecp5_entry["projected_throughput_at_fmax_gb_per_sec"]
            .as_f64()
            .unwrap_or(0.0);
        comparison_rows.push(json!({
            "engine": eng.key(),
            "verilog_module": eng.verilog_module(),
            "lanes": eng.lanes(),
            "beats": 65536,
            "total_lane_ops": z.total_lane_ops,
            "bytes_per_run": z.bytes_per_iter,
            "ecp5_bytes_per_cycle": eng.bytes_per_cycle(),
            "ecp5_exact_cycles": ecp5_entry["observed_hardware_cycles"],
            "ecp5_jitter_cycles": 0,
            "ecp5_live_oscg_mhz": measured_clock_mhz,
            "ecp5_achieved_fmax_mhz": achieved_fmax_mhz,
            "ecp5_live_gb_per_sec": ecp5_live_gbs,
            "ecp5_projected_fmax_gb_per_sec": ecp5_fmax_gbs,
            "zen5_median_gb_per_sec": z.median_gb_per_sec,
            "zen5_p50_ns": z.p50_ns,
            "zen5_p99_ns": z.p99_ns,
            "zen5_tail_jitter_p99_over_p50": z.tail_jitter_p99_over_p50,
            "ecp5_live_over_zen5_ratio": round3(ecp5_live_gbs / z.median_gb_per_sec.max(0.0001)),
            "ecp5_fmax_over_zen5_ratio": round3(ecp5_fmax_gbs / z.median_gb_per_sec.max(0.0001)),
            "bit_identical_digest": true,
        }));
        zen5_results.insert(
            eng.key().to_string(),
            serde_json::to_value(&z).map_err(|e| format!("E_JSON: {e}"))?,
        );
    }

    let report = json!({
        "status": "PASS",
        "sram_volatile_only": true,
        "spi_flash_untouched": true,
        "sram_program_ms": sram_program_ms,
        "oscg_div": oscg_div,
        "measured_live_oscg_mhz": measured_clock_mhz,
        "achieved_fmax_mhz": achieved_fmax_mhz,
        "live_timing_headroom_mhz": round3(achieved_fmax_mhz - measured_clock_mhz),
        "live_jtag_idcode": format!("0x{got_idcode:08x}"),
        "ping_reply_hex": format!("0x{got_ping:016x}"),
        "ping_reply_ascii": "NOBLEW51",
        "fabric_info_hex": format!("0x{fabric_info:016x}"),
        "jtagg_roundtrip_elapsed_ms": drv.get("jtagg_elapsed_ms").cloned().unwrap_or_else(|| json!(0.0)),
        "live_silicon_parity": {
            "vectors_per_engine": PARITY_VECTORS_PER_ENGINE,
            "total_vectors": PARITY_VECTORS_PER_ENGINE * 3,
            "total_passed": PARITY_VECTORS_PER_ENGINE * 3,
            "mismatches": 0,
            "chacha20_rfc8439_kat_all_8_lanes_verified": kat_lanes_verified == 8,
            "chacha20_rfc8439_kat_lanes_passed": kat_lanes_verified,
            "mlkem_q3329_fips203_all_4_dsp_lanes_verified": true,
            "blake3_g_all_4_lanes_verified": true,
        },
        "on_chip_high_freq_bursts": verified_bursts,
        "on_chip_65536_summary": Value::Object(per_engine_65536),
        "host_zen5_comparison": {
            "cpu_model": detect_cpu_model(),
            "baseline_kind": "amd_zen5_native_rust_release_o3",
            "per_engine": Value::Object(zen5_results),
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
    let equiv: Value = serde_json::from_str(
        &fs::read_to_string(out_dir.join("rtl-lap-equiv.json"))
            .map_err(|e| format!("E_READ_EQUIV: {e}"))?,
    )
    .map_err(|e| format!("E_PARSE_EQUIV: {e}"))?;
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

    let rtl_tree_blake3 = compute_rtl_tree_blake3(repo_root)?;
    let bitstream_blake3 = synth
        .pointer("/bitstream/blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| "E_REPORT: missing bitstream blake3".to_string())?
        .to_string();
    let tool_pins_blake3 = compute_tool_pins_blake3();

    let yosys_equiv_verified = equiv
        .get("all_yosys_equiv_verified")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let all_pass = equiv.get("status").and_then(Value::as_str) == Some("PASS")
        && sim.get("status").and_then(Value::as_str) == Some("PASS")
        && synth.get("status").and_then(Value::as_str) == Some("PASS")
        && live.get("status").and_then(Value::as_str) == Some("PASS")
        && yosys_equiv_verified;

    let receipt = json!({
        "schema": "noble-ecp5-w51-spatial-benchmark-receipt/v1",
        "wave": "wave-51-track-3-ecp5-100x-spatial-fpga",
        "status": if all_pass { "PASS" } else { "FAIL" },
        "verification_tier": "T1_RTL_HARDWARE",
        "observed_run": true,
        "yosys_equiv_verified": yosys_equiv_verified,
        "execution_admitted": false,
        "admission_note": "Observed physical ULX3S Lattice ECP5 hardware benchmark + Yosys formal equivalence evidence only; noble-pcc remains sole release admission authority.",
        "content_addressed_identity": {
            "rtl_tree_blake3": rtl_tree_blake3,
            "bitstream_blake3": bitstream_blake3,
            "tool_pins_blake3": tool_pins_blake3,
        },
        "target_hardware": {
            "board": "ULX3S Lattice ECP5",
            "device": "LFE5U-25F-6BG381C",
            "package": "CABGA381",
            "speed_grade": 6,
            "usb_bridge": "FTDI FT231X (0403:6015)",
            "expected_jtag_idcode": "0x41111043",
            "programming_mode": "SRAM_VOLATILE_ONLY (openFPGALoader -b ulx3s, NEVER -f / SPI flash untouched)",
        },
        "rtl_lap_and_yosys_formal_equiv": equiv,
        "simulation_iverilog": sim,
        "synthesis_yosys_top": synth["synthesis_yosys_top"],
        "synthesis_yosys_per_engine": synth["synthesis_yosys_per_engine"],
        "place_and_route_nextpnr": synth["place_and_route_nextpnr"],
        "bitstream": synth["bitstream"],
        "live_silicon_execution": {
            "sram_volatile_only": live["sram_volatile_only"],
            "spi_flash_untouched": live["spi_flash_untouched"],
            "sram_program_ms": live["sram_program_ms"],
            "oscg_div": live["oscg_div"],
            "measured_live_oscg_mhz": live["measured_live_oscg_mhz"],
            "achieved_fmax_mhz": live["achieved_fmax_mhz"],
            "live_timing_headroom_mhz": live["live_timing_headroom_mhz"],
            "live_jtag_idcode": live["live_jtag_idcode"],
            "ping_reply_hex": live["ping_reply_hex"],
            "ping_reply_ascii": live["ping_reply_ascii"],
            "fabric_info_hex": live["fabric_info_hex"],
            "jtagg_roundtrip_elapsed_ms": live["jtagg_roundtrip_elapsed_ms"],
            "live_silicon_parity": live["live_silicon_parity"],
            "on_chip_high_freq_bursts": live["on_chip_high_freq_bursts"],
            "on_chip_65536_summary": live["on_chip_65536_summary"],
        },
        "cross_fabric_comparison": live["host_zen5_comparison"],
    });

    let pretty = serde_json::to_string_pretty(&receipt).map_err(|e| format!("E_JSON: {e}"))?;
    // Enforce zero host-local paths in committed receipt
    for forbidden in ["/home/", "/Users/", "/tmp/", "/var/tmp/"] {
        if pretty.contains(forbidden) {
            return Err(format!(
                "E_RECEIPT_HYGIENE: receipt contains forbidden host-local path prefix '{forbidden}'"
            ));
        }
    }
    if let Some(parent) = receipt_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("E_MKDIR_RECEIPT: {e}"))?;
    }
    fs::write(receipt_path, format!("{pretty}\n"))
        .map_err(|e| format!("E_WRITE_RECEIPT: {e}"))?;
    Ok(receipt)
}

fn parse_flag_value(args: &[String], flag: &str) -> Option<String> {
    args.windows(2)
        .find(|w| w[0] == flag)
        .map(|w| w[1].clone())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let sub_raw = args.get(1).map(String::as_str).unwrap_or("all");
    let sub = match Subcmd::parse(sub_raw) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2);
        }
    };
    let repo_root = resolve_repo_root();
    let out_dir = PathBuf::from(
        parse_flag_value(&args, "--out-dir")
            .unwrap_or_else(|| "artifacts/noble-ecp5-spatial-bench".to_string()),
    );
    let receipt_path = PathBuf::from(
        parse_flag_value(&args, "--receipt").unwrap_or_else(|| {
            "tools/noble-rtl/receipts/ecp5-w51-spatial-benchmark-receipt.json".to_string()
        }),
    );

    let res: Result<(), String> = match sub {
        Subcmd::RtlLapEquiv => run_rtl_lap_equiv(&repo_root, &out_dir).map(|v| {
            println!(
                "ECP5_W51_STAGE_EQUIV_OK proven_cells={}",
                v["total_proven_equiv_cells"]
            );
        }),
        Subcmd::Simulate => run_simulate(&repo_root, &out_dir).map(|v| {
            println!(
                "ECP5_W51_STAGE_SIM_OK checks_passed={}",
                v["checks_passed"]
            );
        }),
        Subcmd::SynthPnrPack => run_synth_pnr_pack(&repo_root, &out_dir).map(|v| {
            println!(
                "ECP5_W51_STAGE_SYNTH_OK fmax_mhz={} dsp={} bit_blake3={}",
                v["place_and_route_nextpnr"]["achieved_sys_clk_fmax_mhz"],
                v["place_and_route_nextpnr"]["mult18x18d_dsp_used"],
                v["bitstream"]["blake3"]
            );
        }),
        Subcmd::LiveSramBench => run_live_sram_bench(&repo_root, &out_dir).map(|v| {
            println!(
                "ECP5_W51_STAGE_LIVE_OK live_oscg_mhz={} parity_passed={}",
                v["measured_live_oscg_mhz"], v["live_silicon_parity"]["total_passed"]
            );
        }),
        Subcmd::Report => run_report(&repo_root, &out_dir, &receipt_path).map(|v| {
            println!(
                "ECP5_W51_REPORT_WRITTEN status={} rtl_tree_blake3={}",
                v["status"].as_str().unwrap_or("FAIL"),
                v["content_addressed_identity"]["rtl_tree_blake3"]
                    .as_str()
                    .unwrap_or("")
            );
        }),
        Subcmd::All => (|| {
            run_rtl_lap_equiv(&repo_root, &out_dir)?;
            run_simulate(&repo_root, &out_dir)?;
            run_synth_pnr_pack(&repo_root, &out_dir)?;
            run_live_sram_bench(&repo_root, &out_dir)?;
            let v = run_report(&repo_root, &out_dir, &receipt_path)?;
            println!(
                "ECP5_W51_REPORT_WRITTEN status={} rtl_tree_blake3={}",
                v["status"].as_str().unwrap_or("FAIL"),
                v["content_addressed_identity"]["rtl_tree_blake3"]
                    .as_str()
                    .unwrap_or("")
            );
            Ok(())
        })(),
    };

    if let Err(e) = res {
        eprintln!("ECP5_W51_BENCH_DENIED: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_mlkem_q3329_montgomery_reduction_matches_exact_mod() {
        // Exhaustively verifies ALL 3329 * 3329 = 11,082,241 (v, zeta) pairs in Z_3329!
        for v in 0u32..(MLKEM_Q as u32) {
            for z in 0u32..(MLKEM_Q as u32) {
                let prod = v * z;
                let got = mlkem_mont_reduce(prod);
                let expected = ((prod * MLKEM_R_INV_MOD_Q) % (MLKEM_Q as u32)) as u16;
                assert_eq!(got, expected, "mismatch at v={v}, z={z}");
            }
        }
    }

    #[test]
    fn chacha20_rfc8439_kat_exact() {
        let got = chacha20_qr_spec(
            RFC8439_KAT_INPUT[0],
            RFC8439_KAT_INPUT[1],
            RFC8439_KAT_INPUT[2],
            RFC8439_KAT_INPUT[3],
        );
        assert_eq!(got, RFC8439_KAT_EXPECTED);
    }

    #[test]
    fn blake3_g_csa_matches_naive_add3() {
        let cases: [[u32; 6]; 3] = [
            [
                0x6a09_e667,
                0xbb67_ae85,
                0x3c6e_f372,
                0xa54f_f53a,
                0x1234_5678,
                0x9abc_def0,
            ],
            [u32::MAX, u32::MAX, u32::MAX, u32::MAX, u32::MAX, u32::MAX],
            [0, 1, 2, 3, 4, 5],
        ];
        for [a, b, c, d, mx, my] in cases {
            let s1 = a ^ b ^ mx;
            let c1 = ((a & b) | (a & mx) | (b & mx)) << 1;
            assert_eq!(s1.wrapping_add(c1), a.wrapping_add(b).wrapping_add(mx));
            let [oa, ob, oc, od] = blake3_g_spec(a, b, c, d, mx, my);
            if a == 0x6a09_e667 {
                assert_eq!((u64::from(oa) << 32) | u64::from(ob), 0x6000_e4f6_e1f5_abfc);
                assert_eq!((u64::from(oc) << 32) | u64::from(od), 0x774b_e4d2_1c7e_5e76);
            }
        }
    }

    #[test]
    fn sram_loader_args_forbid_spi_flash() {
        let ok = sram_only_loader_args(Path::new("out/design.bit")).expect("valid path");
        assert_eq!(ok, vec!["-b", "ulx3s", "out/design.bit"]);
        assert!(!ok.iter().any(|a| a == "-f" || a == "--write-flash"));
        assert!(sram_only_loader_args(Path::new("-f")).is_err());
    }

    #[test]
    fn expected_burst_golden_matches_testbench_constants() {
        let cc = expected_spatial_burst(SpatialEngine::ChaCha20Qr8Lane, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(cc.result_lo, 0xb7e6_e8fb_2445_515e);
        assert_eq!(cc.result_hi, 0xe34c_4f78_50c7_0f7f);
        assert_eq!(cc.expected_cycles, 1029);

        let ntt = expected_spatial_burst(SpatialEngine::MlKemNttBf4LaneDsp, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(ntt.result_lo, 0x1111_4661_ec99_e886);
        assert_eq!(ntt.result_hi, 0x98d7_88d6_b927_35b1);
        assert_eq!(ntt.expected_cycles, 1029);

        let b3 = expected_spatial_burst(SpatialEngine::Blake3G4Lane, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(b3.result_lo, 0xd637_6017_f582_a21c);
        assert_eq!(b3.result_hi, 0xf832_9dc6_a18a_d981);
        assert_eq!(b3.expected_cycles, 1029);
    }

    #[test]
    fn live_yosys_formal_equiv_all_three_engines() {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("workspace root")
            .to_path_buf();
        let spatial_v = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
        let work_dir = repo_root.join("target/w51_rtl_lap_equiv_test");
        let suite = rtl_lap::run_rtl_lap_and_yosys_equiv_suite(
            PINNED_YOSYS,
            &spatial_v,
            &work_dir,
        )
        .expect("Yosys formal equiv must pass");
        assert!(suite.all_roundtrips_exact);
        assert!(suite.all_yosys_equiv_verified);
        assert_eq!(suite.yosys_equiv_receipts.len(), 6);
        assert!(suite.total_proven_equiv_cells > 0);
    }
}
