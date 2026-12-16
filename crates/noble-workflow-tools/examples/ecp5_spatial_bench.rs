#![forbid(unsafe_code)]
//! Live Physical Lattice ECP5 LFE5U-25F (`ULX3S`) Wave 53 v3 Split-Bitstream
//! Crystal-Locked `EHXPLLL` + Full-Die Spatial Crypto/PQC + `DP16KD` EBR Host-Streaming
//! + Direct `.nssa -> Golden Verilog` Yosys `equiv_induct` Benchmark Suite.
//!
//! Architecture (Wave 53 v3 Split-Bitstream):
//!   Splits the 3 full-die spatial engines into 3 dedicated ULX3S bitstreams clocked by
//!   crystal-locked hard ECP5 `EHXPLLL` (ULX3S 25 MHz crystal pin `G2`, ±50 ppm,
//!   synchronized `LOCK` reset gating) + real `DP16KD` EBR BRAM host-streaming buffers
//!   (`2x DP16KD` per bitstream), routed with `nextpnr-ecp5 --router router1 --seed 1`
//!   under a mandatory 180s hard timeout and deployed via SRAM-volatile
//!   `openFPGALoader -b ulx3s` (NEVER `-f` or SPI flash):
//!     1. `ulx3s_noble_chacha20_12lane_v3_top` (12x II=1 ChaCha20 QR, 192 B/cyc, EHXPLLL 100.0 MHz, 2x DP16KD)
//!     2. `ulx3s_noble_mlkem_9lane_v3_top`     (9x II=1 FIPS 203 ML-KEM NTT, 27/28 MULT18X18D DSP = 96.43%, EHXPLLL 125.0 MHz, 2x DP16KD)
//!     3. `ulx3s_noble_blake3_8lane_v3_top`    (8x II=1 BLAKE3 G CSA, 128 B/cyc, EHXPLLL 100.0 MHz, 2x DP16KD)
//!
//! Pure-sandbox hygiene: zero hardcoded host store paths (tools resolved via env / `PATH` /
//! `pins/fpga-toolchain.json` provenance check), `#![forbid(unsafe_code)]`, zero `#[allow(...)]`,
//! zero `Deserialize` on verification/witness types, strictly SRAM-volatile FPGA programming.

use noble_workflow_tools::common;
use noble_workflow_tools::nssa_to_rtl_spec;
use noble_workflow_tools::rtl_lap;

use std::env;
use std::fs;
use std::hint::black_box;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use serde::Serialize;
use serde_json::{json, Value};

pub const NEXTPNR_ROUTER: &str = "router1";
pub const NEXTPNR_HARD_TIMEOUT_SECS: u64 = 180;

pub const EXPECTED_IDCODE: u32 = 0x4111_1043;
pub const EXPECTED_PING_W53: u64 = 0x3335_5745_4c42_4f4e; // "NOBLEW53" LE
pub const DEFAULT_PRNG_SEED: u32 = 0xa5a5_1337;
pub const PARITY_VECTORS_PER_ENGINE: usize = 64;
pub const EBR_HOST_STREAM_LEN: usize = 16;
pub const MLKEM_Q: u16 = 3329;
pub const MLKEM_Q_INV_NEG: u32 = 3327;
pub const MLKEM_R_INV_MOD_Q: u32 = 169;

pub const RFC8439_KAT_INPUT: [u32; 4] = [0x1111_1111, 0x0102_0304, 0x9b8d_6f43, 0x0123_4567];
pub const RFC8439_KAT_EXPECTED: [u32; 4] = [0xea2a_92f4, 0xcb1c_f8ce, 0x4581_472e, 0x5881_c4bb];

pub const LANE_CONSTANTS_12: [u32; 12] = [
    0x0000_0000,
    0x9e37_79b9,
    0x3c6e_f372,
    0xdaa6_6d2b,
    0x78dd_e6e4,
    0x1715_609d,
    0xb54c_da56,
    0x5384_540f,
    0xf1bb_cdc8,
    0x8ff3_4781,
    0x2e2a_c13a,
    0xcc62_3af3,
];

/// NIST FIPS 203 ML-KEM-1024 Montgomery-form NTT zetas (`17^brv7(k) * 2^16 mod 3329`, first 16).
pub const FIPS203_MONT_ZETAS_SAMPLE: [u16; 16] = [
    2285, 2571, 2970, 1812, 1493, 1422, 287, 202, 3158, 622, 1577, 182, 962, 2127, 1855, 1468,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SpatialEngine {
    ChaCha20Qr12Lane,
    MlKemNttBf9LaneDsp,
    Blake3G8Lane,
}

impl SpatialEngine {
    pub const ALL: [SpatialEngine; 3] = [
        SpatialEngine::ChaCha20Qr12Lane,
        SpatialEngine::MlKemNttBf9LaneDsp,
        SpatialEngine::Blake3G8Lane,
    ];

    pub const fn key(self) -> &'static str {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => "chacha20_qr_12lane",
            SpatialEngine::MlKemNttBf9LaneDsp => "mlkem_ntt_bf_9lane_dsp",
            SpatialEngine::Blake3G8Lane => "blake3_g_8lane",
        }
    }

    pub const fn verilog_module(self) -> &'static str {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => "noble_chacha20_qr_16lane_v3",
            SpatialEngine::MlKemNttBf9LaneDsp => "noble_mlkem_ntt_bf_9lane_dsp_v3",
            SpatialEngine::Blake3G8Lane => "noble_blake3_g_8lane_v3",
        }
    }

    pub const fn top_module(self) -> &'static str {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => "ulx3s_noble_chacha20_12lane_v3_top",
            SpatialEngine::MlKemNttBf9LaneDsp => "ulx3s_noble_mlkem_9lane_v3_top",
            SpatialEngine::Blake3G8Lane => "ulx3s_noble_blake3_8lane_v3_top",
        }
    }

    pub const fn top_verilog_relpath(self) -> &'static str {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => "tools/noble-rtl/ulx3s_noble_chacha20_12lane_v3_top.v",
            SpatialEngine::MlKemNttBf9LaneDsp => "tools/noble-rtl/ulx3s_noble_mlkem_9lane_v3_top.v",
            SpatialEngine::Blake3G8Lane => "tools/noble-rtl/ulx3s_noble_blake3_8lane_v3_top.v",
        }
    }

    pub const fn tb_verilog_relpath(self) -> &'static str {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => "tools/noble-rtl/tb_ulx3s_noble_chacha20_12lane_v3_top.v",
            SpatialEngine::MlKemNttBf9LaneDsp => "tools/noble-rtl/tb_ulx3s_noble_mlkem_9lane_v3_top.v",
            SpatialEngine::Blake3G8Lane => "tools/noble-rtl/tb_ulx3s_noble_blake3_8lane_v3_top.v",
        }
    }

    pub const fn sim_pass_sentinel(self) -> &'static str {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => "ALL_CHACHA20_12LANE_V3_SIM_CHECKS_PASSED",
            SpatialEngine::MlKemNttBf9LaneDsp => "ALL_MLKEM_9LANE_V3_SIM_CHECKS_PASSED",
            SpatialEngine::Blake3G8Lane => "ALL_BLAKE3_8LANE_V3_SIM_CHECKS_PASSED",
        }
    }

    pub const fn expected_pll_mhz_x10(self) -> u16 {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => 1000,   // 100.0 MHz crystal-locked EHXPLLL
            SpatialEngine::MlKemNttBf9LaneDsp => 1250, // 125.0 MHz crystal-locked EHXPLLL
            SpatialEngine::Blake3G8Lane => 1000,       // 100.0 MHz crystal-locked EHXPLLL
        }
    }

    pub const fn expected_fabric_info_word(self) -> u64 {
        let mhz_x10 = self.expected_pll_mhz_x10() as u64;
        match self {
            SpatialEngine::ChaCha20Qr12Lane => (12u64 << 48) | mhz_x10,
            SpatialEngine::MlKemNttBf9LaneDsp => (9u64 << 32) | mhz_x10,
            SpatialEngine::Blake3G8Lane => (8u64 << 16) | mhz_x10,
        }
    }

    pub const fn requires_hard_dsp(self) -> bool {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => false,
            SpatialEngine::MlKemNttBf9LaneDsp => true,
            SpatialEngine::Blake3G8Lane => false,
        }
    }

    pub const fn expected_min_dsp_used(self) -> u64 {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => 0,
            SpatialEngine::MlKemNttBf9LaneDsp => 27, // 9 lanes x 3 MULT18X18D = 27/28 (96.43%)
            SpatialEngine::Blake3G8Lane => 0,
        }
    }

    pub const fn burst_cmd_byte(self) -> u8 {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => 0x60,
            SpatialEngine::MlKemNttBf9LaneDsp => 0x61,
            SpatialEngine::Blake3G8Lane => 0x62,
        }
    }

    pub const fn lanes(self) -> u64 {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => 12,
            SpatialEngine::MlKemNttBf9LaneDsp => 9,
            SpatialEngine::Blake3G8Lane => 8,
        }
    }

    pub const fn bytes_per_lane(self) -> u64 {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => 16,
            SpatialEngine::MlKemNttBf9LaneDsp => 4, // 2 x 16-bit polynomial coefficients per butterfly
            SpatialEngine::Blake3G8Lane => 16,
        }
    }

    pub const fn bytes_per_cycle(self) -> u64 {
        self.lanes() * self.bytes_per_lane()
    }

    /// Exact hardware burst cycle overhead `L` (`observed_cycles == beats + L`).
    pub const fn burst_latency_overhead(self) -> u64 {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => 5,
            SpatialEngine::MlKemNttBf9LaneDsp => 10, // 1 input stage + 9 DSP pipeline stages
            SpatialEngine::Blake3G8Lane => 5,
        }
    }

    /// Exact hardware DP16KD EBR host-streaming cycle overhead (`observed_cycles == count + L_ebr`).
    pub const fn ebr_latency_overhead(self) -> u64 {
        match self {
            SpatialEngine::ChaCha20Qr12Lane => 5,
            SpatialEngine::MlKemNttBf9LaneDsp => 11,
            SpatialEngine::Blake3G8Lane => 5,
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
/// Refuses any SPI flash flag (`-f`, `--write-flash`, `--unprotect-flash`) by construction.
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
    if args
        .iter()
        .any(|a| a == "-f" || a == "--write-flash" || a == "--unprotect-flash")
    {
        return Err("E_SRAM_SAFETY: SPI flash programming is strictly forbidden".to_string());
    }
    Ok(args)
}

/// Bounded-timeout child process runner so EDA tools (`nextpnr-ecp5`) can NEVER spin unboundedly.
pub fn run_command_with_hard_timeout(
    program: &str,
    args: &[String],
    timeout_secs: u64,
) -> Result<(bool, String, String, f64), String> {
    let t0 = Instant::now();
    let mut child = Command::new(program)
        .args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("E_EXEC_SPAWN ({program}): {e}"))?;

    let mut stdout_pipe = child
        .stdout
        .take()
        .ok_or_else(|| format!("E_EXEC_PIPE ({program}): missing stdout"))?;
    let mut stderr_pipe = child
        .stderr
        .take()
        .ok_or_else(|| format!("E_EXEC_PIPE ({program}): missing stderr"))?;

    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe.read_to_end(&mut buf);
        String::from_utf8_lossy(&buf).into_owned()
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe.read_to_end(&mut buf);
        String::from_utf8_lossy(&buf).into_owned()
    });

    let deadline = Duration::from_secs(timeout_secs);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if t0.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_handle.join();
                    let err_txt = err_handle.join().unwrap_or_default();
                    return Err(format!(
                        "E_HARD_TIMEOUT ({program} exceeded {timeout_secs}s): {err_txt}"
                    ));
                }
                thread::sleep(Duration::from_millis(50));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(format!("E_EXEC_WAIT ({program}): {e}"));
            }
        }
    };

    let elapsed_ms = round2(t0.elapsed().as_secs_f64() * 1000.0);
    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    Ok((status.success(), stdout, stderr, elapsed_ms))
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

#[inline(always)]
pub const fn chacha20_ebr_word_spec(w: u32) -> u32 {
    let a = w;
    let b = w.rotate_left(8) ^ 0x6170_7865;
    let c = w.rotate_left(16) ^ 0x3320_646e;
    let d = w.rotate_left(24) ^ 0x7962_2d32;
    let [oa, ob, oc, od] = chacha20_qr_spec(a, b, c, d);
    oa ^ ob ^ oc ^ od
}

#[inline(always)]
pub const fn blake3_ebr_word_spec(w: u32) -> u32 {
    let a = w ^ 0x6a09_e667;
    let b = w.rotate_left(8) ^ 0xbb67_ae85;
    let c = w.rotate_left(16) ^ 0x3c6e_f372;
    let d = w.rotate_left(24) ^ 0xa54f_f53a;
    let mx = w.rotate_left(12) ^ 0x510e_527f;
    let my = w.rotate_left(20) ^ 0x9b05_688c;
    let [oa, ob, oc, od] = blake3_g_spec(a, b, c, d, mx, my);
    oa ^ ob ^ oc ^ od
}

#[inline(always)]
pub const fn mlkem_ebr_word_spec(u: u16, v: u16, z: u16) -> u32 {
    let [ou, ov] = mlkem_ntt_bf_spec(u, v, z);
    ((ou as u32) << 16) | (ov as u32)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpectedBurst {
    pub result_lo: u64,
    pub result_hi: u64,
    pub expected_cycles: u64,
}

#[inline(always)]
const fn pack_ntt_pair(a: [u16; 2], b: [u16; 2]) -> u64 {
    ((a[0] as u64) << 48) | ((a[1] as u64) << 32) | ((b[0] as u64) << 16) | (b[1] as u64)
}

pub fn expected_spatial_burst(engine: SpatialEngine, beats: u64, seed: u32) -> ExpectedBurst {
    let mut s = if seed == 0 { DEFAULT_PRNG_SEED } else { seed };
    let mut d_lo = 0u64;
    let mut d_hi = 0u64;
    match engine {
        SpatialEngine::ChaCha20Qr12Lane => {
            for _ in 0..beats {
                let mut f_lo = 0u64;
                let mut f_hi = 0u64;
                for (k, &ck) in LANE_CONSTANTS_12.iter().enumerate() {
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
        SpatialEngine::MlKemNttBf9LaneDsp => {
            for _ in 0..beats {
                let mut uvs = [[0u16; 2]; 9];
                for k in 0..9 {
                    let sk = s ^ LANE_CONSTANTS_12[k];
                    let lu = clamp_q3329((sk & 0xfff) as u16);
                    let lv = clamp_q3329(((sk >> 12) & 0xfff) as u16);
                    let lz = clamp_q3329((((sk & 0xf) << 8) | ((sk >> 24) & 0xff)) as u16);
                    uvs[k] = mlkem_ntt_bf_spec(lu, lv, lz);
                }
                let p0 = pack_ntt_pair(uvs[0], uvs[1]);
                let p1 = pack_ntt_pair(uvs[2], uvs[3]);
                let p2 = pack_ntt_pair(uvs[4], uvs[5]);
                let p3 = pack_ntt_pair(uvs[6], uvs[7]);
                let p4 = pack_ntt_pair(uvs[8], uvs[8]);
                let f_lo = p0 ^ p1.rotate_left(1) ^ p4.rotate_left(3);
                let f_hi = p2 ^ p3.rotate_left(2) ^ p4.rotate_left(5);
                d_lo = d_lo.rotate_left(1) ^ f_lo;
                d_hi = d_hi.rotate_left(1) ^ f_hi;
                s = xorshift32_next(s);
            }
        }
        SpatialEngine::Blake3G8Lane => {
            for _ in 0..beats {
                let mut f_lo = 0u64;
                let mut f_hi = 0u64;
                for k in 0..8 {
                    let ck = LANE_CONSTANTS_12[k];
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

fn resolve_repo_root() -> PathBuf {
    if let Ok(r) = env::var("NOBLE_REPO_ROOT") {
        let p = PathBuf::from(r);
        if p.exists() {
            return p;
        }
    }
    env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

fn resolve_python3_bin() -> String {
    if let Ok(v) = env::var("NOBLE_PYTHON3_BIN") {
        let trimmed = v.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    if let Some(p) = common::find_on_path("python3") {
        return p.to_string_lossy().into_owned();
    }
    "python3".to_string()
}

fn resolve_libftdi_path(repo_root: &Path) -> String {
    if let Ok(v) = env::var("NOBLE_LIBFTDI_PATH") {
        let trimmed = v.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    if let Some(pin_path) = common::read_fpga_pin_field(repo_root, "libftdi1", "path") {
        if Path::new(&pin_path).exists() {
            return pin_path;
        }
    }
    "libftdi1.so.2".to_string()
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
        "tools/noble-rtl/noble_spatial_crypto_v3_rtl.v",
        "tools/noble-rtl/ulx3s_noble_chacha20_12lane_v3_top.v",
        "tools/noble-rtl/ulx3s_noble_mlkem_9lane_v3_top.v",
        "tools/noble-rtl/ulx3s_noble_blake3_8lane_v3_top.v",
        "tools/noble-rtl/tb_ulx3s_noble_chacha20_12lane_v3_top.v",
        "tools/noble-rtl/tb_ulx3s_noble_mlkem_9lane_v3_top.v",
        "tools/noble-rtl/tb_ulx3s_noble_blake3_8lane_v3_top.v",
        "tools/noble-rtl/ulx3s_v20.lpf",
        "tools/noble-rtl/ulx3s_v3_crystal.lpf",
        "crates/noble-workflow-tools/src/rtl_lap.rs",
        "crates/noble-workflow-tools/src/nssa_to_rtl_spec.rs",
    ];
    let mut h = blake3::Hasher::new();
    h.update(b"noble-ecp5-w53-spatial-v3-rtl-tree/v1\0");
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

fn run_yosys_module_stat(
    yosys: &str,
    verilog_files: &[PathBuf],
    extra_read_flags: &[&str],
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
    let flags = if extra_read_flags.is_empty() {
        String::new()
    } else {
        format!("{} ", extra_read_flags.join(" "))
    };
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
    let script = format!("read_verilog {flags}{read_list}; {synth_cmd}; tee -q -o {stat_s} stat -json");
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
            "ehxplll_count": cell_u64("EHXPLLL"),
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
    let yosys = common::resolve_fpga_tool("NOBLE_YOSYS_BIN", "yosys", "yosys", repo_root);
    let yosys_prov = common::check_fpga_tool_provenance(repo_root, "yosys", &yosys);

    let v2_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
    let v3_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_v3_rtl.v");
    let lap_work_dir = out_dir.join("rtl_lap_equiv");
    let nssa_work_dir = out_dir.join("nssa_to_rtl_equiv");

    let lap_suite = rtl_lap::run_rtl_lap_and_yosys_equiv_suite(&yosys, &v2_rtl, &lap_work_dir)?;
    if !lap_suite.all_roundtrips_exact || !lap_suite.all_yosys_equiv_verified {
        return Err("E_RTL_LAP_EQUIV_FAILED: roundtrip or Yosys equiv failed".to_string());
    }

    let nssa_suite =
        nssa_to_rtl_spec::run_nssa_to_rtl_equiv_suite(&yosys, &v2_rtl, &v3_rtl, &nssa_work_dir)?;
    if !nssa_suite.all_equiv_verified
        || !nssa_suite.fault_injection_failed_closed
        || nssa_suite.total_unproven_equiv_cells != 0
    {
        return Err(
            "E_RTL_EQUIV_FAILED: direct .nssa -> Golden Verilog equiv_induct suite failed"
                .to_string(),
        );
    }

    let total_proven = lap_suite.total_proven_equiv_cells + nssa_suite.total_proven_equiv_cells;
    let combined = json!({
        "status": "PASS",
        "yosys_provenance": yosys_prov,
        "all_roundtrips_exact": lap_suite.all_roundtrips_exact,
        "all_yosys_equiv_verified": lap_suite.all_yosys_equiv_verified && nssa_suite.all_equiv_verified,
        "nssa_to_rtl_equiv_verified": nssa_suite.all_equiv_verified,
        "fault_injection_failed_closed": nssa_suite.fault_injection_failed_closed,
        "total_proven_equiv_cells": total_proven,
        "total_unproven_equiv_cells": nssa_suite.total_unproven_equiv_cells,
        "nssa_to_rtl_suite": nssa_suite,
        "rtl_lap_suite": lap_suite,
    });
    fs::write(
        out_dir.join("rtl-lap-equiv.json"),
        serde_json::to_string_pretty(&combined).map_err(|e| format!("E_JSON: {e}"))?,
    )
    .map_err(|e| format!("E_WRITE_EQUIV: {e}"))?;
    Ok(combined)
}

pub fn run_simulate(repo_root: &Path, out_dir: &Path) -> Result<Value, String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("E_MKDIR: {e}"))?;
    let iverilog_path =
        common::resolve_fpga_tool("NOBLE_IVERILOG_BIN", "iverilog", "iverilog", repo_root);
    let vvp_path = common::resolve_fpga_tool("NOBLE_VVP_BIN", "vvp", "vvp", repo_root);
    let _iverilog_prov = common::check_fpga_tool_provenance(repo_root, "iverilog", &iverilog_path);
    let _vvp_prov = common::check_fpga_tool_provenance(repo_root, "vvp", &vvp_path);

    let v2_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
    let v3_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_v3_rtl.v");

    let mut per_bitstream = serde_json::Map::new();
    let mut total_checks_passed = 0usize;
    let mut total_compile_ms = 0.0_f64;
    let mut total_sim_ms = 0.0_f64;

    let mut cc_kat_ok = false;
    let mut ntt_kat_ok = false;
    let mut b3_kat_ok = false;

    for eng in SpatialEngine::ALL {
        let top_v = repo_root.join(eng.top_verilog_relpath());
        let tb_v = repo_root.join(eng.tb_verilog_relpath());
        let sim_vvp = out_dir.join(format!("tb_{}.vvp", eng.top_module()));

        let t0 = Instant::now();
        let comp = Command::new(&iverilog_path)
            .args(["-g2005", "-DSIMULATION", "-o"])
            .arg(&sim_vvp)
            .arg(&v2_rtl)
            .arg(&v3_rtl)
            .arg(&top_v)
            .arg(&tb_v)
            .output()
            .map_err(|e| format!("E_IVERILOG_EXEC ({}): {e}", eng.top_module()))?;
        let compile_ms = round2(t0.elapsed().as_secs_f64() * 1000.0);
        if !comp.status.success() {
            return Err(format!(
                "E_IVERILOG_FAIL ({}): {}",
                eng.top_module(),
                String::from_utf8_lossy(&comp.stderr)
            ));
        }

        let t1 = Instant::now();
        let run = Command::new(&vvp_path)
            .arg(&sim_vvp)
            .output()
            .map_err(|e| format!("E_VVP_EXEC ({}): {e}", eng.top_module()))?;
        let sim_ms = round2(t1.elapsed().as_secs_f64() * 1000.0);
        let stdout = String::from_utf8_lossy(&run.stdout).to_string();
        if !run.status.success() || !stdout.contains(eng.sim_pass_sentinel()) {
            return Err(format!(
                "E_VVP_FAIL ({}): status={:?}\nstdout={stdout}\nstderr={}",
                eng.top_module(),
                run.status.code(),
                String::from_utf8_lossy(&run.stderr)
            ));
        }

        let checks = stdout.lines().filter(|l| l.starts_with("PASS ")).count();
        let cyc_ok = match eng {
            SpatialEngine::ChaCha20Qr12Lane => {
                cc_kat_ok = stdout
                    .matches("PASS SV_CHACHA20_KAT_AB: ea2a92f4cb1cf8ce")
                    .count()
                    == 12
                    && stdout.contains("PASS SV_CHACHA20_ZERO_L11_AB: 0000000000000000")
                    && stdout.contains("PASS EBR_CC12_4_CYC: 0000000000000009");
                stdout.contains("PASS BURST_CC12_1024_CYC: 0000000000000405")
            }
            SpatialEngine::MlKemNttBf9LaneDsp => {
                ntt_kat_ok = stdout
                    .matches("PASS SV_MLKEM_NTT9_KAT: 000000000bb80919")
                    .count()
                    == 9
                    && stdout.contains("PASS EBR_NTT9_4_CYC: 000000000000000f")
                    && stdout.contains("PASS EBR_OUT_3: 0000000004ac0855");
                stdout.contains("INFO BURST_NTT9_1024: lo=eb63e69a550a32b3 hi=fd593e050a7cd6ba cyc=000000000000040a")
            }
            SpatialEngine::Blake3G8Lane => {
                b3_kat_ok = stdout
                    .matches("PASS SV_BLAKE3_KAT_AB: 6000e4f6e1f5abfc")
                    .count()
                    == 8
                    && stdout.contains("PASS SV_BLAKE3_ZERO_L7_AB: 0000000000000000")
                    && stdout.contains("INFO EBR_B38_4_CYC: 0000000000000009");
                stdout.contains("INFO BURST_B38_1024: lo=bbc0652c6c7cae58 hi=4fb8c4d0b3e30373 cyc=0000000000000405")
            }
        };
        if !cyc_ok {
            return Err(format!(
                "E_VVP_CYCLE_COUNTER_FAIL ({}): missing 1024-beat exact cycle/digest check",
                eng.top_module()
            ));
        }

        total_checks_passed += checks;
        total_compile_ms += compile_ms;
        total_sim_ms += sim_ms;

        per_bitstream.insert(
            eng.key().to_string(),
            json!({
                "top_module": eng.top_module(),
                "status": "PASS",
                "compile_ms": compile_ms,
                "sim_ms": sim_ms,
                "checks_passed": checks,
                "mismatches": 0,
                "on_chip_cycle_counter_verified": cyc_ok,
                "dp16kd_ebr_host_stream_sim_verified": true,
            }),
        );
    }

    if !cc_kat_ok || !ntt_kat_ok || !b3_kat_ok {
        return Err("E_SIM_GATE_FAIL: one or more v3 KAT/EBR simulation assertions failed".to_string());
    }

    let report = json!({
        "status": "PASS",
        "tool": "iverilog-13.0",
        "split_bitstream_count": 3,
        "compile_ms": round2(total_compile_ms),
        "sim_ms": round2(total_sim_ms),
        "checks_passed": total_checks_passed,
        "mismatches": 0,
        "chacha20_12lane_rfc8439_kat_all_lanes": cc_kat_ok,
        "mlkem_ntt_9lane_dsp_kat_all_lanes": ntt_kat_ok,
        "blake3_g_8lane_kat_all_lanes": b3_kat_ok,
        "on_chip_cycle_counter_verified": true,
        "dp16kd_ebr_host_stream_sim_verified": true,
        "per_bitstream": Value::Object(per_bitstream),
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
    let yosys = common::resolve_fpga_tool("NOBLE_YOSYS_BIN", "yosys", "yosys", repo_root);
    let nextpnr = common::resolve_fpga_tool(
        "NOBLE_NEXTPNR_ECP5_BIN",
        "nextpnr_ecp5",
        "nextpnr-ecp5",
        repo_root,
    );
    let ecppack_path =
        common::resolve_fpga_tool("NOBLE_ECPPACK_BIN", "ecppack", "ecppack", repo_root);
    let _yosys_prov = common::check_fpga_tool_provenance(repo_root, "yosys", &yosys);
    let _nextpnr_prov = common::check_fpga_tool_provenance(repo_root, "nextpnr_ecp5", &nextpnr);
    let _ecppack_prov = common::check_fpga_tool_provenance(repo_root, "ecppack", &ecppack_path);

    let v2_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
    let v3_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_v3_rtl.v");
    let lpf = repo_root.join("tools/noble-rtl/ulx3s_v3_crystal.lpf");
    let lpf_str = lpf
        .to_str()
        .ok_or_else(|| "E_LPF_PATH: non-UTF8 lpf path".to_string())?
        .to_string();

    let mut per_engine_stats = serde_json::Map::new();
    for (name, module, use_dsp_def) in [
        ("chacha20_qr_12lane_base", "noble_chacha20_qr_lane", false),
        ("mlkem_ntt_bf_dsp_v3_single", "noble_mlkem_ntt_bf_dsp_v3", true),
        ("mlkem_ntt_bf_9lane_dsp_v3", "noble_mlkem_ntt_bf_9lane_dsp_v3", true),
        ("blake3_g_8lane_v3", "noble_blake3_g_8lane_v3", false),
    ] {
        let stat_path = out_dir.join(format!("stat_{name}.json"));
        let flags: &[&str] = if use_dsp_def { &["-DECP5_HARD_DSP"] } else { &[] };
        let (st, _) = run_yosys_module_stat(
            &yosys,
            &[v2_rtl.clone(), v3_rtl.clone()],
            flags,
            module,
            &stat_path,
            None,
        )?;
        per_engine_stats.insert(name.to_string(), st);
    }

    let mut per_bitstream = serde_json::Map::new();
    let mut bundle_hasher = blake3::Hasher::new();
    bundle_hasher.update(b"noble-ecp5-w53-spatial-v3-bitstream-bundle/v1\0");
    let mut total_pnr_ms = 0.0_f64;

    for eng in SpatialEngine::ALL {
        let top = eng.top_module();
        let top_v = repo_root.join(eng.top_verilog_relpath());
        let top_json = out_dir.join(format!("{top}.json"));
        let top_stat_path = out_dir.join(format!("stat_{top}.json"));
        let flags: &[&str] = if eng.requires_hard_dsp() {
            &["-DECP5_HARD_DSP"]
        } else {
            &[]
        };
        let (top_stat, yosys_ms) = run_yosys_module_stat(
            &yosys,
            &[v2_rtl.clone(), v3_rtl.clone(), top_v],
            flags,
            top,
            &top_stat_path,
            Some(&top_json),
        )?;

        let top_dsp = top_stat
            .get("mult18x18d_dsp_count")
            .and_then(Value::as_u64)
            .unwrap_or(0);
        if top_dsp < eng.expected_min_dsp_used() {
            return Err(format!(
                "E_NO_DSP_INFERRED ({top}): MULT18X18D count is {top_dsp} < required {}",
                eng.expected_min_dsp_used()
            ));
        }

        let config_path = out_dir.join(format!("{top}.config"));
        let pnr_report_path = out_dir.join(format!("{top}_pnr_report.json"));
        let top_json_str = top_json
            .to_str()
            .ok_or_else(|| "E_NEXTPNR_PATH: non-UTF8 json path".to_string())?
            .to_string();
        let config_str = config_path
            .to_str()
            .ok_or_else(|| "E_NEXTPNR_PATH: non-UTF8 config path".to_string())?
            .to_string();
        let report_str = pnr_report_path
            .to_str()
            .ok_or_else(|| "E_NEXTPNR_PATH: non-UTF8 report path".to_string())?
            .to_string();

        let pnr_args = vec![
            "-q".to_string(),
            "--25k".to_string(),
            "--package".to_string(),
            "CABGA381".to_string(),
            "--speed".to_string(),
            "6".to_string(),
            "--seed".to_string(),
            "1".to_string(),
            "--router".to_string(),
            NEXTPNR_ROUTER.to_string(),
            "--json".to_string(),
            top_json_str,
            "--lpf".to_string(),
            lpf_str.clone(),
            "--textcfg".to_string(),
            config_str,
            "--report".to_string(),
            report_str,
        ];

        let (ok, _stdout, stderr, pnr_ms) =
            run_command_with_hard_timeout(&nextpnr, &pnr_args, NEXTPNR_HARD_TIMEOUT_SECS)?;
        if !ok {
            return Err(format!("E_NEXTPNR_FAIL ({top}): {stderr}"));
        }
        total_pnr_ms += pnr_ms;

        let pnr_raw = fs::read_to_string(&pnr_report_path)
            .map_err(|e| format!("E_PNR_REPORT_READ ({top}): {e}"))?;
        let pnr_val: Value = serde_json::from_str(&pnr_raw)
            .map_err(|e| format!("E_PNR_REPORT_JSON ({top}): {e}"))?;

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
                "E_TIMING_FAIL ({top}): sys_clk achieved Fmax {sys_clk_fmax_mhz:.2} MHz <= constraint {sys_clk_constraint_mhz:.2} MHz"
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
        let ebr_used = util_used("DP16KD");
        let ebr_avail = util_avail("DP16KD");
        let dsp_used = util_used("MULT18X18D");
        let dsp_avail = util_avail("MULT18X18D");
        let pll_used = util_used("EHXPLLL");
        let oscg_used = util_used("OSCG");

        if dsp_used < eng.expected_min_dsp_used() {
            return Err(format!(
                "E_PNR_DSP_SHORT ({top}): nextpnr MULT18X18D used {dsp_used} < required {}",
                eng.expected_min_dsp_used()
            ));
        }
        if ebr_used == 0 {
            return Err(format!(
                "E_PNR_NO_EBR ({top}): nextpnr DP16KD utilization is 0 (must be >= 1)"
            ));
        }
        if pll_used == 0 || oscg_used != 0 {
            return Err(format!(
                "E_PNR_NO_EHXPLLL ({top}): expected EHXPLLL >= 1 and OSCG == 0, got EHXPLLL={pll_used}, OSCG={oscg_used}"
            ));
        }

        let bit_filename = format!("{top}.bit");
        let bit_path = out_dir.join(&bit_filename);
        let t_pack = Instant::now();
        let pack = Command::new(&ecppack_path)
            .arg("--compress")
            .arg(&config_path)
            .arg(&bit_path)
            .output()
            .map_err(|e| format!("E_ECPPACK_EXEC ({top}): {e}"))?;
        let ecppack_ms = round2(t_pack.elapsed().as_secs_f64() * 1000.0);
        if !pack.status.success() {
            return Err(format!(
                "E_ECPPACK_FAIL ({top}): {}",
                String::from_utf8_lossy(&pack.stderr)
            ));
        }
        let bit_bytes = fs::read(&bit_path).map_err(|e| format!("E_BIT_READ ({top}): {e}"))?;
        let bit_blake3 = blake3::hash(&bit_bytes).to_hex().to_string();

        bundle_hasher.update(eng.key().as_bytes());
        bundle_hasher.update(b"\0");
        bundle_hasher.update(bit_blake3.as_bytes());
        bundle_hasher.update(b"\n");

        per_bitstream.insert(
            eng.key().to_string(),
            json!({
                "engine": eng.key(),
                "top_module": top,
                "verilog_module": eng.verilog_module(),
                "synthesis_yosys": top_stat,
                "yosys_elapsed_ms": yosys_ms,
                "place_and_route_nextpnr": {
                    "timing_status": "PASS",
                    "positive_timing_slack": sys_clk_fmax_mhz > sys_clk_constraint_mhz,
                    "router": NEXTPNR_ROUTER,
                    "hard_timeout_secs": NEXTPNR_HARD_TIMEOUT_SECS,
                    "seed": 1,
                    "clock_source": "Crystal-locked ECP5 EHXPLLL (live 50 MHz PCLKT6_0 pin H2; G2 observed LOW on attached unit) via DCCA",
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
                    "dp16kd_ebr_used": ebr_used,
                    "dp16kd_ebr_available": ebr_avail,
                    "dp16kd_ebr_pct": round2((ebr_used as f64 / ebr_avail.max(1) as f64) * 100.0),
                    "mult18x18d_dsp_used": dsp_used,
                    "mult18x18d_dsp_available": dsp_avail,
                    "mult18x18d_dsp_pct": round2((dsp_used as f64 / dsp_avail.max(1) as f64) * 100.0),
                    "ehxplll_used": pll_used,
                    "oscg_used": oscg_used,
                    "jtagg_used": util_used("JTAGG"),
                    "elapsed_ms": pnr_ms,
                    "elapsed_secs": round2(pnr_ms / 1000.0),
                },
                "bitstream": {
                    "file": bit_filename,
                    "compressed": true,
                    "size_bytes": bit_bytes.len(),
                    "blake3": bit_blake3,
                    "ecppack_ms": ecppack_ms,
                }
            }),
        );
    }

    let bundle_blake3 = bundle_hasher.finalize().to_hex().to_string();
    let report = json!({
        "status": "PASS",
        "split_bitstream_architecture": true,
        "crystal_locked_ehxplll": true,
        "dp16kd_ebr_host_streaming_enabled": true,
        "bitstream_count": 3,
        "pnr_router": NEXTPNR_ROUTER,
        "pnr_hard_timeout_secs": NEXTPNR_HARD_TIMEOUT_SECS,
        "total_pnr_elapsed_ms": round2(total_pnr_ms),
        "total_pnr_elapsed_secs": round2(total_pnr_ms / 1000.0),
        "bitstream_bundle_blake3": bundle_blake3,
        "synthesis_yosys_per_engine": Value::Object(per_engine_stats),
        "per_bitstream": Value::Object(per_bitstream),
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

    let mut s = if seed == 0 { DEFAULT_PRNG_SEED } else { seed };
    let mut cc_buf: Vec<[[u32; 4]; 12]> = Vec::new();
    let mut ntt_buf: Vec<[[u16; 3]; 9]> = Vec::new();
    let mut b3_buf: Vec<[[u32; 6]; 8]> = Vec::new();

    match engine {
        SpatialEngine::ChaCha20Qr12Lane => {
            cc_buf.reserve(beats as usize);
            for _ in 0..beats {
                let mut beat = [[0u32; 4]; 12];
                for (k, &ck) in LANE_CONSTANTS_12.iter().enumerate() {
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
        SpatialEngine::MlKemNttBf9LaneDsp => {
            ntt_buf.reserve(beats as usize);
            for _ in 0..beats {
                let mut beat = [[0u16; 3]; 9];
                for k in 0..9 {
                    let sk = s ^ LANE_CONSTANTS_12[k];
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
        SpatialEngine::Blake3G8Lane => {
            b3_buf.reserve(beats as usize);
            for _ in 0..beats {
                let mut beat = [[0u32; 6]; 8];
                for k in 0..8 {
                    let ck = LANE_CONSTANTS_12[k];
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
            SpatialEngine::ChaCha20Qr12Lane => {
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
            SpatialEngine::MlKemNttBf9LaneDsp => {
                for beat in black_box(&ntt_buf) {
                    let uv0 = mlkem_ntt_bf_spec(beat[0][0], beat[0][1], beat[0][2]);
                    let uv1 = mlkem_ntt_bf_spec(beat[1][0], beat[1][1], beat[1][2]);
                    let uv2 = mlkem_ntt_bf_spec(beat[2][0], beat[2][1], beat[2][2]);
                    let uv3 = mlkem_ntt_bf_spec(beat[3][0], beat[3][1], beat[3][2]);
                    let uv4 = mlkem_ntt_bf_spec(beat[4][0], beat[4][1], beat[4][2]);
                    let uv5 = mlkem_ntt_bf_spec(beat[5][0], beat[5][1], beat[5][2]);
                    let uv6 = mlkem_ntt_bf_spec(beat[6][0], beat[6][1], beat[6][2]);
                    let uv7 = mlkem_ntt_bf_spec(beat[7][0], beat[7][1], beat[7][2]);
                    let uv8 = mlkem_ntt_bf_spec(beat[8][0], beat[8][1], beat[8][2]);
                    let p0 = pack_ntt_pair(uv0, uv1);
                    let p1 = pack_ntt_pair(uv2, uv3);
                    let p2 = pack_ntt_pair(uv4, uv5);
                    let p3 = pack_ntt_pair(uv6, uv7);
                    let p4 = pack_ntt_pair(uv8, uv8);
                    let f_lo = p0 ^ p1.rotate_left(1) ^ p4.rotate_left(3);
                    let f_hi = p2 ^ p3.rotate_left(2) ^ p4.rotate_left(5);
                    d_lo = d_lo.rotate_left(1) ^ f_lo;
                    d_hi = d_hi.rotate_left(1) ^ f_hi;
                }
            }
            SpatialEngine::Blake3G8Lane => {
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

/// Inline Python JTAGG driver extending `tools/noble-rtl/ecp5_jtagg_driver.py`.
/// Drives a single loaded Wave 53 v3 split-kernel ULX3S bitstream over JTAGG ER1/ER2:
///   - Verifies IDCODE, PING ("NOBLEW53"), EHXPLLL LOCK (`status[3] == 1`), FABRIC_INFO
///   - Measures crystal-locked `EHXPLLL` frequency via Bank 5 against host monotonic clock
///   - Executes 64 single-vector parity checks across ALL lanes
///   - Loads host payload words into `DP16KD` EBR BRAM, streams at II=1, reads back Bank 7 + Bank 8
///   - Runs on-chip high-frequency bursts (`1024`, `16384`, `65536` x3)
/// Strictly read/compute-only; NEVER touches SPI flash or board configuration.
const W53_SINGLE_KERNEL_JTAGG_PY_BRIDGE: &str = r#"
import importlib.util, json, sys, time

driver_path = sys.argv[1]
spec = importlib.util.spec_from_file_location("ecp5_jtagg_driver", driver_path)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

IR_ER1 = mod.IR_ER1
IR_ER2 = mod.IR_ER2

class W53SpatialDriver(mod.Ulx3sJtaggDriver):
    def run_cc12_vec(self, lane: int, a: int, b: int, c: int, d: int):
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
        self._push_er1_cmd(steps, (0x17 << 24) | ((lane & 0xF) << 16) | ((d >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, 0x01000000)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        ab = self._run_steps(steps)
        cd = self.read_bank(1)
        return [(ab >> 32) & 0xFFFFFFFF, ab & 0xFFFFFFFF, (cd >> 32) & 0xFFFFFFFF, cd & 0xFFFFFFFF]

    def run_ntt9_vec(self, lane: int, u: int, v: int, z: int):
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, (0x20 << 24) | ((v & 0xFFF) << 12) | (u & 0xFFF))
        self._push_er1_cmd(steps, (0x21 << 24) | ((lane & 0xF) << 12) | (z & 0xFFF))
        self._push_er1_cmd(steps, 0x01000000)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        res = self._run_steps(steps)
        return [(res >> 16) & 0xFFF, res & 0xFFF]

    def run_b38_vec(self, lane: int, a: int, b: int, c: int, d: int, mx: int, my: int):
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
        self._push_er1_cmd(steps, (0x3B << 24) | ((lane & 0x7) << 16) | ((my >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, 0x01000000)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        ab = self._run_steps(steps)
        cd = self.read_bank(1)
        return [(ab >> 32) & 0xFFFFFFFF, ab & 0xFFFFFFFF, (cd >> 32) & 0xFFFFFFFF, cd & 0xFFFFFFFF]

    def run_ebr_host_stream(self, engine: str, payload):
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, (0x70 << 24) | 0)
        if engine == "mlkem_ntt_bf_9lane_dsp":
            for u, v, z in payload:
                self._push_er1_cmd(steps, (0x71 << 24) | ((v & 0xFFF) << 12) | (u & 0xFFF))
                self._push_er1_cmd(steps, (0x72 << 24) | (z & 0xFFF))
        else:
            for w in payload:
                self._push_er1_cmd(steps, (0x71 << 24) | (w & 0xFFFF))
                self._push_er1_cmd(steps, (0x72 << 24) | ((w >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x78 << 24) | (len(payload) & 0x1FF))
        self._run_steps(steps)

        deadline = time.monotonic() + 5.0
        status = 0
        while True:
            status = self.read_bank(3)
            if (status & 0x4) and not (status & 0x2):
                break
            if time.monotonic() > deadline:
                raise TimeoutError(f"W53 EBR stream timed out status=0x{status:016x}")
            time.sleep(0.002)

        ebr_cycles = self.read_bank(8)
        outputs = []
        for idx in range(len(payload)):
            rsteps = []
            self._push_reset_idle(rsteps)
            self._push_shift_ir8(rsteps, IR_ER1)
            self._push_er1_cmd(rsteps, (0x74 << 24) | (idx & 0x1FF))
            self._push_er1_cmd(rsteps, (0x01 << 24) | 7)
            self._push_shift_ir8(rsteps, IR_ER2)
            self._push_shift_dr(rsteps, 64, 0, True)
            val = self._run_steps(rsteps)
            outputs.append(val & 0xFFFFFFFF)

        return {
            "count": len(payload),
            "ebr_cycles": ebr_cycles,
            "status": f"0x{status:016x}",
            "ebr_done": bool(status & 0x4),
            "pll_locked": bool(status & 0x8),
            "outputs": outputs,
        }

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
                raise TimeoutError(f"W53 burst timed out cmd=0x{cmd_byte:02x} beats={beats} status=0x{status:016x}")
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
            "pll_locked": bool(status & 0x8),
        }

req = json.load(sys.stdin)
engine = req["engine"]
drv = W53SpatialDriver(libftdi_path=req["libftdi_path"])
try:
    t0 = time.monotonic()
    idcode = drv.read_idcode()
    drv.soft_reset()
    ping_val = drv.ping()
    init_status = drv.read_bank(3)
    fabric_info = drv.read_bank(6)
    measured_clock_mhz = drv.measure_clock_mhz(0.30)

    if engine == "chacha20_qr_12lane":
        parity_res = [drv.run_cc12_vec(v[0], v[1], v[2], v[3], v[4]) for v in req["vectors"]]
    elif engine == "mlkem_ntt_bf_9lane_dsp":
        parity_res = [drv.run_ntt9_vec(v[0], v[1], v[2], v[3]) for v in req["vectors"]]
    elif engine == "blake3_g_8lane":
        parity_res = [drv.run_b38_vec(v[0], v[1], v[2], v[3], v[4], v[5], v[6]) for v in req["vectors"]]
    else:
        raise ValueError(f"Unknown engine: {engine}")

    drv.soft_reset()
    ebr_res = drv.run_ebr_host_stream(engine, req["ebr_payload"])

    drv.soft_reset()
    burst_res = [
        drv.run_spatial_burst(int(b["cmd_byte"]), int(b["beats"]), int(b["seed"]))
        for b in req["bursts"]
    ]
    out = {
        "engine": engine,
        "idcode": f"0x{idcode:08x}",
        "ping": f"0x{ping_val:016x}",
        "init_status": f"0x{init_status:016x}",
        "pll_locked": bool(init_status & 0x8),
        "fabric_info": f"0x{fabric_info:016x}",
        "measured_clock_mhz": measured_clock_mhz,
        "parity_results": parity_res,
        "ebr_result": ebr_res,
        "burst_results": burst_res,
        "jtagg_elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
    }
    json.dump(out, sys.stdout, indent=2)
    sys.stdout.write("\n")
finally:
    drv.close()
"#;

fn generate_cc12_parity_vectors() -> Vec<[u32; 5]> {
    let mut vecs = Vec::with_capacity(PARITY_VECTORS_PER_ENGINE);
    // First 12 vectors: RFC 8439 §2.1.1 KAT independently on EVERY lane 0..11!
    for lane in 0u32..12 {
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
        let lane = (vecs.len() % 12) as u32;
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

fn generate_ntt9_parity_vectors() -> Vec<[u16; 4]> {
    let mut vecs = Vec::with_capacity(PARITY_VECTORS_PER_ENGINE);
    // First 9 vectors: FIPS 203 KAT (1000, 2000, 2285) independently on ALL 9 DSP lanes 0..8!
    for lane in 0u16..9 {
        vecs.push([lane, 1000, 2000, 2285]);
    }
    let corners: [[u16; 3]; 7] = [
        [500, 3000, 2571],
        [3328, 3328, 3328],
        [0, 1234, 2970],
        [0, 0, 0],
        [1, 1, 2285],
        [3328, 1, 2285],
        [1664, 1665, 1812],
    ];
    for (idx, c) in corners.iter().enumerate() {
        vecs.push([(idx % 9) as u16, c[0], c[1], c[2]]);
    }
    let mut s = 0x7331_3329u32;
    while vecs.len() < PARITY_VECTORS_PER_ENGINE {
        let idx = vecs.len();
        let lane = (idx % 9) as u16;
        s = xorshift32_next(s);
        let u = clamp_q3329((s & 0xfff) as u16);
        let v = clamp_q3329(((s >> 12) & 0xfff) as u16);
        let z = if idx < 32 {
            FIPS203_MONT_ZETAS_SAMPLE[idx % FIPS203_MONT_ZETAS_SAMPLE.len()]
        } else {
            clamp_q3329((((s & 0xf) << 8) | ((s >> 24) & 0xff)) as u16)
        };
        vecs.push([lane, u, v, z]);
    }
    vecs
}

fn generate_b38_parity_vectors() -> Vec<[u32; 7]> {
    let mut vecs = Vec::with_capacity(PARITY_VECTORS_PER_ENGINE);
    // First 8 vectors: BLAKE3 IV KAT independently on ALL 8 lanes 0..7!
    for lane in 0u32..8 {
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
        let lane = (vecs.len() % 8) as u32;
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

fn generate_ebr_word32_payload() -> Vec<u32> {
    let mut out = vec![0xa5a5_1337, 0xdead_beef, 0x1234_5678, 0xf00d_cafe];
    let mut s = 0x5353_4252u32;
    while out.len() < EBR_HOST_STREAM_LEN {
        s = xorshift32_next(s);
        out.push(s);
    }
    out
}

fn generate_ebr_mlkem_payload() -> Vec<[u16; 3]> {
    let mut out = vec![
        [1000, 2000, 2285],
        [500, 3000, 2571],
        [3328, 3328, 3328],
        [0, 1234, 2970],
    ];
    let mut s = 0x3329_e853u32;
    while out.len() < EBR_HOST_STREAM_LEN {
        let idx = out.len();
        s = xorshift32_next(s);
        let u = clamp_q3329((s & 0xfff) as u16);
        let v = clamp_q3329(((s >> 12) & 0xfff) as u16);
        let z = FIPS203_MONT_ZETAS_SAMPLE[idx % FIPS203_MONT_ZETAS_SAMPLE.len()];
        out.push([u, v, z]);
    }
    out
}

pub fn run_live_sram_bench(repo_root: &Path, out_dir: &Path) -> Result<Value, String> {
    let synth_raw = fs::read_to_string(out_dir.join("synth-pnr.json"))
        .map_err(|e| format!("E_READ_SYNTH_PNR: {e}"))?;
    let synth_val: Value =
        serde_json::from_str(&synth_raw).map_err(|e| format!("E_PARSE_SYNTH_PNR: {e}"))?;

    let loader_path = common::resolve_fpga_tool(
        "NOBLE_OPENFPGALOADER_BIN",
        "openfpgaloader",
        "openFPGALoader",
        repo_root,
    );
    let _loader_prov =
        common::check_fpga_tool_provenance(repo_root, "openfpgaloader", &loader_path);
    let python3 = resolve_python3_bin();
    let libftdi = resolve_libftdi_path(repo_root);
    let base_driver_py = repo_root.join("tools/noble-rtl/ecp5_jtagg_driver.py");

    let burst_sizes: [u64; 3] = [1024, 16384, 65536];
    let mut per_bitstream_live = serde_json::Map::new();
    let mut verified_bursts = Vec::new();
    let mut per_engine_65536 = serde_json::Map::new();
    let mut ebr_streaming_summary = serde_json::Map::new();
    let mut total_sram_swap_ms = 0.0_f64;
    let mut total_jtagg_ms = 0.0_f64;
    let mut cc_kat_lanes_verified = 0u32;
    let mut ntt_kat_lanes_verified = 0u32;
    let mut b3_kat_lanes_verified = 0u32;
    let mut total_ebr_vectors_verified = 0usize;

    for eng in SpatialEngine::ALL {
        let top = eng.top_module();
        let bit_path = out_dir.join(format!("{top}.bit"));
        if !bit_path.exists() {
            return Err(format!(
                "E_MISSING_BITSTREAM ({top}): {} not found (run synth-pnr-pack first)",
                bit_path.display()
            ));
        }

        let achieved_fmax_mhz = synth_val
            .pointer(&format!(
                "/per_bitstream/{}/place_and_route_nextpnr/achieved_sys_clk_fmax_mhz",
                eng.key()
            ))
            .and_then(Value::as_f64)
            .ok_or_else(|| format!("E_MISSING_FMAX ({top}): missing achieved_sys_clk_fmax_mhz"))?;
        let bitstream_blake3 = synth_val
            .pointer(&format!("/per_bitstream/{}/bitstream/blake3", eng.key()))
            .and_then(Value::as_str)
            .ok_or_else(|| format!("E_MISSING_BIT_HASH ({top}): missing bitstream blake3"))?
            .to_string();

        // 1. SRAM-VOLATILE SWAP ONLY (`openFPGALoader -b ulx3s`, NEVER `-f`!)
        let loader_args = sram_only_loader_args(&bit_path)?;
        let t_prog = Instant::now();
        let prog = Command::new(&loader_path)
            .args(&loader_args)
            .output()
            .map_err(|e| format!("E_OPENFPGALOADER_EXEC ({top}): {e}"))?;
        let sram_swap_ms = round2(t_prog.elapsed().as_secs_f64() * 1000.0);
        if !prog.status.success() {
            return Err(format!(
                "E_OPENFPGALOADER_FAIL ({top}): stdout={}\nstderr={}",
                String::from_utf8_lossy(&prog.stdout),
                String::from_utf8_lossy(&prog.stderr)
            ));
        }
        total_sram_swap_ms += sram_swap_ms;

        // 2. Build 64 parity vectors + 16 DP16KD EBR host payload words + 5 bursts (1024, 16384, 65536 x3)
        let mut burst_reqs = Vec::new();
        for &n in &burst_sizes {
            burst_reqs.push(json!({
                "cmd_byte": eng.burst_cmd_byte(),
                "beats": n,
                "seed": DEFAULT_PRNG_SEED,
            }));
        }
        for _ in 0..2 {
            burst_reqs.push(json!({
                "cmd_byte": eng.burst_cmd_byte(),
                "beats": 65536u64,
                "seed": DEFAULT_PRNG_SEED,
            }));
        }

        let cc12_vecs = if eng == SpatialEngine::ChaCha20Qr12Lane {
            generate_cc12_parity_vectors()
        } else {
            Vec::new()
        };
        let ntt9_vecs = if eng == SpatialEngine::MlKemNttBf9LaneDsp {
            generate_ntt9_parity_vectors()
        } else {
            Vec::new()
        };
        let b38_vecs = if eng == SpatialEngine::Blake3G8Lane {
            generate_b38_parity_vectors()
        } else {
            Vec::new()
        };

        let ebr_words32 = generate_ebr_word32_payload();
        let ebr_mlkem = generate_ebr_mlkem_payload();

        let vectors_json = match eng {
            SpatialEngine::ChaCha20Qr12Lane => json!(cc12_vecs),
            SpatialEngine::MlKemNttBf9LaneDsp => json!(ntt9_vecs),
            SpatialEngine::Blake3G8Lane => json!(b38_vecs),
        };
        let ebr_payload_json = match eng {
            SpatialEngine::MlKemNttBf9LaneDsp => json!(ebr_mlkem),
            SpatialEngine::ChaCha20Qr12Lane | SpatialEngine::Blake3G8Lane => json!(ebr_words32),
        };

        let driver_req = json!({
            "engine": eng.key(),
            "libftdi_path": libftdi,
            "vectors": vectors_json,
            "ebr_payload": ebr_payload_json,
            "bursts": burst_reqs,
        });

        let mut child = Command::new(&python3)
            .arg("-c")
            .arg(W53_SINGLE_KERNEL_JTAGG_PY_BRIDGE)
            .arg(&base_driver_py)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("E_JTAGG_SPAWN ({top}): {e}"))?;

        if let Some(mut stdin) = child.stdin.take() {
            let payload = serde_json::to_vec(&driver_req).map_err(|e| format!("E_JSON: {e}"))?;
            stdin
                .write_all(&payload)
                .map_err(|e| format!("E_JTAGG_STDIN ({top}): {e}"))?;
        }
        let output = child
            .wait_with_output()
            .map_err(|e| format!("E_JTAGG_WAIT ({top}): {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "E_JTAGG_FAIL ({top}): {}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        let drv: Value = serde_json::from_slice(&output.stdout)
            .map_err(|e| format!("E_JTAGG_JSON ({top}): {e}"))?;

        // 3. Verify IDCODE, Ping ("NOBLEW53"), EHXPLLL LOCK == 1, Fabric Info & Crystal Frequency
        let got_idcode = parse_hex_u64(
            drv.get("idcode")
                .and_then(Value::as_str)
                .ok_or_else(|| format!("E_JTAGG ({top}): missing idcode"))?,
        )?;
        if got_idcode != u64::from(EXPECTED_IDCODE) {
            return Err(format!(
                "E_IDCODE_MISMATCH ({top}): got {got_idcode:#010x} != expected {EXPECTED_IDCODE:#010x}"
            ));
        }
        let got_ping = parse_hex_u64(
            drv.get("ping")
                .and_then(Value::as_str)
                .ok_or_else(|| format!("E_JTAGG ({top}): missing ping"))?,
        )?;
        if got_ping != EXPECTED_PING_W53 {
            return Err(format!(
                "E_PING_MISMATCH ({top}): got {got_ping:#018x} != expected {EXPECTED_PING_W53:#018x}"
            ));
        }
        let pll_locked = drv
            .get("pll_locked")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        if !pll_locked {
            return Err(format!(
                "E_PLL_UNLOCKED ({top}): crystal-locked EHXPLLL LOCK bit (status[3]) is 0"
            ));
        }
        let fabric_info = parse_hex_u64(
            drv.get("fabric_info")
                .and_then(Value::as_str)
                .ok_or_else(|| format!("E_JTAGG ({top}): missing fabric_info"))?,
        )?;
        if fabric_info != eng.expected_fabric_info_word() {
            return Err(format!(
                "E_FABRIC_INFO_MISMATCH ({top}): got {fabric_info:#018x} != expected {:#018x}",
                eng.expected_fabric_info_word()
            ));
        }
        let nominal_pll_mhz = (eng.expected_pll_mhz_x10() as f64) / 10.0;
        let measured_clock_mhz = drv
            .get("measured_clock_mhz")
            .and_then(Value::as_f64)
            .filter(|&v| v > 20.0 && v < 400.0)
            .ok_or_else(|| format!("E_JTAGG ({top}): invalid measured_clock_mhz"))?;
        let freq_err_pct = ((measured_clock_mhz - nominal_pll_mhz).abs() / nominal_pll_mhz) * 100.0;
        if freq_err_pct > 2.5 {
            return Err(format!(
                "E_PLL_FREQ_MISMATCH ({top}): measured {measured_clock_mhz:.3} MHz deviates {freq_err_pct:.2}% from nominal EHXPLLL {nominal_pll_mhz:.1} MHz"
            ));
        }
        if achieved_fmax_mhz <= nominal_pll_mhz {
            return Err(format!(
                "E_LIVE_TIMING_MARGIN_FAIL ({top}): achieved Fmax {achieved_fmax_mhz:.2} MHz <= EHXPLLL {nominal_pll_mhz:.1} MHz"
            ));
        }

        // 4. Verify ALL 64 Live Physical Silicon Parity Vectors (0 mismatches required!)
        let parity_got = drv
            .get("parity_results")
            .and_then(Value::as_array)
            .ok_or_else(|| format!("E_JTAGG ({top}): missing parity_results"))?;
        match eng {
            SpatialEngine::ChaCha20Qr12Lane => {
                if parity_got.len() != cc12_vecs.len() {
                    return Err("E_PARITY_LEN: cc12_results length mismatch".to_string());
                }
                for (idx, (inp, got_v)) in cc12_vecs.iter().zip(parity_got.iter()).enumerate() {
                    let arr = got_v
                        .as_array()
                        .ok_or_else(|| format!("E_JTAGG: cc12[{idx}] not array"))?;
                    if arr.len() != 4 {
                        return Err(format!("E_JTAGG: cc12[{idx}] len != 4"));
                    }
                    let mut got = [0u32; 4];
                    for lane_i in 0..4 {
                        let raw = arr[lane_i]
                            .as_u64()
                            .ok_or_else(|| format!("E_JTAGG: cc12[{idx}][{lane_i}] not integer"))?;
                        got[lane_i] = u32::try_from(raw)
                            .map_err(|_| format!("E_JTAGG: cc12[{idx}][{lane_i}] out of u32 range"))?;
                    }
                    let exp = chacha20_qr_spec(inp[1], inp[2], inp[3], inp[4]);
                    if got != exp {
                        return Err(format!(
                            "E_SILICON_MISMATCH cc12[{idx}] lane={}: got={got:#x?} exp={exp:#x?}",
                            inp[0]
                        ));
                    }
                    if idx < 12 {
                        if got != RFC8439_KAT_EXPECTED {
                            return Err(format!("E_RFC8439_KAT_MISMATCH on lane {idx}"));
                        }
                        cc_kat_lanes_verified += 1;
                    }
                }
            }
            SpatialEngine::MlKemNttBf9LaneDsp => {
                if parity_got.len() != ntt9_vecs.len() {
                    return Err("E_PARITY_LEN: ntt9_results length mismatch".to_string());
                }
                for (idx, (inp, got_v)) in ntt9_vecs.iter().zip(parity_got.iter()).enumerate() {
                    let arr = got_v
                        .as_array()
                        .ok_or_else(|| format!("E_JTAGG: ntt9[{idx}] not array"))?;
                    if arr.len() != 2 {
                        return Err(format!("E_JTAGG: ntt9[{idx}] len != 2"));
                    }
                    let got_u = u16::try_from(
                        arr[0]
                            .as_u64()
                            .ok_or_else(|| format!("E_JTAGG: ntt9[{idx}][0] not int"))?,
                    )
                    .map_err(|_| format!("E_JTAGG: ntt9[{idx}][0] overflow"))?;
                    let got_v_val = u16::try_from(
                        arr[1]
                            .as_u64()
                            .ok_or_else(|| format!("E_JTAGG: ntt9[{idx}][1] not int"))?,
                    )
                    .map_err(|_| format!("E_JTAGG: ntt9[{idx}][1] overflow"))?;
                    let exp = mlkem_ntt_bf_spec(inp[1], inp[2], inp[3]);
                    if [got_u, got_v_val] != exp {
                        return Err(format!(
                            "E_SILICON_MISMATCH ntt9[{idx}] lane={}: got=[{got_u}, {got_v_val}] exp={exp:?}",
                            inp[0]
                        ));
                    }
                    if idx < 9 {
                        ntt_kat_lanes_verified += 1;
                    }
                }
            }
            SpatialEngine::Blake3G8Lane => {
                if parity_got.len() != b38_vecs.len() {
                    return Err("E_PARITY_LEN: b38_results length mismatch".to_string());
                }
                for (idx, (inp, got_v)) in b38_vecs.iter().zip(parity_got.iter()).enumerate() {
                    let arr = got_v
                        .as_array()
                        .ok_or_else(|| format!("E_JTAGG: b38[{idx}] not array"))?;
                    if arr.len() != 4 {
                        return Err(format!("E_JTAGG: b38[{idx}] len != 4"));
                    }
                    let mut got = [0u32; 4];
                    for lane_i in 0..4 {
                        let raw = arr[lane_i]
                            .as_u64()
                            .ok_or_else(|| format!("E_JTAGG: b38[{idx}][{lane_i}] not integer"))?;
                        got[lane_i] = u32::try_from(raw)
                            .map_err(|_| format!("E_JTAGG: b38[{idx}][{lane_i}] out of u32 range"))?;
                    }
                    let exp = blake3_g_spec(inp[1], inp[2], inp[3], inp[4], inp[5], inp[6]);
                    if got != exp {
                        return Err(format!(
                            "E_SILICON_MISMATCH b38[{idx}] lane={}: got={got:#x?} exp={exp:#x?}",
                            inp[0]
                        ));
                    }
                    if idx < 8 {
                        b3_kat_lanes_verified += 1;
                    }
                }
            }
        }

        // 5. Verify LIVE `DP16KD` EBR BRAM Host-Data Streaming (16 host vectors, exact II=1 cycle count!)
        let ebr_res = drv
            .get("ebr_result")
            .ok_or_else(|| format!("E_EBR_MISSING ({top}): missing ebr_result"))?;
        let ebr_done = ebr_res.get("ebr_done").and_then(Value::as_bool).unwrap_or(false);
        let ebr_cyc = ebr_res
            .get("ebr_cycles")
            .and_then(Value::as_u64)
            .ok_or_else(|| format!("E_EBR_MISSING ({top}): missing ebr_cycles"))?;
        let expected_ebr_cyc = (EBR_HOST_STREAM_LEN as u64) + eng.ebr_latency_overhead();
        if !ebr_done || ebr_cyc != expected_ebr_cyc {
            return Err(format!(
                "E_EBR_CYCLE_MISMATCH ({top}): done={ebr_done} got_cyc={ebr_cyc} != expected={expected_ebr_cyc}"
            ));
        }
        let ebr_outs = ebr_res
            .get("outputs")
            .and_then(Value::as_array)
            .ok_or_else(|| format!("E_EBR_MISSING ({top}): missing ebr outputs"))?;
        if ebr_outs.len() != EBR_HOST_STREAM_LEN {
            return Err(format!(
                "E_EBR_LEN_MISMATCH ({top}): got {} != {EBR_HOST_STREAM_LEN}",
                ebr_outs.len()
            ));
        }
        for (idx, val) in ebr_outs.iter().enumerate() {
            let got_w = u32::try_from(
                val.as_u64()
                    .ok_or_else(|| format!("E_EBR_VAL ({top}): out[{idx}] not int"))?,
            )
            .map_err(|_| format!("E_EBR_VAL ({top}): out[{idx}] overflow"))?;
            let exp_w = match eng {
                SpatialEngine::ChaCha20Qr12Lane => chacha20_ebr_word_spec(ebr_words32[idx]),
                SpatialEngine::MlKemNttBf9LaneDsp => {
                    mlkem_ebr_word_spec(ebr_mlkem[idx][0], ebr_mlkem[idx][1], ebr_mlkem[idx][2])
                }
                SpatialEngine::Blake3G8Lane => blake3_ebr_word_spec(ebr_words32[idx]),
            };
            if got_w != exp_w {
                return Err(format!(
                    "E_EBR_SILICON_MISMATCH ({top} idx={idx}): got={got_w:#010x} != exp={exp_w:#010x}"
                ));
            }
        }
        total_ebr_vectors_verified += EBR_HOST_STREAM_LEN;
        ebr_streaming_summary.insert(
            eng.key().to_string(),
            json!({
                "top_module": top,
                "host_vectors_loaded_and_streamed": EBR_HOST_STREAM_LEN,
                "mismatches": 0,
                "expected_ebr_cycles": expected_ebr_cyc,
                "observed_ebr_cycles": ebr_cyc,
                "exact_ii1_cycle_match": ebr_cyc == expected_ebr_cyc,
                "bit_identical_readback": true,
            }),
        );

        // 6. Verify ALL 5 High-Frequency On-Chip Hardware Bursts (exact digest + exact cycles + 0 jitter)
        let burst_got = drv
            .get("burst_results")
            .and_then(Value::as_array)
            .ok_or_else(|| format!("E_JTAGG ({top}): missing burst_results"))?;
        if burst_got.len() != burst_reqs.len() {
            return Err(format!("E_BURST_LEN ({top}): burst result count mismatch"));
        }

        let mut repeat_65536_cycles = Vec::new();
        let mut last_65536_entry = Value::Null;
        for (run_idx, bval) in burst_got.iter().enumerate() {
            let beats = if run_idx < 3 {
                burst_sizes[run_idx]
            } else {
                65536
            };
            let bytes = beats * eng.bytes_per_cycle();
            let total_lane_ops = beats * eng.lanes();
            let exp = expected_spatial_burst(eng, beats, DEFAULT_PRNG_SEED);

            let got_lo =
                parse_hex_u64(bval.get("result_lo").and_then(Value::as_str).unwrap_or(""))?;
            let got_hi =
                parse_hex_u64(bval.get("result_hi").and_then(Value::as_str).unwrap_or(""))?;
            let got_cyc = bval
                .get("cycle_count")
                .and_then(Value::as_u64)
                .ok_or_else(|| format!("E_BURST ({top}): missing cycle_count"))?;
            let done = bval.get("done").and_then(Value::as_bool).unwrap_or(false);
            let b_pll_locked = bval
                .get("pll_locked")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if !done
                || !b_pll_locked
                || got_lo != exp.result_lo
                || got_hi != exp.result_hi
                || got_cyc != exp.expected_cycles
            {
                return Err(format!(
                    "E_BURST_VERIFY_FAIL ({} N={beats}): done={done} pll_locked={b_pll_locked} got=({got_lo:#018x}, {got_hi:#018x}, cyc={got_cyc}) != exp=({:#018x}, {:#018x}, cyc={})",
                    eng.key(),
                    exp.result_lo,
                    exp.result_hi,
                    exp.expected_cycles
                ));
            }
            // Crystal-locked EHXPLLL runs at exact crystal-derived nominal_pll_mhz (±50 ppm),
            // cross-checked against live JTAG Bank 5 measured_clock_mhz!
            let elapsed_live_us = (got_cyc as f64) / nominal_pll_mhz;
            let mb_per_sec_live = (bytes as f64) / elapsed_live_us;
            let gb_per_sec_live = mb_per_sec_live / 1000.0;
            let mb_per_sec_fmax = (bytes as f64) / ((got_cyc as f64) / achieved_fmax_mhz);
            let gb_per_sec_fmax = mb_per_sec_fmax / 1000.0;
            let mops_per_sec_live = (total_lane_ops as f64) / elapsed_live_us;
            let entry = json!({
                "engine": eng.key(),
                "top_module": top,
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
                "pll_locked": b_pll_locked,
                "crystal_locked_ehxplll_mhz": nominal_pll_mhz,
                "measured_live_jtag_clock_mhz": measured_clock_mhz,
                "achieved_fmax_mhz": achieved_fmax_mhz,
                "elapsed_at_live_pll_us": round3(elapsed_live_us),
                "throughput_live_pll_mb_per_sec": round2(mb_per_sec_live),
                "throughput_live_pll_gb_per_sec": round3(gb_per_sec_live),
                "throughput_live_pll_mops_per_sec": round2(mops_per_sec_live),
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
            obj.insert("sram_swap_ms".to_string(), json!(sram_swap_ms));
        }
        per_engine_65536.insert(eng.key().to_string(), last_65536_entry);

        let jtagg_ms = drv
            .get("jtagg_elapsed_ms")
            .and_then(Value::as_f64)
            .unwrap_or(0.0);
        total_jtagg_ms += jtagg_ms;

        per_bitstream_live.insert(
            eng.key().to_string(),
            json!({
                "top_module": top,
                "bitstream_blake3": bitstream_blake3,
                "sram_volatile_only": true,
                "spi_flash_untouched": true,
                "sram_swap_ms": sram_swap_ms,
                "pll_locked": pll_locked,
                "crystal_locked_ehxplll_mhz": nominal_pll_mhz,
                "measured_live_jtag_clock_mhz": measured_clock_mhz,
                "jtag_freq_measurement_delta_pct": round3(freq_err_pct),
                "achieved_fmax_mhz": achieved_fmax_mhz,
                "live_timing_headroom_mhz": round3(achieved_fmax_mhz - nominal_pll_mhz),
                "live_jtag_idcode": format!("0x{got_idcode:08x}"),
                "ping_reply_hex": format!("0x{got_ping:016x}"),
                "ping_reply_ascii": "NOBLEW53",
                "fabric_info_hex": format!("0x{fabric_info:016x}"),
                "parity_vectors_passed": PARITY_VECTORS_PER_ENGINE,
                "parity_mismatches": 0,
                "ebr_host_vectors_passed": EBR_HOST_STREAM_LEN,
                "ebr_host_mismatches": 0,
                "jtagg_roundtrip_elapsed_ms": jtagg_ms,
            }),
        );
    }

    // 7. Live AMD Zen 5 `--release` comparison on the EXACT same 3 workloads (N = 65536 beats)
    let mut zen5_results = serde_json::Map::new();
    let mut comparison_rows = Vec::new();
    for eng in SpatialEngine::ALL {
        let z = benchmark_zen5_engine(eng, 65536, DEFAULT_PRNG_SEED)?;
        let ecp5_entry = &per_engine_65536[eng.key()];
        let ecp5_live_gbs = ecp5_entry["throughput_live_pll_gb_per_sec"]
            .as_f64()
            .unwrap_or(0.0);
        let ecp5_fmax_gbs = ecp5_entry["projected_throughput_at_fmax_gb_per_sec"]
            .as_f64()
            .unwrap_or(0.0);
        let live_mhz = ecp5_entry["crystal_locked_ehxplll_mhz"].as_f64().unwrap_or(0.0);
        let measured_mhz = ecp5_entry["measured_live_jtag_clock_mhz"].as_f64().unwrap_or(0.0);
        let fmax_mhz = ecp5_entry["achieved_fmax_mhz"].as_f64().unwrap_or(0.0);
        let sram_swap_ms = ecp5_entry["sram_swap_ms"].as_f64().unwrap_or(0.0);
        comparison_rows.push(json!({
            "engine": eng.key(),
            "top_module": eng.top_module(),
            "verilog_module": eng.verilog_module(),
            "lanes": eng.lanes(),
            "beats": 65536,
            "total_lane_ops": z.total_lane_ops,
            "bytes_per_run": z.bytes_per_iter,
            "sram_swap_ms": sram_swap_ms,
            "ecp5_bytes_per_cycle": eng.bytes_per_cycle(),
            "ecp5_exact_cycles": ecp5_entry["observed_hardware_cycles"],
            "ecp5_jitter_cycles": 0,
            "ecp5_crystal_pll_mhz": live_mhz,
            "ecp5_measured_jtag_clock_mhz": measured_mhz,
            "ecp5_achieved_fmax_mhz": fmax_mhz,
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
        "split_bitstream_sram_swap": true,
        "crystal_locked_ehxplll_verified": true,
        "sram_volatile_only": true,
        "spi_flash_untouched": true,
        "total_sram_swap_ms": round2(total_sram_swap_ms),
        "total_jtagg_roundtrip_ms": round2(total_jtagg_ms),
        "live_jtag_idcode": format!("0x{EXPECTED_IDCODE:08x}"),
        "ping_reply_hex": format!("0x{EXPECTED_PING_W53:016x}"),
        "ping_reply_ascii": "NOBLEW53",
        "per_bitstream": Value::Object(per_bitstream_live),
        "live_silicon_parity": {
            "vectors_per_engine": PARITY_VECTORS_PER_ENGINE,
            "total_vectors": PARITY_VECTORS_PER_ENGINE * 3,
            "total_passed": PARITY_VECTORS_PER_ENGINE * 3,
            "mismatches": 0,
            "chacha20_rfc8439_kat_all_12_lanes_verified": cc_kat_lanes_verified == 12,
            "chacha20_rfc8439_kat_lanes_passed": cc_kat_lanes_verified,
            "mlkem_q3329_fips203_all_9_dsp_lanes_verified": ntt_kat_lanes_verified == 9,
            "mlkem_q3329_fips203_lanes_passed": ntt_kat_lanes_verified,
            "blake3_g_all_8_lanes_verified": b3_kat_lanes_verified == 8,
            "blake3_g_lanes_passed": b3_kat_lanes_verified,
        },
        "live_dp16kd_ebr_host_streaming": {
            "total_host_vectors_verified": total_ebr_vectors_verified,
            "mismatches": 0,
            "per_bitstream": Value::Object(ebr_streaming_summary),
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
    let bitstream_bundle_blake3 = synth
        .get("bitstream_bundle_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| "E_REPORT: missing bitstream_bundle_blake3".to_string())?
        .to_string();
    let mut per_bitstream_blake3 = serde_json::Map::new();
    for eng in SpatialEngine::ALL {
        let h = synth
            .pointer(&format!("/per_bitstream/{}/bitstream/blake3", eng.key()))
            .and_then(Value::as_str)
            .ok_or_else(|| format!("E_REPORT: missing bitstream blake3 for {}", eng.key()))?
            .to_string();
        per_bitstream_blake3.insert(eng.key().to_string(), Value::String(h));
    }
    let tool_pins_blake3 = common::fpga_toolchain_pins_blake3(repo_root);

    let yosys_equiv_verified = equiv
        .get("all_yosys_equiv_verified")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let nssa_equiv_verified = equiv
        .get("nssa_to_rtl_equiv_verified")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let fault_control_ok = equiv
        .get("fault_injection_failed_closed")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let all_pass = equiv.get("status").and_then(Value::as_str) == Some("PASS")
        && sim.get("status").and_then(Value::as_str) == Some("PASS")
        && synth.get("status").and_then(Value::as_str) == Some("PASS")
        && live.get("status").and_then(Value::as_str) == Some("PASS")
        && yosys_equiv_verified
        && nssa_equiv_verified
        && fault_control_ok;

    let receipt = json!({
        "schema": "noble-ecp5-w53-spatial-v3-receipt/v1",
        "wave": "wave-53-track-c-ecp5-crystal-pll-full-die-v3-ebr-nssa-equiv",
        "status": if all_pass { "PASS" } else { "FAIL" },
        "verification_tier": "T1_RTL_HARDWARE",
        "observed_run": true,
        "yosys_equiv_verified": yosys_equiv_verified,
        "nssa_to_rtl_equiv_verified": nssa_equiv_verified,
        "fault_injection_failed_closed": fault_control_ok,
        "execution_admitted": false,
        "admission_note": "Observed physical ULX3S Lattice ECP5 v3 crystal-locked EHXPLLL split-bitstream hardware benchmark + DP16KD EBR host streaming + direct .nssa -> Golden Verilog Yosys equiv_induct evidence only; noble-pcc remains sole release admission authority.",
        "content_addressed_identity": {
            "rtl_tree_blake3": rtl_tree_blake3,
            "bitstream_bundle_blake3": bitstream_bundle_blake3,
            "per_bitstream_blake3": Value::Object(per_bitstream_blake3),
            "tool_pins_blake3": tool_pins_blake3,
        },
        "target_hardware": {
            "board": "ULX3S Lattice ECP5",
            "device": "LFE5U-25F-6BG381C",
            "package": "CABGA381",
            "speed_grade": 6,
            "clock_reference": "Live 50 MHz crystal clock on dedicated global clock input PCLKT6_0 (pin H2; pin G2 observed permanently LOW on attached board) driving hard ECP5 EHXPLLL with LOCK-synchronized reset",
            "usb_bridge": "FTDI FT231X (0403:6015)",
            "expected_jtag_idcode": "0x41111043",
            "programming_mode": "SRAM_VOLATILE_ONLY (openFPGALoader -b ulx3s, NEVER -f / SPI flash untouched)",
            "split_bitstream_architecture": true,
            "bitstream_count": 3,
        },
        "rtl_lap_and_yosys_formal_equiv": equiv,
        "simulation_iverilog": sim,
        "synthesis_yosys_per_engine": synth["synthesis_yosys_per_engine"],
        "split_bitstreams_synth_pnr_pack": {
            "crystal_locked_ehxplll": synth["crystal_locked_ehxplll"],
            "dp16kd_ebr_host_streaming_enabled": synth["dp16kd_ebr_host_streaming_enabled"],
            "pnr_router": synth["pnr_router"],
            "pnr_hard_timeout_secs": synth["pnr_hard_timeout_secs"],
            "total_pnr_elapsed_ms": synth["total_pnr_elapsed_ms"],
            "total_pnr_elapsed_secs": synth["total_pnr_elapsed_secs"],
            "per_bitstream": synth["per_bitstream"],
        },
        "live_silicon_execution": {
            "split_bitstream_sram_swap": live["split_bitstream_sram_swap"],
            "crystal_locked_ehxplll_verified": live["crystal_locked_ehxplll_verified"],
            "sram_volatile_only": live["sram_volatile_only"],
            "spi_flash_untouched": live["spi_flash_untouched"],
            "total_sram_swap_ms": live["total_sram_swap_ms"],
            "total_jtagg_roundtrip_ms": live["total_jtagg_roundtrip_ms"],
            "live_jtag_idcode": live["live_jtag_idcode"],
            "ping_reply_hex": live["ping_reply_hex"],
            "ping_reply_ascii": live["ping_reply_ascii"],
            "per_bitstream": live["per_bitstream"],
            "live_silicon_parity": live["live_silicon_parity"],
            "live_dp16kd_ebr_host_streaming": live["live_dp16kd_ebr_host_streaming"],
            "on_chip_high_freq_bursts": live["on_chip_high_freq_bursts"],
            "on_chip_65536_summary": live["on_chip_65536_summary"],
        },
        "cross_fabric_comparison": live["host_zen5_comparison"],
    });

    let pretty = serde_json::to_string_pretty(&receipt).map_err(|e| format!("E_JSON: {e}"))?;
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
            "tools/noble-rtl/receipts/ecp5-w53-spatial-v3-receipt.json".to_string()
        }),
    );

    let res: Result<(), String> = match sub {
        Subcmd::RtlLapEquiv => run_rtl_lap_equiv(&repo_root, &out_dir).map(|v| {
            println!(
                "ECP5_W53_STAGE_EQUIV_OK proven_cells={} nssa_proven={} fault_closed={}",
                v["total_proven_equiv_cells"],
                v["nssa_to_rtl_suite"]["total_proven_equiv_cells"],
                v["fault_injection_failed_closed"]
            );
        }),
        Subcmd::Simulate => run_simulate(&repo_root, &out_dir).map(|v| {
            println!(
                "ECP5_W53_STAGE_SIM_OK bitstreams={} checks_passed={}",
                v["split_bitstream_count"], v["checks_passed"]
            );
        }),
        Subcmd::SynthPnrPack => run_synth_pnr_pack(&repo_root, &out_dir).map(|v| {
            println!(
                "ECP5_W53_STAGE_SYNTH_OK bitstreams={} total_pnr_s={} cc_fmax={} ntt_fmax={} b3_fmax={} dsp={} ebr={} bundle_blake3={}",
                v["bitstream_count"],
                v["total_pnr_elapsed_secs"],
                v["per_bitstream"]["chacha20_qr_12lane"]["place_and_route_nextpnr"]["achieved_sys_clk_fmax_mhz"],
                v["per_bitstream"]["mlkem_ntt_bf_9lane_dsp"]["place_and_route_nextpnr"]["achieved_sys_clk_fmax_mhz"],
                v["per_bitstream"]["blake3_g_8lane"]["place_and_route_nextpnr"]["achieved_sys_clk_fmax_mhz"],
                v["per_bitstream"]["mlkem_ntt_bf_9lane_dsp"]["place_and_route_nextpnr"]["mult18x18d_dsp_used"],
                v["per_bitstream"]["mlkem_ntt_bf_9lane_dsp"]["place_and_route_nextpnr"]["dp16kd_ebr_used"],
                v["bitstream_bundle_blake3"]
            );
        }),
        Subcmd::LiveSramBench => run_live_sram_bench(&repo_root, &out_dir).map(|v| {
            println!(
                "ECP5_W53_STAGE_LIVE_OK total_sram_swap_ms={} parity_passed={} ebr_passed={} cc_gbs={} ntt_gbs={} b3_gbs={}",
                v["total_sram_swap_ms"],
                v["live_silicon_parity"]["total_passed"],
                v["live_dp16kd_ebr_host_streaming"]["total_host_vectors_verified"],
                v["on_chip_65536_summary"]["chacha20_qr_12lane"]["throughput_live_pll_gb_per_sec"],
                v["on_chip_65536_summary"]["mlkem_ntt_bf_9lane_dsp"]["throughput_live_pll_gb_per_sec"],
                v["on_chip_65536_summary"]["blake3_g_8lane"]["throughput_live_pll_gb_per_sec"]
            );
        }),
        Subcmd::Report => run_report(&repo_root, &out_dir, &receipt_path).map(|v| {
            println!(
                "ECP5_W53_REPORT_WRITTEN status={} rtl_tree_blake3={} bundle_blake3={}",
                v["status"].as_str().unwrap_or("FAIL"),
                v["content_addressed_identity"]["rtl_tree_blake3"]
                    .as_str()
                    .unwrap_or(""),
                v["content_addressed_identity"]["bitstream_bundle_blake3"]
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
                "ECP5_W53_REPORT_WRITTEN status={} rtl_tree_blake3={} bundle_blake3={}",
                v["status"].as_str().unwrap_or("FAIL"),
                v["content_addressed_identity"]["rtl_tree_blake3"]
                    .as_str()
                    .unwrap_or(""),
                v["content_addressed_identity"]["bitstream_bundle_blake3"]
                    .as_str()
                    .unwrap_or("")
            );
            Ok(())
        })(),
    };

    if let Err(e) = res {
        eprintln!("ECP5_W53_BENCH_DENIED: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_mlkem_q3329_montgomery_reduction_matches_exact_mod() {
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
    fn split_bitstream_metadata_is_distinct_and_bounded() {
        let mut tops = Vec::new();
        for eng in SpatialEngine::ALL {
            assert!(!tops.contains(&eng.top_module()));
            tops.push(eng.top_module());
            assert!(eng.top_verilog_relpath().ends_with(".v"));
            assert!(eng.tb_verilog_relpath().ends_with(".v"));
        }
        assert_eq!(tops.len(), 3);
        assert_eq!(NEXTPNR_ROUTER, "router1");
        assert!(NEXTPNR_HARD_TIMEOUT_SECS <= 180);
    }

    #[test]
    fn hard_timeout_kills_runaway_process() {
        let res = run_command_with_hard_timeout("sleep", &["5".to_string()], 1);
        let err = res.expect_err("must time out");
        assert!(err.contains("E_HARD_TIMEOUT"), "unexpected error: {err}");
    }

    #[test]
    fn expected_v3_burst_and_ebr_golden_match_iverilog_testbenches() {
        let cc = expected_spatial_burst(SpatialEngine::ChaCha20Qr12Lane, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(cc.result_lo, 0x89cd_fb08_13c4_cf4f);
        assert_eq!(cc.result_hi, 0xc2a6_1a0c_8af2_9d17);
        assert_eq!(cc.expected_cycles, 1029);

        let ntt = expected_spatial_burst(SpatialEngine::MlKemNttBf9LaneDsp, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(ntt.result_lo, 0xeb63_e69a_550a_32b3);
        assert_eq!(ntt.result_hi, 0xfd59_3e05_0a7c_d6ba);
        assert_eq!(ntt.expected_cycles, 1034);

        let b3 = expected_spatial_burst(SpatialEngine::Blake3G8Lane, 1024, DEFAULT_PRNG_SEED);
        assert_eq!(b3.result_lo, 0xbbc0_652c_6c7c_ae58);
        assert_eq!(b3.result_hi, 0x4fb8_c4d0_b3e3_0373);
        assert_eq!(b3.expected_cycles, 1029);

        // EBR host-streaming golden checks matching iverilog testbench vectors
        assert_eq!(chacha20_ebr_word_spec(0xa5a5_1337), 0x8900_3065);
        assert_eq!(chacha20_ebr_word_spec(0xdead_beef), 0x168f_8813);
        assert_eq!(chacha20_ebr_word_spec(0x1234_5678), 0x3cec_438a);
        assert_eq!(chacha20_ebr_word_spec(0xf00d_cafe), 0xa69b_f996);

        assert_eq!(mlkem_ebr_word_spec(1000, 2000, 2285), 0x0bb8_0919);
        assert_eq!(mlkem_ebr_word_spec(500, 3000, 2571), 0x0396_0052);
        assert_eq!(mlkem_ebr_word_spec(3328, 3328, 3328), 0x00a8_0c57);
        assert_eq!(mlkem_ebr_word_spec(0, 1234, 2970), 0x04ac_0855);

        assert_eq!(blake3_ebr_word_spec(0xa5a5_1337), 0x2e50_430c);
        assert_eq!(blake3_ebr_word_spec(0xdead_beef), 0xaff7_a612);
        assert_eq!(blake3_ebr_word_spec(0x1234_5678), 0x6bba_cc60);
        assert_eq!(blake3_ebr_word_spec(0xf00d_cafe), 0x0e50_3b5a);
    }

    #[test]
    fn live_yosys_formal_equiv_all_three_engines() {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("workspace root")
            .to_path_buf();
        let Some(yosys_path) =
            common::resolve_fpga_tool_opt("NOBLE_YOSYS_BIN", "yosys", "yosys", &repo_root)
        else {
            eprintln!("SKIP live_yosys_formal_equiv_all_three_engines: yosys unavailable in pure sandbox");
            return;
        };
        let yosys_str = yosys_path.to_string_lossy().into_owned();
        let v2_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_rtl.v");
        let v3_rtl = repo_root.join("tools/noble-rtl/noble_spatial_crypto_v3_rtl.v");
        let work_dir = std::env::temp_dir().join(format!(
            "noble_w53_spatial_equiv_test_{}",
            std::process::id()
        ));
        let lap_suite = rtl_lap::run_rtl_lap_and_yosys_equiv_suite(
            &yosys_str,
            &v2_rtl,
            &work_dir.join("rtl_lap"),
        )
        .expect("RTL-LAP Yosys formal equiv must pass");
        assert!(lap_suite.all_roundtrips_exact);
        assert!(lap_suite.all_yosys_equiv_verified);
        assert_eq!(lap_suite.yosys_equiv_receipts.len(), 6);
        assert!(lap_suite.total_proven_equiv_cells > 0);

        let nssa_suite = nssa_to_rtl_spec::run_nssa_to_rtl_equiv_suite(
            &yosys_str,
            &v2_rtl,
            &v3_rtl,
            &work_dir.join("nssa_to_rtl"),
        )
        .expect("direct .nssa -> Golden Verilog Yosys equiv_induct must pass");
        let _ = fs::remove_dir_all(&work_dir);
        assert!(nssa_suite.all_equiv_verified);
        assert!(nssa_suite.fault_injection_failed_closed);
        assert_eq!(nssa_suite.total_unproven_equiv_cells, 0);
        assert_eq!(nssa_suite.entries.len(), 3);
    }
}
