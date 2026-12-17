use core::fmt;

use serde::{Deserialize, Serialize};

pub const ELF_MACHINE_X86_64: u16 = 62;
pub const ELF_MACHINE_AARCH64: u16 = 183;
pub const ELF_MACHINE_RISCV: u16 = 243;
pub const WASM_BINARY_MAGIC: [u8; 8] = [0x00, b'a', b's', b'm', 0x01, 0x00, 0x00, 0x00];

/// Closed target architecture enum for `.npkg` ISA slices (zero catch-all wildcards).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum TargetArch {
    #[serde(rename = "x86_64")]
    X86_64,
    #[serde(rename = "aarch64")]
    Aarch64,
    #[serde(rename = "wasm32")]
    Wasm32,
    #[serde(rename = "riscv64")]
    Riscv64,
}

impl TargetArch {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Wasm32 => "wasm32",
            Self::Riscv64 => "riscv64",
        }
    }

    pub const fn expected_elf_machine(self) -> Option<u16> {
        match self {
            Self::X86_64 => Some(ELF_MACHINE_X86_64),
            Self::Aarch64 => Some(ELF_MACHINE_AARCH64),
            Self::Wasm32 => None,
            Self::Riscv64 => Some(ELF_MACHINE_RISCV),
        }
    }
}

impl fmt::Display for TargetArch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Closed ISA profile enum supported in multi-ISA fat `.npkg` containers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum IsaProfile {
    #[serde(rename = "x86_64-avx512vl")]
    X86_64Avx512Vl,
    #[serde(rename = "x86_64-avx2")]
    X86_64Avx2,
    #[serde(rename = "x86_64-baseline")]
    X86_64Baseline,
    #[serde(rename = "aarch64-neon")]
    Aarch64Neon,
    #[serde(rename = "wasm32")]
    Wasm32,
    #[serde(rename = "riscv64")]
    Riscv64,
}

impl IsaProfile {
    pub const ALL: [Self; 6] = [
        Self::X86_64Avx512Vl,
        Self::X86_64Avx2,
        Self::X86_64Baseline,
        Self::Aarch64Neon,
        Self::Wasm32,
        Self::Riscv64,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64Avx512Vl => "x86_64-avx512vl",
            Self::X86_64Avx2 => "x86_64-avx2",
            Self::X86_64Baseline => "x86_64-baseline",
            Self::Aarch64Neon => "aarch64-neon",
            Self::Wasm32 => "wasm32",
            Self::Riscv64 => "riscv64",
        }
    }

    pub const fn wire_id(self) -> u32 {
        match self {
            Self::X86_64Avx512Vl => 1,
            Self::X86_64Avx2 => 2,
            Self::X86_64Baseline => 3,
            Self::Aarch64Neon => 4,
            Self::Wasm32 => 5,
            Self::Riscv64 => 6,
        }
    }

    pub const fn from_wire_id(id: u32) -> Option<Self> {
        match id {
            1 => Some(Self::X86_64Avx512Vl),
            2 => Some(Self::X86_64Avx2),
            3 => Some(Self::X86_64Baseline),
            4 => Some(Self::Aarch64Neon),
            5 => Some(Self::Wasm32),
            6 => Some(Self::Riscv64),
            _ => None,
        }
    }

    pub const fn target_arch(self) -> TargetArch {
        match self {
            Self::X86_64Avx512Vl | Self::X86_64Avx2 | Self::X86_64Baseline => TargetArch::X86_64,
            Self::Aarch64Neon => TargetArch::Aarch64,
            Self::Wasm32 => TargetArch::Wasm32,
            Self::Riscv64 => TargetArch::Riscv64,
        }
    }

    /// Deterministic selection priority within an architecture (higher is preferred).
    pub const fn priority_rank(self) -> u32 {
        match self {
            Self::X86_64Avx512Vl => 300,
            Self::X86_64Avx2 => 200,
            Self::X86_64Baseline => 100,
            Self::Aarch64Neon => 200,
            Self::Wasm32 => 100,
            Self::Riscv64 => 100,
        }
    }

    pub const fn default_verification_tier(self) -> &'static str {
        // No ISA profile earns a proof tier by being packed. Without a receipt the honest
        // declaration is non-certificate authenticated bytes; callers may declare a stronger
        // tier explicitly, but the debug/verification surfaces label it as a declaration.
        crate::format::AUTHENTICATED_BYTES_TIER
    }

    /// Strict canonical profile parser for fat multi-ISA bundles.
    pub fn parse_strict(raw: &str) -> Option<Self> {
        match raw {
            "x86_64-avx512vl" => Some(Self::X86_64Avx512Vl),
            "x86_64-avx2" => Some(Self::X86_64Avx2),
            "x86_64-baseline" => Some(Self::X86_64Baseline),
            "aarch64-neon" => Some(Self::Aarch64Neon),
            "wasm32" => Some(Self::Wasm32),
            "riscv64" => Some(Self::Riscv64),
            _ => None,
        }
    }

    /// Parses either a canonical fat `IsaProfile` name OR a legacy v1 single-ISA feature string
    /// (e.g. `x86_64+avx2+bmi1+avx512f+avx512vl`, `x86_64+avx2`, `x86_64`).
    /// Rejects unknown architectures or unrecognized feature tokens fail-closed.
    pub fn parse_v1_compatible(raw: &str) -> Option<Self> {
        if let Some(exact) = Self::parse_strict(raw) {
            return Some(exact);
        }
        let mut parts = raw.split('+');
        let arch = parts.next()?;
        match arch {
            "x86_64" => {
                let mut need_avx2 = false;
                let mut need_avx512 = false;
                for feat in parts {
                    match feat {
                        "avx512f" | "avx512vl" | "avx512bw" | "avx512dq" => {
                            need_avx512 = true;
                            need_avx2 = true;
                        }
                        "avx2" | "bmi1" | "bmi2" | "fma" => {
                            need_avx2 = true;
                        }
                        "sse2" | "sse4.1" | "sse4.2" | "baseline" => {}
                        _ => return None,
                    }
                }
                if need_avx512 {
                    Some(Self::X86_64Avx512Vl)
                } else if need_avx2 {
                    Some(Self::X86_64Avx2)
                } else {
                    Some(Self::X86_64Baseline)
                }
            }
            "aarch64" => {
                for feat in parts {
                    match feat {
                        "neon" | "asimd" | "sha3" | "aes" => {}
                        _ => return None,
                    }
                }
                Some(Self::Aarch64Neon)
            }
            "wasm32" => {
                for feat in parts {
                    match feat {
                        "simd128" | "mvp" => {}
                        _ => return None,
                    }
                }
                Some(Self::Wasm32)
            }
            "riscv64" => {
                for feat in parts {
                    match feat {
                        "im" | "ima" | "imafdc" | "gc" | "m" | "a" | "f" | "d" | "c" => {}
                        _ => return None,
                    }
                }
                Some(Self::Riscv64)
            }
            _ => None,
        }
    }
}

impl fmt::Display for IsaProfile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Host CPU/runtime ISA capabilities used for deterministic slice dispatch.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostIsaCaps {
    pub arch: TargetArch,
    pub x86_64_avx2: bool,
    pub x86_64_avx512vl: bool,
    pub aarch64_neon: bool,
}

impl HostIsaCaps {
    pub const fn x86_64_baseline() -> Self {
        Self {
            arch: TargetArch::X86_64,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn x86_64_avx2() -> Self {
        Self {
            arch: TargetArch::X86_64,
            x86_64_avx2: true,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn x86_64_avx512vl() -> Self {
        Self {
            arch: TargetArch::X86_64,
            x86_64_avx2: true,
            x86_64_avx512vl: true,
            aarch64_neon: false,
        }
    }

    pub const fn aarch64_neon() -> Self {
        Self {
            arch: TargetArch::Aarch64,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: true,
        }
    }

    pub const fn aarch64_no_neon() -> Self {
        Self {
            arch: TargetArch::Aarch64,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn wasm32() -> Self {
        Self {
            arch: TargetArch::Wasm32,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn riscv64() -> Self {
        Self {
            arch: TargetArch::Riscv64,
            x86_64_avx2: false,
            x86_64_avx512vl: false,
            aarch64_neon: false,
        }
    }

    pub const fn from_profile(profile: IsaProfile) -> Self {
        match profile {
            IsaProfile::X86_64Avx512Vl => Self::x86_64_avx512vl(),
            IsaProfile::X86_64Avx2 => Self::x86_64_avx2(),
            IsaProfile::X86_64Baseline => Self::x86_64_baseline(),
            IsaProfile::Aarch64Neon => Self::aarch64_neon(),
            IsaProfile::Wasm32 => Self::wasm32(),
            IsaProfile::Riscv64 => Self::riscv64(),
        }
    }

    /// Safe host capability detection (`#![forbid(unsafe_code)]`).
    ///
    /// With `feature = "std"`, probes CPU features dynamically at runtime.
    /// In `#![no_std]` builds, reports the conservative compile-time target ISA capabilities.
    pub fn detect_current_host() -> Self {
        #[cfg(all(feature = "std", target_arch = "x86_64"))]
        {
            let avx2 =
                std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("bmi1");
            let avx512vl = avx2
                && std::is_x86_feature_detected!("avx512f")
                && std::is_x86_feature_detected!("avx512vl");
            Self {
                arch: TargetArch::X86_64,
                x86_64_avx2: avx2,
                x86_64_avx512vl: avx512vl,
                aarch64_neon: false,
            }
        }
        #[cfg(all(not(feature = "std"), target_arch = "x86_64"))]
        {
            let avx2 = cfg!(target_feature = "avx2") && cfg!(target_feature = "bmi1");
            let avx512vl =
                avx2 && cfg!(target_feature = "avx512f") && cfg!(target_feature = "avx512vl");
            Self {
                arch: TargetArch::X86_64,
                x86_64_avx2: avx2,
                x86_64_avx512vl: avx512vl,
                aarch64_neon: false,
            }
        }
        #[cfg(all(feature = "std", target_arch = "aarch64"))]
        {
            let neon = std::arch::is_aarch64_feature_detected!("neon");
            Self {
                arch: TargetArch::Aarch64,
                x86_64_avx2: false,
                x86_64_avx512vl: false,
                aarch64_neon: neon,
            }
        }
        #[cfg(all(not(feature = "std"), target_arch = "aarch64"))]
        {
            Self {
                arch: TargetArch::Aarch64,
                x86_64_avx2: false,
                x86_64_avx512vl: false,
                aarch64_neon: cfg!(target_feature = "neon"),
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            Self::wasm32()
        }
        #[cfg(target_arch = "riscv64")]
        {
            Self::riscv64()
        }
        #[cfg(not(any(
            target_arch = "x86_64",
            target_arch = "aarch64",
            target_arch = "wasm32",
            target_arch = "riscv64"
        )))]
        {
            Self::wasm32()
        }
    }

    /// Exhaustive compatibility check between host capabilities and an `IsaProfile`.
    pub const fn supports(self, profile: IsaProfile) -> bool {
        match profile {
            IsaProfile::X86_64Avx512Vl => {
                matches!(self.arch, TargetArch::X86_64) && self.x86_64_avx2 && self.x86_64_avx512vl
            }
            IsaProfile::X86_64Avx2 => matches!(self.arch, TargetArch::X86_64) && self.x86_64_avx2,
            IsaProfile::X86_64Baseline => matches!(self.arch, TargetArch::X86_64),
            IsaProfile::Aarch64Neon => {
                matches!(self.arch, TargetArch::Aarch64) && self.aarch64_neon
            }
            IsaProfile::Wasm32 => matches!(self.arch, TargetArch::Wasm32),
            IsaProfile::Riscv64 => matches!(self.arch, TargetArch::Riscv64),
        }
    }
}
