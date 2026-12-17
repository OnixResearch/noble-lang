#![forbid(unsafe_code)]
//! Comprehensive General-Purpose AAPCS64 Register Allocator, `llvm-mc 21.1.8` Differential
//! Disassembly, and Live `>= 5,000`-Call `PROT_NONE` + Poisoned-Stack Parity Suite
//! (`r[A64GEN-REGALLOC-01]`, `r[A64GEN-SILICON-01]`).
//!
//! Strictly ZERO hardcoded nix-store literals (Gate 13 compliant): tools (`llvm-mc`,
//! `qemu-aarch64`) are discovered via `NOBLE_LLVM_MC` / `NOBLE_QEMU_AARCH64` env vars or `PATH`.
//!
//! Honest Execution Provenance:
//! - On an `aarch64` host: executes directly as `aarch64_native_silicon`.
//! - On an `x86_64` host with `qemu-aarch64`: executes under QEMU user-mode and types
//!   provenance explicitly as `qemu_aarch64_emulated` (NEVER mislabeled as native silicon!).

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use noble_isa_lap::aarch64_typed::{
    decode_stream, encode_stream, A64Cond, A64Inst, A64PairMode, A64Reg,
};
use noble_lower::shared_ra::kit::{TargetBackendKit, TargetIsa};
use noble_lower::shared_ra::kits::aarch64::{
    compile_linked_mir_to_aarch64, compile_store_world_ssa_to_aarch64_ra,
    compile_store_world_to_aarch64, Aarch64BackendKit, Aarch64LinkedCallee,
};
use noble_lower::shared_ra::mir::{
    eval_mir_func, BlockId, MirBinOp, MirBlock, MirEndian, MirEvalOutcome, MirFunc, MirInst,
    MirMemRegion, MirTerminator, MirWidth, RegClass, VReg,
};
use noble_lower::shared_ra::regalloc::RegAllocPolicy;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

/// Honest closed enum of AArch64 execution provenance (NEVER conflates emulated runs with silicon).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Aarch64ExecProvenance {
    Aarch64NativeSilicon,
    QemuAarch64Emulated,
    Aarch64FormalModelSim,
}

impl Aarch64ExecProvenance {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Aarch64NativeSilicon => "aarch64_native_silicon",
            Self::QemuAarch64Emulated => "qemu_aarch64_emulated",
            Self::Aarch64FormalModelSim => "aarch64_formal_model_sim",
        }
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/noble-lower -> repo root")
        .to_path_buf()
}

fn collect_nssa_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|res| res.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_nssa_files(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("nssa") {
            out.push(path);
        }
    }
}

fn find_tool(env_var: &str, bin_name: &str) -> Option<PathBuf> {
    if let Ok(explicit) = env::var(env_var) {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Some(p);
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(bin_name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    let sys_cand = PathBuf::from("/run/current-system/sw/bin").join(bin_name);
    if sys_cand.is_file() {
        return Some(sys_cand);
    }
    None
}

fn verify_llvm_mc_disassembly(bytes: &[u8], label: &str) {
    assert_eq!(
        bytes.len() % 4,
        0,
        "{label}: AArch64 stream length {} not multiple of 4",
        bytes.len()
    );
    let Some(llvm_mc) = find_tool("NOBLE_LLVM_MC", "llvm-mc") else {
        panic!(
            "llvm-mc not found on PATH or NOBLE_LLVM_MC (required for AArch64 differential parity on `{label}`)"
        );
    };

    let mut hex_input = String::with_capacity(bytes.len() * 5);
    for chunk in bytes.chunks_exact(4) {
        use std::fmt::Write as _;
        let _ = writeln!(
            &mut hex_input,
            "0x{:02x} 0x{:02x} 0x{:02x} 0x{:02x}",
            chunk[0], chunk[1], chunk[2], chunk[3]
        );
    }

    let mut child = Command::new(&llvm_mc)
        .args(["--triple=aarch64", "--disassemble"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("failed spawning {}: {e}", llvm_mc.display()));
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(hex_input.as_bytes())
        .expect("write hex to llvm-mc");
    let out = child.wait_with_output().expect("wait llvm-mc");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{label}: llvm-mc failed ({:?}): stderr={stderr}",
        out.status
    );
    assert!(
        !stderr.contains("invalid instruction") && !stderr.contains("warning:"),
        "{label}: llvm-mc reported invalid/warning diagnostic:\n{stderr}"
    );
    let disasm_lines = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with(".text") && !l.starts_with('#'))
        .count();
    let expected_insts = bytes.len() / 4;
    assert_eq!(
        disasm_lines, expected_insts,
        "{label}: llvm-mc disassembled {disasm_lines} instructions, expected {expected_insts}\nstdout:\n{stdout}"
    );
}

// ============================================================================
// Pure-Rust Deterministic AArch64 ISA Simulator (`aarch64_formal_model_sim`)
// ============================================================================

#[derive(Clone, Copy, Debug, Default)]
struct SimFlags {
    n: bool,
    z: bool,
    c: bool,
    v: bool,
}

impl SimFlags {
    fn from_sub(a: u64, b: u64) -> Self {
        let res = a.wrapping_sub(b);
        let a_sign = (a >> 63) != 0;
        let b_sign = (b >> 63) != 0;
        let r_sign = (res >> 63) != 0;
        Self {
            n: r_sign,
            z: res == 0,
            c: a >= b,
            v: (a_sign != b_sign) && (r_sign != a_sign),
        }
    }

    fn eval(self, cond: A64Cond) -> bool {
        match cond {
            A64Cond::Eq => self.z,
            A64Cond::Ne => !self.z,
            A64Cond::Hs => self.c,
            A64Cond::Lo => !self.c,
            A64Cond::Mi => self.n,
            A64Cond::Pl => !self.n,
            A64Cond::Vs => self.v,
            A64Cond::Vc => !self.v,
            A64Cond::Hi => self.c && !self.z,
            A64Cond::Ls => !self.c || self.z,
            A64Cond::Ge => self.n == self.v,
            A64Cond::Lt => self.n != self.v,
            A64Cond::Gt => !self.z && (self.n == self.v),
            A64Cond::Le => self.z || (self.n != self.v),
            A64Cond::Al => true,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SimOutcome {
    ret_x0: u64,
    steps: usize,
    sp_restored: bool,
    callee_saved_preserved: bool,
}

fn sim_read_z(regs: &[u64; 31], r: A64Reg) -> u64 {
    let e = r.enc() as usize;
    if e < 31 {
        regs[e]
    } else {
        0
    }
}

fn sim_read_sp(regs: &[u64; 31], sp: u64, r: A64Reg) -> u64 {
    let e = r.enc() as usize;
    if e < 31 {
        regs[e]
    } else {
        sp
    }
}

fn sim_write_z(regs: &mut [u64; 31], r: A64Reg, val: u64) {
    let e = r.enc() as usize;
    if e < 31 {
        regs[e] = val;
    }
}

fn sim_write_sp(regs: &mut [u64; 31], sp: &mut u64, r: A64Reg, val: u64) {
    let e = r.enc() as usize;
    if e < 31 {
        regs[e] = val;
    } else {
        *sp = val;
    }
}

fn sim_read_mem(mem: &BTreeMap<u64, u8>, addr: u64, n: usize) -> u64 {
    let mut b = [0u8; 8];
    for (k, slot) in b.iter_mut().take(n).enumerate() {
        *slot = *mem.get(&addr.wrapping_add(k as u64)).unwrap_or(&0);
    }
    u64::from_le_bytes(b)
}

fn sim_write_mem(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64, n: usize) {
    let b = val.to_le_bytes();
    for (k, &byte) in b.iter().take(n).enumerate() {
        mem.insert(addr.wrapping_add(k as u64), byte);
    }
}

/// Deterministic AArch64 ISA interpreter over decoded `A64Inst` streams with
/// poisoned stack (`0xA5A5A5A5DEADBEEF`), 16-byte `sp` alignment checks at `BL`,
/// and full AAPCS64 callee-saved canary verification (`x19..x28`, `x29`, `x30`, `sp`).
fn exec_a64_sim(
    code: &[u8],
    args: &[u64],
    mem: &mut BTreeMap<u64, u8>,
    step_budget: usize,
) -> Result<SimOutcome, String> {
    let insts = decode_stream(code).map_err(|e| format!("decode_stream failed: {e}"))?;
    let init_sp: u64 = 0x7FFF_0000_0000;
    let ret_sentinel: u64 = 0xDEAD_BEEF_CAFE_0000;
    let mut regs = [0u64; 31];
    for (i, &arg) in args.iter().enumerate().take(8) {
        regs[i] = arg;
    }
    // Distinct canaries for all callee-saved registers x19..x29, plus LR=ret_sentinel.
    let mut expected_cs = [0u64; 12];
    for i in 0..11 {
        let canary = 0x1111_2222_3333_0000u64 | ((19 + i) as u64);
        regs[19 + i] = canary;
        expected_cs[i] = canary;
    }
    regs[30] = ret_sentinel;
    expected_cs[11] = ret_sentinel;

    // Poison 1 KiB below initial SP with 0xA5A5A5A5DEADBEEF!
    let poison: u64 = 0xA5A5_A5A5_DEAD_BEEF;
    for off in (8u64..=1024).step_by(8) {
        sim_write_mem(mem, init_sp - off, poison, 8);
    }

    let mut sp = init_sp;
    let mut pc: u64 = 0;
    let mut flags = SimFlags::default();
    let mut steps = 0usize;

    loop {
        if pc == ret_sentinel {
            break;
        }
        steps += 1;
        if steps > step_budget {
            return Err(format!("simulator exceeded step budget ({step_budget})"));
        }
        if pc % 4 != 0 || (pc as usize) >= code.len() {
            return Err(format!("invalid PC 0x{pc:x} (code len {})", code.len()));
        }
        let inst = insts[(pc / 4) as usize];
        match inst {
            A64Inst::AddReg { rd, rn, rm } => {
                let v = sim_read_z(&regs, rn).wrapping_add(sim_read_z(&regs, rm));
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::SubReg { rd, rn, rm } => {
                let v = sim_read_z(&regs, rn).wrapping_sub(sim_read_z(&regs, rm));
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::SubsReg { rd, rn, rm } => {
                let a = sim_read_z(&regs, rn);
                let b = sim_read_z(&regs, rm);
                flags = SimFlags::from_sub(a, b);
                sim_write_z(&mut regs, rd, a.wrapping_sub(b));
                pc += 4;
            }
            A64Inst::Mul { rd, rn, rm } => {
                let v = sim_read_z(&regs, rn).wrapping_mul(sim_read_z(&regs, rm));
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::AndReg { rd, rn, rm } => {
                let v = sim_read_z(&regs, rn) & sim_read_z(&regs, rm);
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::OrrReg { rd, rn, rm } => {
                let v = sim_read_z(&regs, rn) | sim_read_z(&regs, rm);
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::EorReg { rd, rn, rm } => {
                let v = sim_read_z(&regs, rn) ^ sim_read_z(&regs, rm);
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::LslReg { rd, rn, rm } => {
                let sh = (sim_read_z(&regs, rm) & 63) as u32;
                let v = sim_read_z(&regs, rn).wrapping_shl(sh);
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::LsrReg { rd, rn, rm } => {
                let sh = (sim_read_z(&regs, rm) & 63) as u32;
                let v = sim_read_z(&regs, rn).wrapping_shr(sh);
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::LslImm { rd, rn, shamt } => {
                let v = sim_read_z(&regs, rn).wrapping_shl(u32::from(shamt));
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::LsrImm { rd, rn, shamt } => {
                let v = sim_read_z(&regs, rn).wrapping_shr(u32::from(shamt));
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::AddImm { rd, rn, imm12 } => {
                let v = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(imm12));
                sim_write_sp(&mut regs, &mut sp, rd, v);
                pc += 4;
            }
            A64Inst::SubImm { rd, rn, imm12 } => {
                let v = sim_read_sp(&regs, sp, rn).wrapping_sub(u64::from(imm12));
                sim_write_sp(&mut regs, &mut sp, rd, v);
                pc += 4;
            }
            A64Inst::Movz { rd, imm16, hw } => {
                let v = u64::from(imm16) << (u32::from(hw) * 16);
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::Movk { rd, imm16, hw } => {
                let shift = u32::from(hw) * 16;
                let mask = !(0xffffu64 << shift);
                let v = (sim_read_z(&regs, rd) & mask) | (u64::from(imm16) << shift);
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::Csinc { rd, rn, rm, cond } => {
                let v = if flags.eval(cond) {
                    sim_read_z(&regs, rn)
                } else {
                    sim_read_z(&regs, rm).wrapping_add(1)
                };
                sim_write_z(&mut regs, rd, v);
                pc += 4;
            }
            A64Inst::B { byte_offset } => {
                pc = pc.wrapping_add(byte_offset as i64 as u64);
            }
            A64Inst::Bl { byte_offset } => {
                if sp % 16 != 0 {
                    return Err(format!("AAPCS64 violation: SP 0x{sp:x} misaligned at BL"));
                }
                regs[30] = pc + 4;
                pc = pc.wrapping_add(byte_offset as i64 as u64);
            }
            A64Inst::BCond { cond, byte_offset } => {
                if flags.eval(cond) {
                    pc = pc.wrapping_add(byte_offset as i64 as u64);
                } else {
                    pc += 4;
                }
            }
            A64Inst::Cbz { rt, byte_offset } => {
                if sim_read_z(&regs, rt) == 0 {
                    pc = pc.wrapping_add(byte_offset as i64 as u64);
                } else {
                    pc += 4;
                }
            }
            A64Inst::Cbnz { rt, byte_offset } => {
                if sim_read_z(&regs, rt) != 0 {
                    pc = pc.wrapping_add(byte_offset as i64 as u64);
                } else {
                    pc += 4;
                }
            }
            A64Inst::Ret { rn } => {
                pc = sim_read_z(&regs, rn);
            }
            A64Inst::LdrU8 { rt, rn, byte_offset } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                sim_write_z(&mut regs, rt, sim_read_mem(mem, addr, 1));
                pc += 4;
            }
            A64Inst::LdrU16 { rt, rn, byte_offset } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                sim_write_z(&mut regs, rt, sim_read_mem(mem, addr, 2));
                pc += 4;
            }
            A64Inst::LdrU32 { rt, rn, byte_offset } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                sim_write_z(&mut regs, rt, sim_read_mem(mem, addr, 4));
                pc += 4;
            }
            A64Inst::LdrU64 { rt, rn, byte_offset } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                sim_write_z(&mut regs, rt, sim_read_mem(mem, addr, 8));
                pc += 4;
            }
            A64Inst::StrU8 { rt, rn, byte_offset } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                sim_write_mem(mem, addr, sim_read_z(&regs, rt), 1);
                pc += 4;
            }
            A64Inst::StrU16 { rt, rn, byte_offset } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                sim_write_mem(mem, addr, sim_read_z(&regs, rt), 2);
                pc += 4;
            }
            A64Inst::StrU32 { rt, rn, byte_offset } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                sim_write_mem(mem, addr, sim_read_z(&regs, rt), 4);
                pc += 4;
            }
            A64Inst::StrU64 { rt, rn, byte_offset } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(u64::from(byte_offset));
                sim_write_mem(mem, addr, sim_read_z(&regs, rt), 8);
                pc += 4;
            }
            A64Inst::Stp {
                rt1,
                rt2,
                rn,
                byte_offset,
                mode: A64PairMode::SignedOffset,
            } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(byte_offset as i64 as u64);
                sim_write_mem(mem, addr, sim_read_z(&regs, rt1), 8);
                sim_write_mem(mem, addr.wrapping_add(8), sim_read_z(&regs, rt2), 8);
                pc += 4;
            }
            A64Inst::Ldp {
                rt1,
                rt2,
                rn,
                byte_offset,
                mode: A64PairMode::SignedOffset,
            } => {
                let addr = sim_read_sp(&regs, sp, rn).wrapping_add(byte_offset as i64 as u64);
                sim_write_z(&mut regs, rt1, sim_read_mem(mem, addr, 8));
                sim_write_z(&mut regs, rt2, sim_read_mem(mem, addr.wrapping_add(8), 8));
                pc += 4;
            }
            A64Inst::Nop | A64Inst::Dmb(_) => {
                pc += 4;
            }
            A64Inst::Brk { imm16 } => {
                return Err(format!("AArch64 BRK #{imm16} trap at pc=0x{pc:x}"));
            }
            other => {
                return Err(format!("unexpected AArch64 inst in simulator: {other:?}"));
            }
        }
    }

    let callee_saved_preserved = (0..12).all(|i| regs[19 + i] == expected_cs[i]);
    Ok(SimOutcome {
        ret_x0: regs[0],
        steps,
        sp_restored: sp == init_sp,
        callee_saved_preserved,
    })
}

// ============================================================================
// Pure-Rust Static Linux AArch64 ELF64 `PROT_NONE` + Poisoned-Stack Runner
// ============================================================================
//
// Emits a minimal, valid static Linux ELF64 executable (`EM_AARCH64 = 183`)
// strictly using typed `A64Inst` (ZERO C compiler, ZERO libc, ZERO `unsafe`):
// - `mmap` (syscall 222) + `mprotect` (syscall 226) arms:
//   1. A 2-page stack with LOWER page `PROT_NONE` (guard page below stack!),
//   2. A 2-page data buffer with UPPER page `PROT_NONE` (guard page right after buffer!).
// - Poisons `[SP - 256 .. SP)` with `0xA5A5A5A5DEADBEEF` before EVERY kernel call!
// - Loads distinct 64-bit canaries into all 11 AAPCS64 callee-saved registers (`x19..x28`, `x29`),
//   invokes the compiled AArch64 kernel via `BL`, verifies every canary + `sp` after EVERY call,
//   and streams the 64-bit return value `x0` + first 16 bytes of the buffer to stdout via `write` (64).

const ELF64_BASE_VADDR: u64 = 0x0040_0000;
const ELF64_HDR_BYTES: usize = 64 + 56; // Ehdr + 1 Phdr = 120; pad code to 0x100 (256)
const ELF64_CODE_OFFSET: usize = 0x100;

fn push_mov_imm64(out: &mut Vec<A64Inst>, rd: A64Reg, imm: u64) {
    out.push(A64Inst::Movz {
        rd,
        imm16: (imm & 0xffff) as u16,
        hw: 0,
    });
    for hw in 1u8..4 {
        let chunk = ((imm >> (u32::from(hw) * 16)) & 0xffff) as u16;
        if chunk != 0 {
            out.push(A64Inst::Movk {
                rd,
                imm16: chunk,
                hw,
            });
        }
    }
}

fn wrap_static_aarch64_elf64(payload: &[u8]) -> Vec<u8> {
    let total_size = ELF64_CODE_OFFSET + payload.len();
    let entry_vaddr = ELF64_BASE_VADDR + ELF64_CODE_OFFSET as u64;
    let mut elf = vec![0u8; total_size];

    // ELF64 Header (64 bytes)
    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&entry_vaddr.to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum

    // Program Header (PT_LOAD, PF_R | PF_X, offset 0, vaddr ELF64_BASE_VADDR)
    let ph = 64;
    elf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[ph + 8..ph + 16].copy_from_slice(&0u64.to_le_bytes()); // p_offset
    elf[ph + 16..ph + 24].copy_from_slice(&ELF64_BASE_VADDR.to_le_bytes()); // p_vaddr
    elf[ph + 24..ph + 32].copy_from_slice(&ELF64_BASE_VADDR.to_le_bytes()); // p_paddr
    elf[ph + 32..ph + 40].copy_from_slice(&(total_size as u64).to_le_bytes()); // p_filesz
    elf[ph + 40..ph + 48].copy_from_slice(&(total_size as u64).to_le_bytes()); // p_memsz
    elf[ph + 48..ph + 56].copy_from_slice(&4096u64.to_le_bytes()); // p_align

    let _ = ELF64_HDR_BYTES;
    elf[ELF64_CODE_OFFSET..].copy_from_slice(payload);
    elf
}

/// Build a static Linux AArch64 ELF64 binary that runs `cases.len()` calls against
/// `kernel_bytes` with:
/// - `PROT_NONE` guard page below stack + `PROT_NONE` guard page above data buffer,
/// - 256-byte `0xA5A5A5A5DEADBEEF` stack poisoning before every call,
/// - Full AAPCS64 callee-saved register canary verification (`x19..x28`, `x29`, `sp`) after every call.
///
/// Each case specifies `(arg1, arg2, arg3, buf_init_u64_0, buf_init_u64_1)`.
/// `arg0` passed to the kernel is either `buf_ptr` (when `arg0_is_buf_ptr = true`) or `buf_init_u64_0`.
/// For every case, writes 24 bytes to stdout: `[ret_x0: u64, buf_qword0: u64, buf_qword1: u64]`.
fn build_aarch64_prot_none_batch_elf(
    kernel_bytes: &[u8],
    cases: &[[u64; 5]],
    arg0_is_buf_ptr: bool,
    arg1_is_buf_plus: Option<u16>,
    buf_size_bytes: usize,
) -> Vec<u8> {
    assert_eq!(kernel_bytes.len() % 4, 0);
    assert!(buf_size_bytes >= 16 && buf_size_bytes <= 4096);
    assert_eq!(buf_size_bytes % 8, 0);

    // Emit `_start` harness with placeholders for `kernel_offset` and `table_offset`,
    // then patch exact PC-relative offsets.
    // Register convention inside harness (stored on top of guarded stack frame `[x17 + ...]`):
    // Wait: we must NOT corrupt x19..x29 during kernel call because we verify them!
    // So we keep harness state in a tiny 64-byte scratch area at `[x18]` (page allocated via mmap
    // or at the bottom of the RW data buffer? Better: allocate a separate 1-page RW harness-state
    // page via mmap, save its address in `x18` — AAPCS64 platform register — wait: our kernels NEVER
    // touch x18! Let's double check: Aarch64BackendKit's pools are x0..x7, x9..x12, x13..x15, x19..x28,
    // x29, x30, sp! So x18 is 100% untouched by every compiled kernel!).
    // Even better: store harness state `[state + 0] = buf_ptr`, `[state + 8] = table_ptr`,
    // `[state + 16] = rem_count`, `[state + 24] = expected_sp`, `[state + 32..56] = out_24B`!

    let mut code: Vec<A64Inst> = Vec::new();

    // Helper: mmap(NULL, len, PROT_READ|PROT_WRITE=3, MAP_PRIVATE|MAP_ANON=0x22, -1, 0)
    let emit_mmap_rw = |c: &mut Vec<A64Inst>, len: u64| {
        push_mov_imm64(c, A64Reg::X0, 0);
        push_mov_imm64(c, A64Reg::X1, len);
        push_mov_imm64(c, A64Reg::X2, 3); // PROT_READ | PROT_WRITE
        push_mov_imm64(c, A64Reg::X3, 0x22); // MAP_PRIVATE | MAP_ANONYMOUS
        push_mov_imm64(c, A64Reg::X4, u64::MAX); // fd = -1
        push_mov_imm64(c, A64Reg::X5, 0);
        push_mov_imm64(c, A64Reg::X8, 222); // SYS_mmap
        c.push(A64Inst::Svc { imm16: 0 });
    };

    // 1. Allocate 1 page (4096 B) for harness state -> X18
    emit_mmap_rw(&mut code, 4096);
    code.push(A64Inst::OrrReg {
        rd: A64Reg::X18,
        rn: A64Reg::XZR,
        rm: A64Reg::X0,
    });

    // 2. Allocate 2 pages (8192 B) for guarded stack; protect lower 4096 B as PROT_NONE!
    emit_mmap_rw(&mut code, 8192);
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X0,
        rn: A64Reg::X18,
        byte_offset: 64, // stack_base
    });
    // mprotect(stack_base, 4096, PROT_NONE=0)
    push_mov_imm64(&mut code, A64Reg::X1, 4096);
    push_mov_imm64(&mut code, A64Reg::X2, 0); // PROT_NONE
    push_mov_imm64(&mut code, A64Reg::X8, 226); // SYS_mprotect
    code.push(A64Inst::Svc { imm16: 0 });
    // Compute guarded_sp = stack_base + 8192 (16-byte aligned, right above usable 4 KiB page)
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X9,
        rn: A64Reg::X18,
        byte_offset: 64,
    });
    push_mov_imm64(&mut code, A64Reg::X10, 8192);
    code.push(A64Inst::AddReg {
        rd: A64Reg::X9,
        rn: A64Reg::X9,
        rm: A64Reg::X10,
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X9,
        rn: A64Reg::X18,
        byte_offset: 24, // expected_sp
    });
    // Set SP = expected_sp
    code.push(A64Inst::AddImm {
        rd: A64Reg::SP,
        rn: A64Reg::X9,
        imm12: 0,
    });

    // 3. Allocate 2 pages (8192 B) for guarded data buffer; protect UPPER page as PROT_NONE!
    emit_mmap_rw(&mut code, 8192);
    code.push(A64Inst::OrrReg {
        rd: A64Reg::X9,
        rn: A64Reg::XZR,
        rm: A64Reg::X0,
    });
    push_mov_imm64(&mut code, A64Reg::X10, 4096);
    code.push(A64Inst::AddReg {
        rd: A64Reg::X0,
        rn: A64Reg::X9,
        rm: A64Reg::X10,
    });
    push_mov_imm64(&mut code, A64Reg::X1, 4096);
    push_mov_imm64(&mut code, A64Reg::X2, 0); // PROT_NONE
    push_mov_imm64(&mut code, A64Reg::X8, 226); // SYS_mprotect
    code.push(A64Inst::Svc { imm16: 0 });
    // Place buffer right against the PROT_NONE guard page: buf_ptr = buf_base + (4096 - buf_size_bytes)
    let buf_start_off = (4096 - buf_size_bytes) as u64;
    push_mov_imm64(&mut code, A64Reg::X10, buf_start_off);
    code.push(A64Inst::AddReg {
        rd: A64Reg::X9,
        rn: A64Reg::X9,
        rm: A64Reg::X10,
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X9,
        rn: A64Reg::X18,
        byte_offset: 0, // buf_ptr
    });

    // 4. Store table_ptr (patched to exact vaddr) and case count in [X18 + 8], [X18 + 16].
    let table_vaddr_patch_idx = code.len();
    // Reserve 4 fixed instructions (`Movz` + 3 `Movk`) for table_vaddr!
    for hw in 0u8..4 {
        if hw == 0 {
            code.push(A64Inst::Movz {
                rd: A64Reg::X9,
                imm16: 0,
                hw: 0,
            });
        } else {
            code.push(A64Inst::Movk {
                rd: A64Reg::X9,
                imm16: 0,
                hw,
            });
        }
    }
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X9,
        rn: A64Reg::X18,
        byte_offset: 8, // table_ptr
    });
    push_mov_imm64(&mut code, A64Reg::X10, cases.len() as u64);
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X10,
        rn: A64Reg::X18,
        byte_offset: 16, // rem_count
    });

    // 5. Main batch loop!
    let loop_head_idx = code.len();
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X9,
        rn: A64Reg::X18,
        byte_offset: 16, // rem_count
    });
    let cbz_done_idx = code.len();
    code.push(A64Inst::Cbz {
        rt: A64Reg::X9,
        byte_offset: 0, // patched to done_idx
    });

    // 5a. Poison 256 bytes below SP (`[SP - 256 .. SP)`) with `0xA5A5A5A5DEADBEEF`!
    code.push(A64Inst::SubImm {
        rd: A64Reg::X10,
        rn: A64Reg::SP,
        imm12: 256,
    });
    push_mov_imm64(&mut code, A64Reg::X11, 0xA5A5_A5A5_DEAD_BEEF);
    for off in (0u16..256).step_by(8) {
        code.push(A64Inst::StrU64 {
            rt: A64Reg::X11,
            rn: A64Reg::X10,
            byte_offset: off,
        });
    }

    // 5b. Load 5-u64 case record from `[table_ptr]` into buffer & argument registers.
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X10,
        rn: A64Reg::X18,
        byte_offset: 8, // table_ptr
    });
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X11,
        rn: A64Reg::X18,
        byte_offset: 0, // buf_ptr
    });
    // Zero-init buffer first (`buf_size_bytes / 8` qwords), then write `buf_init_u64_0`, `buf_init_u64_1`.
    for off in (0..buf_size_bytes).step_by(8) {
        code.push(A64Inst::StrU64 {
            rt: A64Reg::XZR,
            rn: A64Reg::X11,
            byte_offset: off as u16,
        });
    }
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X12,
        rn: A64Reg::X10,
        byte_offset: 24, // buf_init_0
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X12,
        rn: A64Reg::X11,
        byte_offset: 0,
    });
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X13,
        rn: A64Reg::X10,
        byte_offset: 32, // buf_init_1
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X13,
        rn: A64Reg::X11,
        byte_offset: 8,
    });

    // Populate x0..x3
    if arg0_is_buf_ptr {
        code.push(A64Inst::OrrReg {
            rd: A64Reg::X0,
            rn: A64Reg::XZR,
            rm: A64Reg::X11,
        });
    } else {
        code.push(A64Inst::OrrReg {
            rd: A64Reg::X0,
            rn: A64Reg::XZR,
            rm: A64Reg::X12,
        });
    }
    if let Some(off1) = arg1_is_buf_plus {
        code.push(A64Inst::AddImm {
            rd: A64Reg::X1,
            rn: A64Reg::X11,
            imm12: off1,
        });
    } else {
        code.push(A64Inst::LdrU64 {
            rt: A64Reg::X1,
            rn: A64Reg::X10,
            byte_offset: 0, // arg1
        });
    }
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X2,
        rn: A64Reg::X10,
        byte_offset: 8, // arg2
    });
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X3,
        rn: A64Reg::X10,
        byte_offset: 16, // arg3
    });

    // 5c. Load 11 distinct 64-bit canaries into ALL callee-saved registers x19..x28, x29!
    let cs_regs = [
        A64Reg::X19,
        A64Reg::X20,
        A64Reg::X21,
        A64Reg::X22,
        A64Reg::X23,
        A64Reg::X24,
        A64Reg::X25,
        A64Reg::X26,
        A64Reg::X27,
        A64Reg::X28,
        A64Reg::X29,
    ];
    for (i, &reg) in cs_regs.iter().enumerate() {
        let canary = 0xCAFE_BABE_1000_0000u64 | ((19 + i) as u64);
        push_mov_imm64(&mut code, reg, canary);
    }

    // 5d. Call the compiled AArch64 kernel!
    let bl_kernel_idx = code.len();
    code.push(A64Inst::Bl { byte_offset: 0 }); // patched to kernel_idx

    // Save return value `X0` into `[X18 + 32]`.
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X0,
        rn: A64Reg::X18,
        byte_offset: 32,
    });

    // 5e. Verify SP == expected_sp! (Fail with exit code 39 if SP clobbered)
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X9,
        rn: A64Reg::X18,
        byte_offset: 24,
    });
    code.push(A64Inst::AddImm {
        rd: A64Reg::X10,
        rn: A64Reg::SP,
        imm12: 0,
    });
    code.push(A64Inst::SubsReg {
        rd: A64Reg::XZR,
        rn: A64Reg::X9,
        rm: A64Reg::X10,
    });
    code.push(A64Inst::BCond {
        cond: A64Cond::Eq,
        byte_offset: 12, // skip 2 fail insts (Movz + Movz + Svc = 12 bytes -> wait: 3 insts = 16!)
    });
    // Wait: let's count exact skip bytes: 3 instructions (Movz X0, Movz X8, Svc) = 12 bytes, so target is +16!
    code.pop(); // replace with exact +16
    code.push(A64Inst::BCond {
        cond: A64Cond::Eq,
        byte_offset: 16,
    });
    code.push(A64Inst::Movz {
        rd: A64Reg::X0,
        imm16: 39,
        hw: 0,
    });
    code.push(A64Inst::Movz {
        rd: A64Reg::X8,
        imm16: 94, // SYS_exit_group
        hw: 0,
    });
    code.push(A64Inst::Svc { imm16: 0 });

    // 5f. Verify ALL 11 callee-saved registers x19..x28, x29! (Fail with exit code 40 + i)
    for (i, &reg) in cs_regs.iter().enumerate() {
        let canary = 0xCAFE_BABE_1000_0000u64 | ((19 + i) as u64);
        push_mov_imm64(&mut code, A64Reg::X9, canary);
        code.push(A64Inst::SubsReg {
            rd: A64Reg::XZR,
            rn: reg,
            rm: A64Reg::X9,
        });
        code.push(A64Inst::BCond {
            cond: A64Cond::Eq,
            byte_offset: 16, // skip Movz + Movz + Svc (3 insts = 12 bytes -> next is +16)
        });
        code.push(A64Inst::Movz {
            rd: A64Reg::X0,
            imm16: (40 + i) as u16,
            hw: 0,
        });
        code.push(A64Inst::Movz {
            rd: A64Reg::X8,
            imm16: 94,
            hw: 0,
        });
        code.push(A64Inst::Svc { imm16: 0 });
    }

    // 5g. Copy `buf[0..16]` into `[X18 + 40..56]` and `write(1, X18 + 32, 24)`.
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X11,
        rn: A64Reg::X18,
        byte_offset: 0,
    });
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X12,
        rn: A64Reg::X11,
        byte_offset: 0,
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X12,
        rn: A64Reg::X18,
        byte_offset: 40,
    });
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X13,
        rn: A64Reg::X11,
        byte_offset: 8,
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X13,
        rn: A64Reg::X18,
        byte_offset: 48,
    });

    push_mov_imm64(&mut code, A64Reg::X0, 1); // fd = stdout
    code.push(A64Inst::AddImm {
        rd: A64Reg::X1,
        rn: A64Reg::X18,
        imm12: 32,
    });
    push_mov_imm64(&mut code, A64Reg::X2, 24);
    push_mov_imm64(&mut code, A64Reg::X8, 64); // SYS_write
    code.push(A64Inst::Svc { imm16: 0 });

    // 5h. Advance `table_ptr += 40`, decrement `rem_count -= 1`, loop back!
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X10,
        rn: A64Reg::X18,
        byte_offset: 8,
    });
    code.push(A64Inst::AddImm {
        rd: A64Reg::X10,
        rn: A64Reg::X10,
        imm12: 40,
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X10,
        rn: A64Reg::X18,
        byte_offset: 8,
    });
    code.push(A64Inst::LdrU64 {
        rt: A64Reg::X9,
        rn: A64Reg::X18,
        byte_offset: 16,
    });
    code.push(A64Inst::SubImm {
        rd: A64Reg::X9,
        rn: A64Reg::X9,
        imm12: 1,
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X9,
        rn: A64Reg::X18,
        byte_offset: 16,
    });
    let back_branch_idx = code.len();
    let back_off = ((loop_head_idx as i64) - (back_branch_idx as i64)) * 4;
    code.push(A64Inst::B {
        byte_offset: back_off as i32,
    });

    // 6. Done: exit_group(0)
    let done_idx = code.len();
    code.push(A64Inst::Movz {
        rd: A64Reg::X0,
        imm16: 0,
        hw: 0,
    });
    code.push(A64Inst::Movz {
        rd: A64Reg::X8,
        imm16: 94,
        hw: 0,
    });
    code.push(A64Inst::Svc { imm16: 0 });

    // Pad harness to 16-byte alignment before kernel_bytes
    while (code.len() * 4) % 16 != 0 {
        code.push(A64Inst::Nop);
    }
    let kernel_idx = code.len();
    let kernel_byte_off = kernel_idx * 4;
    let kernel_padded_len = kernel_bytes.len().div_ceil(16) * 16;
    let table_vaddr = ELF64_BASE_VADDR + (ELF64_CODE_OFFSET + kernel_byte_off + kernel_padded_len) as u64;

    // Patch placeholders:
    code[cbz_done_idx] = A64Inst::Cbz {
        rt: A64Reg::X9,
        byte_offset: (((done_idx as i64) - (cbz_done_idx as i64)) * 4) as i32,
    };
    code[bl_kernel_idx] = A64Inst::Bl {
        byte_offset: (((kernel_idx as i64) - (bl_kernel_idx as i64)) * 4) as i32,
    };
    for hw in 0u8..4 {
        let chunk = ((table_vaddr >> (u32::from(hw) * 16)) & 0xffff) as u16;
        code[table_vaddr_patch_idx + usize::from(hw)] = if hw == 0 {
            A64Inst::Movz {
                rd: A64Reg::X9,
                imm16: chunk,
                hw: 0,
            }
        } else {
            A64Inst::Movk {
                rd: A64Reg::X9,
                imm16: chunk,
                hw,
            }
        };
    }

    let mut payload = encode_stream(&code).expect("encode harness A64Inst");
    assert_eq!(payload.len(), kernel_byte_off);
    payload.extend_from_slice(kernel_bytes);
    payload.resize(kernel_byte_off + kernel_padded_len, 0);
    for case in cases {
        for &w in case {
            payload.extend_from_slice(&w.to_le_bytes());
        }
    }
    wrap_static_aarch64_elf64(&payload)
}

/// Build a minimal static Linux AArch64 ELF64 binary that intentionally writes to its
/// `PROT_NONE` guard page to prove the guard page genuinely raises `SIGSEGV`!
fn build_aarch64_prot_none_fault_probe_elf() -> Vec<u8> {
    let mut code = Vec::new();
    // mmap(NULL, 8192, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)
    push_mov_imm64(&mut code, A64Reg::X0, 0);
    push_mov_imm64(&mut code, A64Reg::X1, 8192);
    push_mov_imm64(&mut code, A64Reg::X2, 3);
    push_mov_imm64(&mut code, A64Reg::X3, 0x22);
    push_mov_imm64(&mut code, A64Reg::X4, u64::MAX);
    push_mov_imm64(&mut code, A64Reg::X5, 0);
    push_mov_imm64(&mut code, A64Reg::X8, 222);
    code.push(A64Inst::Svc { imm16: 0 });
    code.push(A64Inst::OrrReg {
        rd: A64Reg::X19,
        rn: A64Reg::XZR,
        rm: A64Reg::X0,
    });
    // mprotect(base + 4096, 4096, PROT_NONE)
    push_mov_imm64(&mut code, A64Reg::X10, 4096);
    code.push(A64Inst::AddReg {
        rd: A64Reg::X0,
        rn: A64Reg::X19,
        rm: A64Reg::X10,
    });
    push_mov_imm64(&mut code, A64Reg::X1, 4096);
    push_mov_imm64(&mut code, A64Reg::X2, 0); // PROT_NONE
    push_mov_imm64(&mut code, A64Reg::X8, 226);
    code.push(A64Inst::Svc { imm16: 0 });
    // Intentionally write into the PROT_NONE page `[x19 + 4096]` -> MUST SIGSEGV!
    code.push(A64Inst::AddReg {
        rd: A64Reg::X9,
        rn: A64Reg::X19,
        rm: A64Reg::X10,
    });
    code.push(A64Inst::StrU64 {
        rt: A64Reg::X10,
        rn: A64Reg::X9,
        byte_offset: 0,
    });
    // Should never reach exit_group(0)
    code.push(A64Inst::Movz {
        rd: A64Reg::X0,
        imm16: 0,
        hw: 0,
    });
    code.push(A64Inst::Movz {
        rd: A64Reg::X8,
        imm16: 94,
        hw: 0,
    });
    code.push(A64Inst::Svc { imm16: 0 });
    let payload = encode_stream(&code).expect("encode fault probe");
    wrap_static_aarch64_elf64(&payload)
}

fn run_aarch64_elf(elf_bytes: &[u8], tag: &str) -> (Aarch64ExecProvenance, std::process::Output) {
    let dir = env::temp_dir().join(format!(
        "noble-a64-parity-{}-{tag}",
        std::process::id()
    ));
    let _ = fs::create_dir_all(&dir);
    let bin = dir.join("runner.elf");
    fs::write(&bin, elf_bytes).expect("write aarch64 elf");
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod +x");

    let (prov, out) = if cfg!(target_arch = "aarch64") {
        let out = Command::new(&bin)
            .current_dir(&dir)
            .output()
            .unwrap_or_else(|e| panic!("failed native aarch64 exec {}: {e}", bin.display()));
        (Aarch64ExecProvenance::Aarch64NativeSilicon, out)
    } else if let Some(qemu) = find_tool("NOBLE_QEMU_AARCH64", "qemu-aarch64") {
        let out = Command::new(&qemu)
            .current_dir(&dir)
            .arg(&bin)
            .output()
            .unwrap_or_else(|e| panic!("failed qemu-aarch64 exec {}: {e}", qemu.display()));
        (Aarch64ExecProvenance::QemuAarch64Emulated, out)
    } else {
        let _ = fs::remove_dir_all(&dir);
        panic!("neither native aarch64 nor qemu-aarch64 available");
    };

    let _ = fs::remove_dir_all(&dir);
    (prov, out)
}

// ============================================================================
// Tests
// ============================================================================

#[test]
fn aarch64_general_ra_structural_hygiene_and_zero_raw_bytes() {
    let root = repo_root();
    let kit_path = root.join("crates/noble-lower/src/shared_ra/kits/aarch64.rs");
    let test_path = root.join("crates/noble-lower/tests/aarch64_general_ra_tests.rs");
    let kit_src = fs::read_to_string(&kit_path).expect("read aarch64.rs");
    let test_src = fs::read_to_string(&test_path).expect("read aarch64_general_ra_tests.rs");

    let forbidden_allow = concat!("#", "[allow(");
    let forbidden_nix = concat!("/nix/", "store/");
    let code_only: String = kit_src
        .lines()
        .map(|l| l.split("//").next().unwrap_or(""))
        .collect::<Vec<_>>()
        .join("\n");

    assert!(
        !code_only.contains(forbidden_allow),
        "aarch64.rs must have ZERO #[allow(...)] attributes"
    );
    assert!(
        !code_only.contains("HashMap"),
        "aarch64.rs must use deterministic BTreeMap, never HashMap"
    );
    assert!(
        !code_only.contains("Deserialize"),
        "aarch64.rs must NEVER derive Deserialize on untrusted witnesses"
    );
    assert!(
        !code_only.contains("to_le_bytes"),
        "aarch64.rs must NEVER assemble raw machine bytes directly (use typed A64Inst only)"
    );
    assert!(
        !kit_src.contains(forbidden_nix),
        "aarch64.rs must contain ZERO hardcoded nix store paths"
    );
    assert!(
        !test_src.contains(forbidden_nix),
        "aarch64_general_ra_tests.rs must contain ZERO hardcoded nix store paths"
    );
}

#[test]
fn aarch64_general_ra_full_corpus_locations_v2_and_llvm_mc_parity() {
    let root = repo_root();
    let mut nssa_files = Vec::new();
    collect_nssa_files(&root.join("kernels"), &mut nssa_files);
    assert!(!nssa_files.is_empty(), "expected non-empty kernels/ corpus");

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut leaf_compiled = 0usize;
    let mut all_emitted_bytes = Vec::new();

    for path in &nssa_files {
        let src = fs::read_to_string(path).expect("read .nssa");
        let Ok(prog) = parse_store_world_ssa(&src, &reg) else {
            continue;
        };
        if !prog.callees().is_empty() || !prog.sw_callees().is_empty() {
            continue;
        }
        let art = compile_store_world_to_aarch64(&prog, RegAllocPolicy::OptimizedLeaf)
            .unwrap_or_else(|e| {
                panic!(
                    "AArch64 general regalloc failed on leaf corpus kernel {}: {e}",
                    path.display()
                )
            });
        // Re-compile under CanonicalLinkedPcc too for determinism & policy coverage
        let art_pcc = compile_store_world_to_aarch64(&prog, RegAllocPolicy::CanonicalLinkedPcc)
            .unwrap_or_else(|e| {
                panic!(
                    "AArch64 CanonicalLinkedPcc failed on {}: {e}",
                    path.display()
                )
            });
        // Byte-identical determinism check
        let art2 = compile_store_world_to_aarch64(&prog, RegAllocPolicy::OptimizedLeaf)
            .expect("second compile");
        assert_eq!(art.lowered.text_bytes, art2.lowered.text_bytes);

        assert_eq!(art.lowered.isa, TargetIsa::Aarch64);
        assert_eq!(art.lowered.abi_name, "aapcs64");
        assert!(!art.lowered.execution_admitted);
        assert!(art.lowered.lap_roundtrip_verified);
        assert!(art.aarch64_abi_frame.sp_16_aligned);
        assert_eq!(art.locations.schema, "noble-store-world-locations/v2");
        assert_eq!(
            art.locations.raw_text_blake3,
            blake3::hash(&art.lowered.text_bytes).to_hex().to_string()
        );
        assert_eq!(art.locations.text_bytes, art.lowered.text_bytes.len());
        assert_eq!(art.locations.frame_bytes, art.aarch64_abi_frame.frame_bytes);
        assert!(art_pcc.aarch64_abi_frame.sp_16_aligned);

        all_emitted_bytes.extend_from_slice(&art.lowered.text_bytes);
        all_emitted_bytes.extend_from_slice(&art_pcc.lowered.text_bytes);
        leaf_compiled += 1;
    }

    assert!(
        leaf_compiled >= 60,
        "expected >= 60 leaf corpus kernels compiled to AArch64, got {leaf_compiled}"
    );

    // Stress-test a massive spill frame (> 512 B, exercising StrU64/LdrU64 above STP/LDP 504 B limit!)
    let mut big_insts = Vec::new();
    let live_count: u32 = 80;
    for i in 0..live_count {
        big_insts.push(MirInst::BinOp {
            op: MirBinOp::Add,
            dst: VReg(i + 2),
            lhs: VReg(0),
            rhs: VReg(1),
        });
    }
    let mut acc = VReg(2);
    for i in 1..live_count {
        let next = VReg(live_count + 1 + i);
        big_insts.push(MirInst::BinOp {
            op: MirBinOp::Bxor,
            dst: next,
            lhs: acc,
            rhs: VReg(i + 2),
        });
        acc = next;
    }
    let big_mir = MirFunc {
        name: "a64_large_spill_frame_stress".to_string(),
        ssa_blake3: "1".repeat(64),
        arity: 2,
        num_vregs: live_count * 2 + 2,
        vreg_classes: vec![RegClass::Gpr; (live_count * 2 + 2) as usize],
        entry_vregs: vec![VReg(0), VReg(1)],
        ret_vreg: acc,
        blocks: vec![MirBlock {
            id: BlockId::ENTRY,
            params: vec![],
            insts: big_insts,
            terminator: MirTerminator::Return { value: acc },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let big_art =
        compile_linked_mir_to_aarch64(&big_mir, &[], RegAllocPolicy::CanonicalLinkedPcc, None)
            .expect("large spill frame > 512 B must compile cleanly");
    assert!(
        big_art.aarch64_abi_frame.frame_bytes > 512,
        "expected frame > 512 B to exercise StrU64/LdrU64 callee-save fallback, got {}",
        big_art.aarch64_abi_frame.frame_bytes
    );
    assert!(big_art.aarch64_abi_frame.sp_16_aligned);
    all_emitted_bytes.extend_from_slice(&big_art.lowered.text_bytes);

    // Stress-test MMIO volatile barriers (`Dmb`) + Big-Endian `Load`/`Store` (`U16`/`U32`/`U64`)
    let mmio_be_mir = MirFunc {
        name: "a64_mmio_and_be_stress".to_string(),
        ssa_blake3: "2".repeat(64),
        arity: 2,
        num_vregs: 8,
        vreg_classes: vec![RegClass::Gpr; 8],
        entry_vregs: vec![VReg(0), VReg(1)],
        ret_vreg: VReg(7),
        blocks: vec![MirBlock {
            id: BlockId::ENTRY,
            params: vec![],
            insts: vec![
                MirInst::Const { dst: VReg(2), imm: 0 },
                MirInst::Const { dst: VReg(3), imm: 8 },
                MirInst::Load {
                    region: MirMemRegion::MmioVolatile,
                    width: MirWidth::U64,
                    endian: MirEndian::Big,
                    dst: VReg(4),
                    base: VReg(0),
                    idx: VReg(2),
                },
                MirInst::BinOp {
                    op: MirBinOp::Bxor,
                    dst: VReg(5),
                    lhs: VReg(4),
                    rhs: VReg(1),
                },
                MirInst::Store {
                    region: MirMemRegion::MmioVolatile,
                    width: MirWidth::U32,
                    endian: MirEndian::Big,
                    base: VReg(0),
                    idx: VReg(3),
                    val: VReg(5),
                },
                MirInst::Load {
                    region: MirMemRegion::Ram,
                    width: MirWidth::U16,
                    endian: MirEndian::Big,
                    dst: VReg(6),
                    base: VReg(0),
                    idx: VReg(3),
                },
                MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(7),
                    lhs: VReg(5),
                    rhs: VReg(6),
                },
            ],
            terminator: MirTerminator::Return { value: VReg(7) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let mmio_art = compile_linked_mir_to_aarch64(
        &mmio_be_mir,
        &[],
        RegAllocPolicy::CanonicalLinkedPcc,
        None,
    )
    .expect("MMIO + BE lowering");
    all_emitted_bytes.extend_from_slice(&mmio_art.lowered.text_bytes);

    // Live `llvm-mc 21.1.8 --triple=aarch64 --disassemble` parity across EVERY emitted instruction!
    verify_llvm_mc_disassembly(&all_emitted_bytes, "full_corpus_plus_stress");
    println!(
        "A64_CORPUS_LLVM_MC_PARITY leaf_kernels={} total_words_disassembled={}",
        leaf_compiled,
        all_emitted_bytes.len() / 4
    );
}

#[test]
fn aarch64_linked_call_sw_compilation_placement_and_negative_controls() {
    // 1. Compile leaf callee: `callee_mix(a, b) -> (a * 3) ^ (b + 7)`
    let callee_src = r#"
fn callee_mix(%a: i64, %b: i64) -> i64 {
    %c3 = const 3
    %c7 = const 7
    %t0 = i64.mul %a, %c3
    %t1 = i64.add %b, %c7
    %r = i64.xor %t0, %t1
    ret %r
}
"#;
    let callee_art =
        compile_store_world_ssa_to_aarch64_ra(callee_src, RegAllocPolicy::CanonicalLinkedPcc)
            .expect("compile leaf callee");
    let callee_hash = callee_art.lowered.ssa_blake3.clone();

    let callee_entry = Aarch64LinkedCallee {
        callee_idx: 0,
        name: "callee_mix".to_string(),
        callee_hash: callee_hash.clone(),
        arity: 2,
        static_stack_bytes: callee_art.static_stack_bound_bytes,
        text_bytes: callee_art.lowered.text_bytes.clone(),
    };

    // 2. Build a linked caller MIR with values live across TWO `call_sw` invocations
    //    AND swapped argument order (`call(v1, v0)` to test cycle-safe parallel-copy!).
    let caller_mir = MirFunc {
        name: "linked_caller_sw".to_string(),
        ssa_blake3: "3".repeat(64),
        arity: 3,
        num_vregs: 8,
        vreg_classes: vec![RegClass::Gpr; 8],
        entry_vregs: vec![VReg(0), VReg(1), VReg(2)],
        ret_vreg: VReg(7),
        blocks: vec![MirBlock {
            id: BlockId::ENTRY,
            params: vec![],
            insts: vec![
                // First call: v3 = callee_mix(v1, v0)  [swapped args!]
                MirInst::Call {
                    dst: VReg(3),
                    callee_idx: 0,
                    callee_hash: callee_hash.clone(),
                    is_store_world: true,
                    args: vec![VReg(1), VReg(0)],
                },
                // Second call: v4 = callee_mix(v3, v2) [v0, v1, v2 live across call 1!]
                MirInst::Call {
                    dst: VReg(4),
                    callee_idx: 0,
                    callee_hash: callee_hash.clone(),
                    is_store_world: true,
                    args: vec![VReg(3), VReg(2)],
                },
                MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(5),
                    lhs: VReg(4),
                    rhs: VReg(0),
                },
                MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(6),
                    lhs: VReg(5),
                    rhs: VReg(1),
                },
                MirInst::BinOp {
                    op: MirBinOp::Bxor,
                    dst: VReg(7),
                    lhs: VReg(6),
                    rhs: VReg(2),
                },
            ],
            terminator: MirTerminator::Return { value: VReg(7) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };

    let linked_art = compile_linked_mir_to_aarch64(
        &caller_mir,
        &[callee_entry.clone()],
        RegAllocPolicy::CanonicalLinkedPcc,
        None,
    )
    .expect("compile linked call_sw caller");

    assert!(linked_art.aarch64_abi_frame.uses_frame_pointer);
    assert!(linked_art.aarch64_abi_frame.sp_16_aligned);
    assert!(linked_art
        .aarch64_abi_frame
        .saved_callee_regs
        .contains(&"x29".to_string()));
    assert!(linked_art
        .aarch64_abi_frame
        .saved_callee_regs
        .contains(&"x30".to_string()));
    assert_eq!(linked_art.call_sites.len(), 2);
    assert_eq!(linked_art.callee_placements.len(), 1);
    assert_eq!(linked_art.callee_placements[0].target_offset % 16, 0);
    assert_eq!(
        linked_art.static_stack_bound_bytes,
        linked_art.aarch64_abi_frame.peak_stack_bytes + callee_entry.static_stack_bytes
    );

    verify_llvm_mc_disassembly(&linked_art.lowered.text_bytes, "linked_call_sw_image");

    // Verify exact simulator parity across 100 inputs!
    let mix = |a: u64, b: u64| a.wrapping_mul(3) ^ b.wrapping_add(7);
    for i in 0u64..100 {
        let a = i.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(13);
        let b = i.wrapping_mul(0xbf58_476d_1ce4_e5b9).wrapping_add(41);
        let c = i.wrapping_mul(0x94d0_49bb_1331_11eb).wrapping_add(97);
        let expected = mix(mix(b, a), c).wrapping_add(a).wrapping_add(b) ^ c;
        let mut mem = BTreeMap::new();
        let sim = exec_a64_sim(&linked_art.lowered.text_bytes, &[a, b, c], &mut mem, 10_000)
            .expect("sim linked call_sw");
        assert_eq!(sim.ret_x0, expected, "linked call_sw mismatch at i={i}");
        assert!(sim.sp_restored, "SP not restored");
        assert!(sim.callee_saved_preserved, "callee-saved clobbered");
    }

    // --- Fail-Closed Negative Controls ---
    // 1. Leaf mode without callee table -> MUST reject!
    assert!(
        compile_linked_mir_to_aarch64(&caller_mir, &[], RegAllocPolicy::CanonicalLinkedPcc, None)
            .is_err(),
        "call_sw without callee table must fail closed"
    );
    // 2. Callee hash mismatch -> MUST reject!
    let mut bad_hash = callee_entry.clone();
    bad_hash.callee_hash = "f".repeat(64);
    assert!(
        compile_linked_mir_to_aarch64(
            &caller_mir,
            &[bad_hash],
            RegAllocPolicy::CanonicalLinkedPcc,
            None
        )
        .is_err(),
        "callee hash mismatch must fail closed"
    );
    // 3. Arity mismatch -> MUST reject!
    let mut bad_arity = callee_entry.clone();
    bad_arity.arity = 3;
    assert!(
        compile_linked_mir_to_aarch64(
            &caller_mir,
            &[bad_arity],
            RegAllocPolicy::CanonicalLinkedPcc,
            None
        )
        .is_err(),
        "callee arity mismatch must fail closed"
    );
    // 4. Unaligned / invalid callee machine bytes -> MUST reject!
    let mut bad_bytes = callee_entry;
    bad_bytes.text_bytes = vec![0xff, 0xff, 0xff, 0xff];
    assert!(
        compile_linked_mir_to_aarch64(
            &caller_mir,
            &[bad_bytes],
            RegAllocPolicy::CanonicalLinkedPcc,
            None
        )
        .is_err(),
        "corrupted callee opcode word must fail closed"
    );
}

#[test]
fn aarch64_live_prot_none_poisoned_stack_5200_call_differential_parity() {
    // --- Kernel 1: Bounded loop + break_if + memory read/write over guarded buffer ---
    let k1_src = r#"
@pre writable_const 0 16
fn a64_loop_buf_sum(buf.u8 %buf, %n: i64, %salt: i64, %limit: i64) -> i64 {
    %c0 = const 0
    %c8 = const 8
    %acc = copy %salt
    for %i in 0..%n {
        %b = buf.load.u8 %buf, %i
        %acc = i64.add %acc, %b
        %acc = i64.xor %acc, %i
        %stop = i64.eq %i, %limit
        break_if %stop
    }
    buf.store.u64 %buf, %c0, %acc
    buf.store.u64 %buf, %c8, %n
    ret %acc
}
"#;
    let k1_art =
        compile_store_world_ssa_to_aarch64_ra(k1_src, RegAllocPolicy::CanonicalLinkedPcc)
            .expect("compile k1");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let k1_prog = parse_store_world_ssa(k1_src, &reg).expect("parse k1");
    let k1_mir = MirFunc::from_store_world_program(&k1_prog).expect("mir k1");

    // --- Kernel 2: High-pressure 26-simultaneously-live spilling kernel (> 22 AArch64 GPRs!) ---
    let k2_src = r#"
fn a64_spill_stress(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
    %s0 = i64.add %a, %b
    %s1 = i64.sub %c, %d
    %s2 = i64.mul %a, %c
    %s3 = i64.xor %b, %d
    %s4 = i64.add %s0, %c
    %s5 = i64.xor %s1, %a
    %s6 = i64.mul %s2, %b
    %s7 = i64.add %s3, %d
    %s8 = i64.sub %s4, %s1
    %s9 = i64.or %s5, %s2
    %s10 = i64.and %s6, %s3
    %s11 = i64.add %s7, %s4
    %s12 = i64.xor %s8, %s5
    %s13 = i64.add %s9, %s6
    %s14 = i64.sub %s10, %s7
    %s15 = i64.xor %s11, %s8
    %s16 = i64.add %s12, %s9
    %s17 = i64.mul %s13, %s10
    %s18 = i64.add %s14, %s11
    %s19 = i64.xor %s15, %s12
    %s20 = i64.add %s16, %s13
    %s21 = i64.sub %s17, %s14
    %s22 = i64.xor %s18, %s15
    %s23 = i64.add %s19, %s16
    %s24 = i64.xor %s20, %s17
    %s25 = i64.add %s21, %s18
    %r0 = i64.add %s0, %s1
    %r1 = i64.xor %r0, %s2
    %r2 = i64.add %r1, %s3
    %r3 = i64.xor %r2, %s4
    %r4 = i64.add %r3, %s5
    %r5 = i64.xor %r4, %s6
    %r6 = i64.add %r5, %s7
    %r7 = i64.xor %r6, %s8
    %r8 = i64.add %r7, %s9
    %r9 = i64.xor %r8, %s10
    %r10 = i64.add %r9, %s11
    %r11 = i64.xor %r10, %s12
    %r12 = i64.add %r11, %s13
    %r13 = i64.xor %r12, %s14
    %r14 = i64.add %r13, %s15
    %r15 = i64.xor %r14, %s16
    %r16 = i64.add %r15, %s17
    %r17 = i64.xor %r16, %s18
    %r18 = i64.add %r17, %s19
    %r19 = i64.xor %r18, %s20
    %r20 = i64.add %r19, %s21
    %r21 = i64.xor %r20, %s22
    %r22 = i64.add %r21, %s23
    %r23 = i64.xor %r22, %s24
    %r24 = i64.add %r23, %s25
    ret %r24
}
"#;
    let k2_art =
        compile_store_world_ssa_to_aarch64_ra(k2_src, RegAllocPolicy::CanonicalLinkedPcc)
            .expect("compile k2");
    assert!(
        k2_art.aarch64_abi_frame.spill_slots_count >= 1,
        "k2 must trigger real AArch64 stack spills under CanonicalLinkedPcc"
    );
    let k2_prog = parse_store_world_ssa(k2_src, &reg).expect("parse k2");
    let k2_mir = MirFunc::from_store_world_program(&k2_prog).expect("mir k2");

    // --- Kernel 3: Big-Endian load_be / store_be wire framing ---
    let k3_src = r#"
@pre writable_const 0 16
fn a64_be_frame(buf.u8 %buf, %key: i64, %mask: i64, %extra: i64) -> i64 {
    %c0 = const 0
    %c8 = const 8
    %v0 = buf.load_be.u64 %buf, %c0
    %v1 = buf.load_be.u32 %buf, %c8
    %t0 = i64.xor %v0, %key
    %t1 = i64.add %t0, %v1
    %t2 = i64.and %t1, %mask
    %t3 = i64.add %t2, %extra
    buf.store_be.u64 %buf, %c0, %t3
    buf.store_be.u32 %buf, %c8, %t1
    ret %t3
}
"#;
    let k3_art =
        compile_store_world_ssa_to_aarch64_ra(k3_src, RegAllocPolicy::CanonicalLinkedPcc)
            .expect("compile k3");
    let k3_prog = parse_store_world_ssa(k3_src, &reg).expect("parse k3");
    let k3_mir = MirFunc::from_store_world_program(&k3_prog).expect("mir k3");

    // --- Kernel 4: Linked `call_sw` caller -> leaf callee ---
    let callee_src = r#"
fn callee_hash_step(%x: i64, %y: i64) -> i64 {
    %p = const 1099511628211
    %t = i64.xor %x, %y
    %r = i64.mul %t, %p
    ret %r
}
"#;
    let callee_art =
        compile_store_world_ssa_to_aarch64_ra(callee_src, RegAllocPolicy::CanonicalLinkedPcc)
            .expect("compile callee");
    let callee_hash = callee_art.lowered.ssa_blake3.clone();
    let callee_entry = Aarch64LinkedCallee {
        callee_idx: 0,
        name: "callee_hash_step".to_string(),
        callee_hash: callee_hash.clone(),
        arity: 2,
        static_stack_bytes: callee_art.static_stack_bound_bytes,
        text_bytes: callee_art.lowered.text_bytes.clone(),
    };
    let k4_mir = MirFunc {
        name: "a64_linked_hash2".to_string(),
        ssa_blake3: "4".repeat(64),
        arity: 4,
        num_vregs: 8,
        vreg_classes: vec![RegClass::Gpr; 8],
        entry_vregs: vec![VReg(0), VReg(1), VReg(2), VReg(3)],
        ret_vreg: VReg(7),
        blocks: vec![MirBlock {
            id: BlockId::ENTRY,
            params: vec![],
            insts: vec![
                MirInst::Call {
                    dst: VReg(4),
                    callee_idx: 0,
                    callee_hash: callee_hash.clone(),
                    is_store_world: true,
                    args: vec![VReg(0), VReg(1)],
                },
                MirInst::Call {
                    dst: VReg(5),
                    callee_idx: 0,
                    callee_hash: callee_hash.clone(),
                    is_store_world: true,
                    args: vec![VReg(4), VReg(2)],
                },
                MirInst::BinOp {
                    op: MirBinOp::Bxor,
                    dst: VReg(6),
                    lhs: VReg(5),
                    rhs: VReg(3),
                },
                MirInst::BinOp {
                    op: MirBinOp::Add,
                    dst: VReg(7),
                    lhs: VReg(6),
                    rhs: VReg(0),
                },
            ],
            terminator: MirTerminator::Return { value: VReg(7) },
            loop_depth: 0,
        }],
        loops: vec![],
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let k4_art = compile_linked_mir_to_aarch64(
        &k4_mir,
        &[callee_entry],
        RegAllocPolicy::CanonicalLinkedPcc,
        None,
    )
    .expect("compile k4");

    // --- Kernel 5: Real production OS kernel (`os_cap_arena.nssa` — 1 buffer + 3 scalars) ---
    let k5_src = include_str!("../../../kernels/os/os_cap_arena.nssa");
    let k5_art =
        compile_store_world_ssa_to_aarch64_ra(k5_src, RegAllocPolicy::OptimizedLeaf)
            .expect("compile os_cap_arena");
    let k5_prog = parse_store_world_ssa(k5_src, &reg).expect("parse os_cap_arena");
    let k5_mir = MirFunc::from_store_world_program(&k5_prog).expect("mir os_cap_arena");

    // Deterministic xorshift64* PRNG for reproducible test vectors
    let mut seed: u64 = 0x5EED_A640_2026_1217;
    let mut next_u64 = || -> u64 {
        seed ^= seed >> 12;
        seed ^= seed << 25;
        seed ^= seed >> 27;
        seed.wrapping_mul(0x2545_F491_4F6C_DD1D)
    };

    // Total calls: 1,300 * 4 = 5,200 calls (exceeding >= 5,000 requirement)!
    let per_kernel = 1_300usize;
    let mut total_verified_calls = 0usize;
    let observed_provenance: Aarch64ExecProvenance;
    assert_eq!(
        Aarch64ExecProvenance::Aarch64FormalModelSim.as_str(),
        "aarch64_formal_model_sim"
    );

    // 1. Run K1 (1,300 calls): bounded loop + break_if + guarded buffer right next to PROT_NONE!
    {
        let mut cases = Vec::with_capacity(per_kernel);
        for _ in 0..per_kernel {
            let n = next_u64() % 17; // 0..=16 bytes inside 16-byte guarded buffer!
            let salt = next_u64();
            let limit = next_u64() % 20;
            let b0 = next_u64();
            let b1 = next_u64();
            cases.push([n, salt, limit, b0, b1]);
        }
        let elf = build_aarch64_prot_none_batch_elf(&k1_art.lowered.text_bytes, &cases, true, None, 16);
        let (prov, out) = run_aarch64_elf(&elf, "k1_loop");
        observed_provenance = prov;
        assert!(
            out.status.success(),
            "k1 runner failed: {:?} (code {:?})",
            out.status,
            out.status.code()
        );
        assert_eq!(out.stdout.len(), per_kernel * 24);
        for (i, case) in cases.iter().enumerate() {
            let mut mir_mem = BTreeMap::new();
            let base: u64 = 0x10000;
            for (k, &b) in case[3].to_le_bytes().iter().enumerate() {
                mir_mem.insert(base + k as u64, b);
            }
            for (k, &b) in case[4].to_le_bytes().iter().enumerate() {
                mir_mem.insert(base + 8 + k as u64, b);
            }
            let mir_res =
                eval_mir_func(&k1_mir, &[base, case[0], case[1], case[2]], &mut mir_mem, 50_000)
                    .expect("eval_mir k1");
            let MirEvalOutcome::Returned(exp_ret) = mir_res else {
                panic!("unexpected k1 trap");
            };
            let exp_b0 = sim_read_mem(&mir_mem, base, 8);
            let exp_b1 = sim_read_mem(&mir_mem, base + 8, 8);

            let mut sim_mem = BTreeMap::new();
            sim_write_mem(&mut sim_mem, base, case[3], 8);
            sim_write_mem(&mut sim_mem, base + 8, case[4], 8);
            let sim_res = exec_a64_sim(
                &k1_art.lowered.text_bytes,
                &[base, case[0], case[1], case[2]],
                &mut sim_mem,
                50_000,
            )
            .expect("sim k1");
            assert!(sim_res.sp_restored && sim_res.callee_saved_preserved);
            assert_eq!(sim_res.ret_x0, exp_ret);
            assert_eq!(sim_read_mem(&sim_mem, base, 8), exp_b0);
            assert_eq!(sim_read_mem(&sim_mem, base + 8, 8), exp_b1);

            let chunk = &out.stdout[i * 24..(i + 1) * 24];
            let got_ret = u64::from_le_bytes(chunk[0..8].try_into().unwrap());
            let got_b0 = u64::from_le_bytes(chunk[8..16].try_into().unwrap());
            let got_b1 = u64::from_le_bytes(chunk[16..24].try_into().unwrap());
            assert_eq!(got_ret, exp_ret, "k1 live ret mismatch at {i}");
            assert_eq!(got_b0, exp_b0, "k1 live buf[0..8] mismatch at {i}");
            assert_eq!(got_b1, exp_b1, "k1 live buf[8..16] mismatch at {i}");
        }
        total_verified_calls += per_kernel;
    }

    // 2. Run K2 (1,300 calls): heavy stack-spilling arithmetic kernel under poisoned stack!
    {
        let mut cases = Vec::with_capacity(per_kernel);
        for _ in 0..per_kernel {
            cases.push([next_u64(), next_u64(), next_u64(), next_u64(), 0]);
        }
        let elf = build_aarch64_prot_none_batch_elf(&k2_art.lowered.text_bytes, &cases, false, None, 16);
        let (prov, out) = run_aarch64_elf(&elf, "k2_spill");
        assert_eq!(prov, observed_provenance);
        assert!(out.status.success(), "k2 runner failed: {:?}", out.status);
        assert_eq!(out.stdout.len(), per_kernel * 24);
        for (i, case) in cases.iter().enumerate() {
            let mut mir_mem = BTreeMap::new();
            let MirEvalOutcome::Returned(exp_ret) =
                eval_mir_func(&k2_mir, &[case[3], case[0], case[1], case[2]], &mut mir_mem, 50_000)
                    .expect("eval_mir k2")
            else {
                panic!("unexpected k2 trap");
            };
            let mut sim_mem = BTreeMap::new();
            let sim_res = exec_a64_sim(
                &k2_art.lowered.text_bytes,
                &[case[3], case[0], case[1], case[2]],
                &mut sim_mem,
                50_000,
            )
            .expect("sim k2");
            assert!(sim_res.sp_restored && sim_res.callee_saved_preserved);
            assert_eq!(sim_res.ret_x0, exp_ret);
            let got_ret = u64::from_le_bytes(out.stdout[i * 24..i * 24 + 8].try_into().unwrap());
            assert_eq!(got_ret, exp_ret, "k2 live spill mismatch at {i}");
        }
        total_verified_calls += per_kernel;
    }

    // 3. Run K3 (1,300 calls): big-endian load_be/store_be on guarded 16-byte buffer!
    {
        let mut cases = Vec::with_capacity(per_kernel);
        for _ in 0..per_kernel {
            cases.push([next_u64(), next_u64(), next_u64(), next_u64(), next_u64()]);
        }
        let elf = build_aarch64_prot_none_batch_elf(&k3_art.lowered.text_bytes, &cases, true, None, 16);
        let (prov, out) = run_aarch64_elf(&elf, "k3_be");
        assert_eq!(prov, observed_provenance);
        assert!(out.status.success(), "k3 runner failed: {:?}", out.status);
        assert_eq!(out.stdout.len(), per_kernel * 24);
        for (i, case) in cases.iter().enumerate() {
            let mut mir_mem = BTreeMap::new();
            let base: u64 = 0x20000;
            sim_write_mem(&mut mir_mem, base, case[3], 8);
            sim_write_mem(&mut mir_mem, base + 8, case[4], 8);
            let MirEvalOutcome::Returned(exp_ret) =
                eval_mir_func(&k3_mir, &[base, case[0], case[1], case[2]], &mut mir_mem, 50_000)
                    .expect("eval_mir k3")
            else {
                panic!("unexpected k3 trap");
            };
            let exp_b0 = sim_read_mem(&mir_mem, base, 8);
            let exp_b1 = sim_read_mem(&mir_mem, base + 8, 8);
            let chunk = &out.stdout[i * 24..(i + 1) * 24];
            assert_eq!(
                u64::from_le_bytes(chunk[0..8].try_into().unwrap()),
                exp_ret,
                "k3 live ret mismatch at {i}"
            );
            assert_eq!(
                u64::from_le_bytes(chunk[8..16].try_into().unwrap()),
                exp_b0,
                "k3 live be buf0 mismatch at {i}"
            );
            assert_eq!(
                u64::from_le_bytes(chunk[16..24].try_into().unwrap()),
                exp_b1,
                "k3 live be buf1 mismatch at {i}"
            );
        }
        total_verified_calls += per_kernel;
    }

    // 4. Run K4 (1,300 calls): linked `call_sw` (`BL` + FP/LR save + callee-saved preservation)!
    {
        let mut cases = Vec::with_capacity(per_kernel);
        for _ in 0..per_kernel {
            cases.push([next_u64(), next_u64(), next_u64(), next_u64(), 0]);
        }
        let elf = build_aarch64_prot_none_batch_elf(&k4_art.lowered.text_bytes, &cases, false, None, 16);
        let (prov, out) = run_aarch64_elf(&elf, "k4_linked_call_sw");
        assert_eq!(prov, observed_provenance);
        assert!(out.status.success(), "k4 runner failed: {:?}", out.status);
        assert_eq!(out.stdout.len(), per_kernel * 24);
        let hstep = |x: u64, y: u64| (x ^ y).wrapping_mul(1_099_511_628_211u64);
        for (i, case) in cases.iter().enumerate() {
            let (a, b, c, d) = (case[3], case[0], case[1], case[2]);
            let exp_ret = (hstep(hstep(a, b), c) ^ d).wrapping_add(a);
            let mut sim_mem = BTreeMap::new();
            let sim_res = exec_a64_sim(
                &k4_art.lowered.text_bytes,
                &[a, b, c, d],
                &mut sim_mem,
                50_000,
            )
            .expect("sim k4");
            assert!(sim_res.sp_restored && sim_res.callee_saved_preserved);
            assert_eq!(sim_res.ret_x0, exp_ret);
            let got_ret = u64::from_le_bytes(out.stdout[i * 24..i * 24 + 8].try_into().unwrap());
            assert_eq!(got_ret, exp_ret, "k4 live linked call_sw mismatch at {i}");
        }
        total_verified_calls += per_kernel;
    }

    // Also run 100 calls on real production OS kernel `os_cap_arena.nssa` via live PROT_NONE runner!
    {
        let mut cases = Vec::with_capacity(100);
        for _ in 0..100 {
            // op in 0..=4 (MINT/CHECK/ATTENUATE/REVOKE + invalid op negative check)
            cases.push([0, next_u64() % 5, next_u64() % 32, 1, 0]);
        }
        let elf = build_aarch64_prot_none_batch_elf(
            &k5_art.lowered.text_bytes,
            &cases,
            true,
            Some(2048),
            4096,
        );
        let (prov, out) = run_aarch64_elf(&elf, "k5_os_cap_arena");
        assert_eq!(prov, observed_provenance);
        assert!(out.status.success(), "k5 os_cap_arena failed: {:?}", out.status);
        assert_eq!(out.stdout.len(), 100 * 24);
        for (i, case) in cases.iter().enumerate() {
            let mut mir_mem = BTreeMap::new();
            let base: u64 = 0x30000;
            sim_write_mem(&mut mir_mem, base, case[3], 8);
            sim_write_mem(&mut mir_mem, base + 8, case[4], 8);
            let MirEvalOutcome::Returned(exp_ret) =
                eval_mir_func(
                    &k5_mir,
                    &[base, base + 2048, case[1], case[2]],
                    &mut mir_mem,
                    200_000,
                )
                .expect("eval_mir os_cap_arena")
            else {
                panic!("unexpected os_cap_arena trap");
            };
            let got_ret = u64::from_le_bytes(out.stdout[i * 24..i * 24 + 8].try_into().unwrap());
            assert_eq!(got_ret, exp_ret, "os_cap_arena mismatch at {i}");
        }
        total_verified_calls += 100;
    }

    assert!(
        total_verified_calls >= 5_000,
        "must verify >= 5,000 calls, got {total_verified_calls}"
    );
    // Honest provenance check: on x86_64 host, MUST NEVER claim `aarch64_native_silicon`!
    if cfg!(target_arch = "x86_64") {
        assert_eq!(
            observed_provenance,
            Aarch64ExecProvenance::QemuAarch64Emulated,
            "x86_64 host MUST type QEMU runs honestly as `qemu_aarch64_emulated`"
        );
    }

    // --- Live Negative Control A: `PROT_NONE` Guard Page MUST Terminate With `SIGSEGV` (11)! ---
    let fault_elf = build_aarch64_prot_none_fault_probe_elf();
    let (_, fault_out) = run_aarch64_elf(&fault_elf, "neg_prot_none_sigsegv");
    assert!(
        !fault_out.status.success(),
        "PROT_NONE guard-page write MUST fault, not succeed"
    );
    assert_eq!(
        fault_out.status.signal(),
        Some(11),
        "PROT_NONE guard-page write MUST raise SIGSEGV (signal 11), got {:?}",
        fault_out.status
    );

    // --- Live Negative Control B: Callee-Saved `x19` Clobber MUST Be Caught (exit code 40)! ---
    let bad_clobber_bytes = encode_stream(&[
        A64Inst::Movz {
            rd: A64Reg::X19,
            imm16: 0,
            hw: 0,
        },
        A64Inst::Ret { rn: A64Reg::LR },
    ])
    .expect("encode bad clobber kernel");
    let clobber_elf = build_aarch64_prot_none_batch_elf(
        &bad_clobber_bytes,
        &[[1, 2, 3, 4, 5]],
        false,
        None,
        16,
    );
    let (_, clobber_out) = run_aarch64_elf(&clobber_elf, "neg_callee_saved_x19_clobber");
    assert_eq!(
        clobber_out.status.code(),
        Some(40),
        "callee-saved x19 clobber MUST fail with exit code 40, got {:?}",
        clobber_out.status
    );

    println!(
        "AARCH64_PARITY_GATE_PASS provenance={} calls={} mismatches=0 sigsegv_neg_ctrl=SIGSEGV(11) clobber_neg_ctrl=exit(40)",
        observed_provenance.as_str(),
        total_verified_calls
    );
}

#[test]
fn aarch64_backend_kit_lap_roundtrip_rejects_corrupted_bytes() {
    let kit = Aarch64BackendKit;
    assert_eq!(kit.isa(), TargetIsa::Aarch64);
    assert!(kit.verify_encoded_roundtrip(&[0xff, 0xff, 0xff, 0xff]).is_err());
    assert!(kit.verify_encoded_roundtrip(&[0x00, 0x01, 0x02]).is_err());
}
