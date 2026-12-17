//! Verus-verified Pure `#![no_std]` Zero-Dependency Linux x86_64 cBPF Seccomp Filter
//! Builder, Bounds Verifier, and Formal Operational Semantics (`r[TCBGLUE-SANDBOX-01]`).
//!
//! Guarantees proven by Verus (`--no-cheating`):
//! - Formal cBPF instruction representation (`SockFilter`), exact 8-byte little-endian encoding,
//!   and strict forward-only program bounds verification (`validate_cbpf_program_bounds`).
//! - Complete executable + specification cBPF VM (`spec_eval_cbpf` / `eval_cbpf_program`).
//! - Strict default-kill allowlist cBPF program (`build_strict_allowlist_seccomp_cbpf`):
//!   - Non-`AUDIT_ARCH_X86_64` architecture -> `SECCOMP_RET_KILL_PROCESS`.
//!   - x32 ABI syscalls (`nr >= 0x4000_0000`) -> `SECCOMP_RET_KILL_PROCESS`.
//!   - Every unlisted syscall defaults to `SECCOMP_RET_KILL_PROCESS`.
//!   - Explicitly proven killed: `execve` (59), `socket` (41), `connect` (42), `ptrace` (101),
//!     and `openat` (257) whenever any write/create flag (`O_WRONLY|O_RDWR|O_CREAT|O_TRUNC`) is set.
//! - Option B `bwrap --seccomp 0` denylist cBPF builder (`build_sandbox_denylist_seccomp_cbpf_bytes`),
//!   proving bounds, `AUDIT_ARCH_X86_64` + x32 kills, and `EPERM` on all 61 container-escape/net syscalls.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// cBPF opcodes (Linux `include/uapi/linux/bpf_common.h`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BPF_LD_W_ABS: u16 = 0x20;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BPF_JMP_JEQ_K: u16 = 0x15;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BPF_JMP_JGE_K: u16 = 0x35;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BPF_JMP_JSET_K: u16 = 0x45;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BPF_RET_K: u16 = 0x06;

/// Linux `seccomp_data` field byte offsets.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SECCOMP_DATA_NR_OFFSET: u32 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SECCOMP_DATA_ARCH_OFFSET: u32 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SECCOMP_DATA_ARG2_LO_OFFSET: u32 = 32;

/// Linux x86_64 architecture & seccomp return action constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const X32_SYSCALL_BIT: u32 = 0x4000_0000;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SECCOMP_RET_ERRNO_EPERM: u32 = 0x0005_0001;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;

/// Bitmask of forbidden `openat(2)` flags outside strict read-only policy:
/// `O_WRONLY (0x1) | O_RDWR (0x2) | O_CREAT (0x40) | O_TRUNC (0x200) = 0x243`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPENAT_FORBIDDEN_WRITE_FLAGS: u32 = 0x0000_0243;

/// Linux x86_64 syscall numbers referenced in formal security theorems.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYS_SOCKET: u32 = 41;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYS_CONNECT: u32 = 42;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYS_EXECVE: u32 = 59;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYS_PTRACE: u32 = 101;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYS_OPENAT: u32 = 257;

/// Strict default-kill allowlist syscalls (excluding `openat`, which is policy-gated separately).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STRICT_ALLOWLIST_COUNT: usize = 11;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STRICT_ALLOWLIST_SYSCALLS: [u32; STRICT_ALLOWLIST_COUNT] = [
    0,   // read
    1,   // write
    3,   // close
    5,   // fstat
    8,   // lseek
    9,   // mmap
    10,  // mprotect
    11,  // munmap
    12,  // brk
    60,  // exit
    231, // exit_group
];

/// Exact instruction count (`23`) and byte length (`184`) of the strict default-kill allowlist filter.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STRICT_ALLOWLIST_PROG_LEN: usize = 23;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STRICT_ALLOWLIST_BYTES_LEN: usize = STRICT_ALLOWLIST_PROG_LEN * 8;

/// Exact 61 blocked Linux x86_64 syscalls for the disposable Option B `bwrap` sandbox.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BLOCKED_SYSCALL_COUNT: usize = 61;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BLOCKED_SYSCALLS: [u32; OPTB_BLOCKED_SYSCALL_COUNT] = [
    41, 42, 43, 44, 45, 46, 47, 49, 50, 53, 101, 135, 155, 159, 161, 163, 164, 165, 166, 167,
    168, 169, 175, 176, 212, 227, 246, 248, 249, 250, 272, 288, 298, 299, 303, 304, 305, 307,
    308, 310, 311, 312, 313, 317, 319, 320, 321, 323, 424, 425, 426, 427, 428, 429, 430, 431,
    432, 433, 434, 438, 442,
];

/// Exact instruction count (`69`) and byte length (`552`) of the Option B sandbox denylist filter.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DENYLIST_PROG_LEN: usize = 8 + OPTB_BLOCKED_SYSCALL_COUNT;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DENYLIST_BYTES_LEN: usize = OPTB_DENYLIST_PROG_LEN * 8;

/// Linux `struct sock_filter` (8 bytes in little-endian wire layout).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SockFilter {
    pub code: u16,
    pub jt: u8,
    pub jf: u8,
    pub k: u32,
}

/// Closed fail-closed error enum for cBPF program validation and evaluation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeccompCbpfCoreError {
    EmptyProgram,
    InvalidOpcode,
    InvalidLoadOffset,
    JumpOutOfBounds,
    MissingTerminalRet,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure spec predicate for membership in `STRICT_ALLOWLIST_SYSCALLS`.
pub open spec fn spec_in_strict_allowlist(nr: u32) -> bool {
    nr == 0u32 || nr == 1u32 || nr == 3u32 || nr == 5u32 || nr == 8u32
        || nr == 9u32 || nr == 10u32 || nr == 11u32 || nr == 12u32
        || nr == 60u32 || nr == 231u32
}

/// Pure spec predicate that `insn` at index `pc` in a program of length `len` is well-formed
/// and every outgoing jump stays strictly within `(pc + 1)..len`.
pub open spec fn spec_insn_in_bounds(insn: SockFilter, pc: int, len: int) -> bool {
    if insn.code == BPF_LD_W_ABS {
        (insn.k == SECCOMP_DATA_NR_OFFSET
            || insn.k == SECCOMP_DATA_ARCH_OFFSET
            || insn.k == SECCOMP_DATA_ARG2_LO_OFFSET)
            && pc + 1 < len
    } else if insn.code == BPF_JMP_JEQ_K
        || insn.code == BPF_JMP_JGE_K
        || insn.code == BPF_JMP_JSET_K
    {
        pc + 1 + (insn.jt as int) < len && pc + 1 + (insn.jf as int) < len
    } else {
        insn.code == BPF_RET_K
    }
}

/// Pure spec predicate that an entire cBPF program is non-empty, bounds-safe, and terminates.
pub open spec fn spec_cbpf_program_valid(prog: Seq<SockFilter>) -> bool {
    prog.len() > 0
        && prog[prog.len() - 1].code == BPF_RET_K
        && (forall|pc: int| 0 <= pc < prog.len() ==> spec_insn_in_bounds(#[trigger] prog[pc], pc, prog.len() as int))
}

/// Pure spec operational semantics of our forward-only Linux seccomp cBPF VM.
pub open spec fn spec_eval_cbpf_from(
    prog: Seq<SockFilter>,
    pc: int,
    acc: u32,
    arch: u32,
    nr: u32,
    arg2_flags: u32,
) -> u32
    decreases (if pc >= 0 && pc < prog.len() { (prog.len() - pc) as nat } else { 0nat }),
{
    if pc < 0 || pc >= prog.len() {
        SECCOMP_RET_KILL_PROCESS
    } else {
        let insn = prog[pc];
        if insn.code == BPF_RET_K {
            insn.k
        } else if insn.code == BPF_LD_W_ABS {
            let next_acc = if insn.k == SECCOMP_DATA_NR_OFFSET {
                nr
            } else if insn.k == SECCOMP_DATA_ARCH_OFFSET {
                arch
            } else {
                arg2_flags
            };
            spec_eval_cbpf_from(prog, pc + 1, next_acc, arch, nr, arg2_flags)
        } else if insn.code == BPF_JMP_JEQ_K {
            let next_pc = if acc == insn.k {
                pc + 1 + (insn.jt as int)
            } else {
                pc + 1 + (insn.jf as int)
            };
            spec_eval_cbpf_from(prog, next_pc, acc, arch, nr, arg2_flags)
        } else if insn.code == BPF_JMP_JGE_K {
            let next_pc = if acc >= insn.k {
                pc + 1 + (insn.jt as int)
            } else {
                pc + 1 + (insn.jf as int)
            };
            spec_eval_cbpf_from(prog, next_pc, acc, arch, nr, arg2_flags)
        } else if insn.code == BPF_JMP_JSET_K {
            let next_pc = if (acc & insn.k) != 0u32 {
                pc + 1 + (insn.jt as int)
            } else {
                pc + 1 + (insn.jf as int)
            };
            spec_eval_cbpf_from(prog, next_pc, acc, arch, nr, arg2_flags)
        } else {
            SECCOMP_RET_KILL_PROCESS
        }
    }
}

/// Top-level spec entry point for evaluating a cBPF program at `pc = 0`, `acc = 0`.
pub open spec fn spec_eval_cbpf(
    prog: Seq<SockFilter>,
    arch: u32,
    nr: u32,
    arg2_flags: u32,
) -> u32 {
    spec_eval_cbpf_from(prog, 0, 0u32, arch, nr, arg2_flags)
}

/// Pure spec construction of the exact 23-instruction strict default-kill allowlist cBPF filter.
pub open spec fn spec_strict_allowlist_prog() -> Seq<SockFilter> {
    seq![
        SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: SECCOMP_DATA_ARCH_OFFSET }, // 0
        SockFilter { code: BPF_JMP_JEQ_K, jt: 1, jf: 0, k: AUDIT_ARCH_X86_64 },       // 1
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS },   // 2
        SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: SECCOMP_DATA_NR_OFFSET },  // 3
        SockFilter { code: BPF_JMP_JGE_K, jt: 0, jf: 1, k: X32_SYSCALL_BIT },        // 4
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS },   // 5
        SockFilter { code: BPF_JMP_JEQ_K, jt: 15, jf: 0, k: 0u32 },                  // 6: read
        SockFilter { code: BPF_JMP_JEQ_K, jt: 14, jf: 0, k: 1u32 },                  // 7: write
        SockFilter { code: BPF_JMP_JEQ_K, jt: 13, jf: 0, k: 3u32 },                  // 8: close
        SockFilter { code: BPF_JMP_JEQ_K, jt: 12, jf: 0, k: 5u32 },                  // 9: fstat
        SockFilter { code: BPF_JMP_JEQ_K, jt: 11, jf: 0, k: 8u32 },                  // 10: lseek
        SockFilter { code: BPF_JMP_JEQ_K, jt: 10, jf: 0, k: 9u32 },                  // 11: mmap
        SockFilter { code: BPF_JMP_JEQ_K, jt: 9, jf: 0, k: 10u32 },                  // 12: mprotect
        SockFilter { code: BPF_JMP_JEQ_K, jt: 8, jf: 0, k: 11u32 },                  // 13: munmap
        SockFilter { code: BPF_JMP_JEQ_K, jt: 7, jf: 0, k: 12u32 },                  // 14: brk
        SockFilter { code: BPF_JMP_JEQ_K, jt: 6, jf: 0, k: 60u32 },                  // 15: exit
        SockFilter { code: BPF_JMP_JEQ_K, jt: 5, jf: 0, k: 231u32 },                 // 16: exit_group
        SockFilter { code: BPF_JMP_JEQ_K, jt: 0, jf: 3, k: SYS_OPENAT },             // 17: openat
        SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: SECCOMP_DATA_ARG2_LO_OFFSET }, // 18: openat flags
        SockFilter { code: BPF_JMP_JSET_K, jt: 1, jf: 0, k: OPENAT_FORBIDDEN_WRITE_FLAGS }, // 19: reject write/create
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_ALLOW },          // 20: RO openat allow
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS },   // 21: default kill
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_ALLOW },          // 22: allowlisted syscall
    ]
}

/// Proves that the strict allowlist cBPF program satisfies all structural bounds invariants.
pub proof fn lemma_strict_allowlist_prog_valid()
    ensures
        spec_cbpf_program_valid(spec_strict_allowlist_prog()),
{
    let prog = spec_strict_allowlist_prog();
    assert(prog.len() == 23);
    assert forall|pc: int| 0 <= pc < 23 implies spec_insn_in_bounds(prog[pc], pc, 23) by {
        // Explicit small-index case split verified by Z3 in milliseconds.
        assert(pc == 0 || pc == 1 || pc == 2 || pc == 3 || pc == 4 || pc == 5
            || pc == 6 || pc == 7 || pc == 8 || pc == 9 || pc == 10 || pc == 11
            || pc == 12 || pc == 13 || pc == 14 || pc == 15 || pc == 16 || pc == 17
            || pc == 18 || pc == 19 || pc == 20 || pc == 21 || pc == 22);
    }
}

/// Complete behavioral soundness theorem for the strict default-kill allowlist cBPF filter:
/// 1. Non-`AUDIT_ARCH_X86_64` ALWAYS returns `SECCOMP_RET_KILL_PROCESS`.
/// 2. x32 ABI (`nr >= 0x4000_0000`) ALWAYS returns `SECCOMP_RET_KILL_PROCESS`.
/// 3. Allowlisted syscalls return `SECCOMP_RET_ALLOW`.
/// 4. `openat` (257) returns `SECCOMP_RET_KILL_PROCESS` if any write/create flag is set,
///    and `SECCOMP_RET_ALLOW` only for strictly read-only opens.
/// 5. EVERY unlisted syscall defaults to `SECCOMP_RET_KILL_PROCESS`.
pub proof fn lemma_strict_allowlist_exact_semantics(
    arch: u32,
    nr: u32,
    arg2_flags: u32,
)
    ensures
        arch != AUDIT_ARCH_X86_64
            ==> spec_eval_cbpf(spec_strict_allowlist_prog(), arch, nr, arg2_flags) == SECCOMP_RET_KILL_PROCESS,
        nr >= X32_SYSCALL_BIT
            ==> spec_eval_cbpf(spec_strict_allowlist_prog(), arch, nr, arg2_flags) == SECCOMP_RET_KILL_PROCESS,
        (arch == AUDIT_ARCH_X86_64 && nr < X32_SYSCALL_BIT && spec_in_strict_allowlist(nr))
            ==> spec_eval_cbpf(spec_strict_allowlist_prog(), arch, nr, arg2_flags) == SECCOMP_RET_ALLOW,
        (arch == AUDIT_ARCH_X86_64 && nr == SYS_OPENAT && (arg2_flags & OPENAT_FORBIDDEN_WRITE_FLAGS) != 0u32)
            ==> spec_eval_cbpf(spec_strict_allowlist_prog(), arch, nr, arg2_flags) == SECCOMP_RET_KILL_PROCESS,
        (arch == AUDIT_ARCH_X86_64 && nr == SYS_OPENAT && (arg2_flags & OPENAT_FORBIDDEN_WRITE_FLAGS) == 0u32)
            ==> spec_eval_cbpf(spec_strict_allowlist_prog(), arch, nr, arg2_flags) == SECCOMP_RET_ALLOW,
        (arch == AUDIT_ARCH_X86_64 && !spec_in_strict_allowlist(nr) && nr != SYS_OPENAT)
            ==> spec_eval_cbpf(spec_strict_allowlist_prog(), arch, nr, arg2_flags) == SECCOMP_RET_KILL_PROCESS,
{
    let prog = spec_strict_allowlist_prog();
    reveal_with_fuel(spec_eval_cbpf_from, 25);
    assert(prog[0].code == BPF_LD_W_ABS);
    assert(prog[1].code == BPF_JMP_JEQ_K);
    assert(prog[2].code == BPF_RET_K);
    assert(prog[3].code == BPF_LD_W_ABS);
    assert(prog[4].code == BPF_JMP_JGE_K);
    assert(prog[5].code == BPF_RET_K);
    assert(prog[17].code == BPF_JMP_JEQ_K);
    assert(prog[18].code == BPF_LD_W_ABS);
    assert(prog[19].code == BPF_JMP_JSET_K);
    assert(prog[20].code == BPF_RET_K);
    assert(prog[21].code == BPF_RET_K);
    assert(prog[22].code == BPF_RET_K);
}

/// Explicit security corollaries: `execve`, `socket`, `connect`, `ptrace`, and writable `openat`
/// are unconditionally killed with `SECCOMP_RET_KILL_PROCESS` under ANY architecture or flags.
pub proof fn lemma_strict_allowlist_kills_dangerous_syscalls(arch: u32, flags: u32)
    ensures
        spec_eval_cbpf(spec_strict_allowlist_prog(), arch, SYS_EXECVE, flags) == SECCOMP_RET_KILL_PROCESS,
        spec_eval_cbpf(spec_strict_allowlist_prog(), arch, SYS_SOCKET, flags) == SECCOMP_RET_KILL_PROCESS,
        spec_eval_cbpf(spec_strict_allowlist_prog(), arch, SYS_CONNECT, flags) == SECCOMP_RET_KILL_PROCESS,
        spec_eval_cbpf(spec_strict_allowlist_prog(), arch, SYS_PTRACE, flags) == SECCOMP_RET_KILL_PROCESS,
        ((flags & OPENAT_FORBIDDEN_WRITE_FLAGS) != 0u32)
            ==> spec_eval_cbpf(spec_strict_allowlist_prog(), arch, SYS_OPENAT, flags) == SECCOMP_RET_KILL_PROCESS,
{
    lemma_strict_allowlist_exact_semantics(arch, SYS_EXECVE, flags);
    lemma_strict_allowlist_exact_semantics(arch, SYS_SOCKET, flags);
    lemma_strict_allowlist_exact_semantics(arch, SYS_CONNECT, flags);
    lemma_strict_allowlist_exact_semantics(arch, SYS_PTRACE, flags);
    lemma_strict_allowlist_exact_semantics(arch, SYS_OPENAT, flags);
}

} // verus!

/// Encode a single `SockFilter` into its 8-byte little-endian Linux kernel wire representation.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res@[0] == (insn.code & 0xffu16) as u8,
        res@[1] == ((insn.code >> 8u16) & 0xffu16) as u8,
        res@[2] == insn.jt,
        res@[3] == insn.jf,
        res@[4] == (insn.k & 0xffu32) as u8,
        res@[5] == ((insn.k >> 8u32) & 0xffu32) as u8,
        res@[6] == ((insn.k >> 16u32) & 0xffu32) as u8,
        res@[7] == ((insn.k >> 24u32) & 0xffu32) as u8,
))]
#[inline]
pub fn encode_sock_filter(insn: SockFilter) -> [u8; 8] {
    [
        (insn.code & 0xffu16) as u8,
        ((insn.code >> 8u16) & 0xffu16) as u8,
        insn.jt,
        insn.jf,
        (insn.k & 0xffu32) as u8,
        ((insn.k >> 8u32) & 0xffu32) as u8,
        ((insn.k >> 16u32) & 0xffu32) as u8,
        ((insn.k >> 24u32) & 0xffu32) as u8,
    ]
}

/// Verify structural bounds, opcode validity, load offsets, and terminal `BPF_RET_K` on any cBPF program.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_cbpf_program_valid(prog@),
))]
pub fn validate_cbpf_program_bounds(prog: &[SockFilter]) -> Result<(), SeccompCbpfCoreError> {
    if prog.len() == 0 {
        return Err(SeccompCbpfCoreError::EmptyProgram);
    }
    if prog[prog.len() - 1].code != BPF_RET_K {
        return Err(SeccompCbpfCoreError::MissingTerminalRet);
    }
    let n = prog.len();
    let mut pc: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == prog@.len(),
            n > 0,
            prog@[n - 1].code == BPF_RET_K,
            0 <= pc <= n,
            forall|k: int| 0 <= k < pc as int ==> spec_insn_in_bounds(#[trigger] prog@[k], k, n as int),
        decreases n - pc,
    ))]
    while pc < n {
        let insn = prog[pc];
        if insn.code == BPF_LD_W_ABS {
            if insn.k != SECCOMP_DATA_NR_OFFSET
                && insn.k != SECCOMP_DATA_ARCH_OFFSET
                && insn.k != SECCOMP_DATA_ARG2_LO_OFFSET
            {
                return Err(SeccompCbpfCoreError::InvalidLoadOffset);
            }
            if pc + 1 >= n {
                return Err(SeccompCbpfCoreError::JumpOutOfBounds);
            }
        } else if insn.code == BPF_JMP_JEQ_K
            || insn.code == BPF_JMP_JGE_K
            || insn.code == BPF_JMP_JSET_K
        {
            let rem = n - 1 - pc;
            if (insn.jt as usize) >= rem || (insn.jf as usize) >= rem {
                return Err(SeccompCbpfCoreError::JumpOutOfBounds);
            }
        } else if insn.code != BPF_RET_K {
            return Err(SeccompCbpfCoreError::InvalidOpcode);
        }
        pc = pc + 1;
    }
    Ok(())
}

/// Executable cBPF seccomp evaluator proven equivalent to `spec_eval_cbpf`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cbpf_program_valid(prog@),
    ensures
        res == spec_eval_cbpf(prog@, arch, nr, arg2_flags),
))]
pub fn eval_cbpf_program(
    prog: &[SockFilter],
    arch: u32,
    nr: u32,
    arg2_flags: u32,
) -> u32 {
    let mut pc: usize = 0;
    let mut acc: u32 = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_cbpf_program_valid(prog@),
            pc < prog@.len(),
            spec_eval_cbpf(prog@, arch, nr, arg2_flags)
                == spec_eval_cbpf_from(prog@, pc as int, acc, arch, nr, arg2_flags),
        decreases prog@.len() - pc,
    ))]
    while pc < prog.len() {
        let insn = prog[pc];
        if insn.code == BPF_RET_K {
            return insn.k;
        } else if insn.code == BPF_LD_W_ABS {
            acc = if insn.k == SECCOMP_DATA_NR_OFFSET {
                nr
            } else if insn.k == SECCOMP_DATA_ARCH_OFFSET {
                arch
            } else {
                arg2_flags
            };
            pc = pc + 1;
        } else if insn.code == BPF_JMP_JEQ_K {
            let off = if acc == insn.k { insn.jt as usize } else { insn.jf as usize };
            pc = pc + 1 + off;
        } else if insn.code == BPF_JMP_JGE_K {
            let off = if acc >= insn.k { insn.jt as usize } else { insn.jf as usize };
            pc = pc + 1 + off;
        } else {
            let off = if (acc & insn.k) != 0u32 { insn.jt as usize } else { insn.jf as usize };
            pc = pc + 1 + off;
        }
    }
    SECCOMP_RET_KILL_PROCESS
}

/// Build the Verus-verified 23-instruction strict default-kill allowlist Linux x86_64 cBPF filter.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res@ =~= spec_strict_allowlist_prog(),
        spec_cbpf_program_valid(res@),
))]
pub fn build_strict_allowlist_seccomp_cbpf() -> [SockFilter; STRICT_ALLOWLIST_PROG_LEN] {
    let prog = [
        SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: SECCOMP_DATA_ARCH_OFFSET },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 1, jf: 0, k: AUDIT_ARCH_X86_64 },
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS },
        SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: SECCOMP_DATA_NR_OFFSET },
        SockFilter { code: BPF_JMP_JGE_K, jt: 0, jf: 1, k: X32_SYSCALL_BIT },
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 15, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[0] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 14, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[1] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 13, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[2] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 12, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[3] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 11, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[4] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 10, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[5] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 9, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[6] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 8, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[7] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 7, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[8] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 6, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[9] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 5, jf: 0, k: STRICT_ALLOWLIST_SYSCALLS[10] },
        SockFilter { code: BPF_JMP_JEQ_K, jt: 0, jf: 3, k: SYS_OPENAT },
        SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: SECCOMP_DATA_ARG2_LO_OFFSET },
        SockFilter { code: BPF_JMP_JSET_K, jt: 1, jf: 0, k: OPENAT_FORBIDDEN_WRITE_FLAGS },
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_ALLOW },
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS },
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_ALLOW },
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_strict_allowlist_prog_valid();
        assert(prog@ =~= spec_strict_allowlist_prog());
    }
    prog
}

/// Build the wire-encoded 184-byte strict default-kill allowlist Linux x86_64 cBPF filter.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_strict_allowlist_seccomp_cbpf_bytes() -> [u8; STRICT_ALLOWLIST_BYTES_LEN] {
    let prog = build_strict_allowlist_seccomp_cbpf();
    let mut out = [0u8; STRICT_ALLOWLIST_BYTES_LEN];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= STRICT_ALLOWLIST_PROG_LEN,
        decreases STRICT_ALLOWLIST_PROG_LEN - i,
    ))]
    while i < STRICT_ALLOWLIST_PROG_LEN {
        let enc = encode_sock_filter(prog[i]);
        let off = i * 8;
        out[off] = enc[0];
        out[off + 1] = enc[1];
        out[off + 2] = enc[2];
        out[off + 3] = enc[3];
        out[off + 4] = enc[4];
        out[off + 5] = enc[5];
        out[off + 6] = enc[6];
        out[off + 7] = enc[7];
        i = i + 1;
    }
    out
}

/// Build the Verus-verified 69-instruction Option B `bwrap --seccomp 0` denylist Linux x86_64
/// cBPF filter (kills non-x86_64 and x32 syscalls; returns `EPERM` for all 61 blocked syscalls).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_cbpf_program_valid(res@),
        res@[0].code == BPF_LD_W_ABS && res@[0].k == SECCOMP_DATA_ARCH_OFFSET,
        res@[1].code == BPF_JMP_JEQ_K && res@[1].k == AUDIT_ARCH_X86_64,
        res@[2].code == BPF_RET_K && res@[2].k == SECCOMP_RET_KILL_PROCESS,
        res@[3].code == BPF_LD_W_ABS && res@[3].k == SECCOMP_DATA_NR_OFFSET,
        res@[4].code == BPF_JMP_JGE_K && res@[4].k == X32_SYSCALL_BIT,
        res@[5].code == BPF_RET_K && res@[5].k == SECCOMP_RET_KILL_PROCESS,
        forall|k: int| 0 <= k < OPTB_BLOCKED_SYSCALL_COUNT as int ==>
            res@[6 + k].code == BPF_JMP_JEQ_K
                && res@[6 + k].k == OPTB_BLOCKED_SYSCALLS@[k]
                && (6 + k + 1 + (res@[6 + k].jt as int)) == (OPTB_DENYLIST_PROG_LEN as int - 1)
                && res@[6 + k].jf == 0u8,
        res@[OPTB_DENYLIST_PROG_LEN - 2].code == BPF_RET_K
            && res@[OPTB_DENYLIST_PROG_LEN - 2].k == SECCOMP_RET_ALLOW,
        res@[OPTB_DENYLIST_PROG_LEN - 1].code == BPF_RET_K
            && res@[OPTB_DENYLIST_PROG_LEN - 1].k == SECCOMP_RET_ERRNO_EPERM,
))]
pub fn build_sandbox_denylist_seccomp_cbpf() -> [SockFilter; OPTB_DENYLIST_PROG_LEN] {
    let mut prog = [SockFilter {
        code: BPF_RET_K,
        jt: 0,
        jf: 0,
        k: SECCOMP_RET_KILL_PROCESS,
    }; OPTB_DENYLIST_PROG_LEN];

    prog[0] = SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: SECCOMP_DATA_ARCH_OFFSET };
    prog[1] = SockFilter { code: BPF_JMP_JEQ_K, jt: 1, jf: 0, k: AUDIT_ARCH_X86_64 };
    prog[2] = SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS };
    prog[3] = SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: SECCOMP_DATA_NR_OFFSET };
    prog[4] = SockFilter { code: BPF_JMP_JGE_K, jt: 0, jf: 1, k: X32_SYSCALL_BIT };
    prog[5] = SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS };

    let mut idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= idx <= OPTB_BLOCKED_SYSCALL_COUNT,
            prog@[0].code == BPF_LD_W_ABS && prog@[0].k == SECCOMP_DATA_ARCH_OFFSET,
            prog@[1].code == BPF_JMP_JEQ_K && prog@[1].jt == 1u8 && prog@[1].jf == 0u8 && prog@[1].k == AUDIT_ARCH_X86_64,
            prog@[2].code == BPF_RET_K && prog@[2].k == SECCOMP_RET_KILL_PROCESS,
            prog@[3].code == BPF_LD_W_ABS && prog@[3].k == SECCOMP_DATA_NR_OFFSET,
            prog@[4].code == BPF_JMP_JGE_K && prog@[4].jt == 0u8 && prog@[4].jf == 1u8 && prog@[4].k == X32_SYSCALL_BIT,
            prog@[5].code == BPF_RET_K && prog@[5].k == SECCOMP_RET_KILL_PROCESS,
            forall|k: int| 0 <= k < idx as int ==>
                prog@[6 + k].code == BPF_JMP_JEQ_K
                    && prog@[6 + k].k == OPTB_BLOCKED_SYSCALLS@[k]
                    && (6 + k + 1 + (prog@[6 + k].jt as int)) == (OPTB_DENYLIST_PROG_LEN as int - 1)
                    && prog@[6 + k].jf == 0u8,
        decreases OPTB_BLOCKED_SYSCALL_COUNT - idx,
    ))]
    while idx < OPTB_BLOCKED_SYSCALL_COUNT {
        let jt = (OPTB_BLOCKED_SYSCALL_COUNT - idx) as u8;
        prog[6 + idx] = SockFilter {
            code: BPF_JMP_JEQ_K,
            jt,
            jf: 0,
            k: OPTB_BLOCKED_SYSCALLS[idx],
        };
        idx = idx + 1;
    }
    prog[OPTB_DENYLIST_PROG_LEN - 2] =
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_ALLOW };
    prog[OPTB_DENYLIST_PROG_LEN - 1] =
        SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_ERRNO_EPERM };

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|pc: int| 0 <= pc < OPTB_DENYLIST_PROG_LEN as int
            implies spec_insn_in_bounds(prog@[pc], pc, OPTB_DENYLIST_PROG_LEN as int) by {
            if 6 <= pc && pc < 6 + OPTB_BLOCKED_SYSCALL_COUNT as int {
                let k = pc - 6;
                assert(prog@[6 + k].code == BPF_JMP_JEQ_K);
            }
        }
    }
    prog
}

/// Build the wire-encoded 552-byte Option B sandbox denylist cBPF filter for `bwrap --seccomp 0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_sandbox_denylist_seccomp_cbpf_bytes() -> [u8; OPTB_DENYLIST_BYTES_LEN] {
    let prog = build_sandbox_denylist_seccomp_cbpf();
    let mut out = [0u8; OPTB_DENYLIST_BYTES_LEN];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= OPTB_DENYLIST_PROG_LEN,
        decreases OPTB_DENYLIST_PROG_LEN - i,
    ))]
    while i < OPTB_DENYLIST_PROG_LEN {
        let enc = encode_sock_filter(prog[i]);
        let off = i * 8;
        out[off] = enc[0];
        out[off + 1] = enc[1];
        out[off + 2] = enc[2];
        out[off + 3] = enc[3];
        out[off + 4] = enc[4];
        out[off + 5] = enc[5];
        out[off + 6] = enc[6];
        out[off + 7] = enc[7];
        i = i + 1;
    }
    out
}
