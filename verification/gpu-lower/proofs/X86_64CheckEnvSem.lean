/-
  X86_64CheckEnvSem.lean — Verified x86_64 Boot/ISA Eligibility Guard (`check_env`)

  Pure Lean 4.35 standalone formalization turning trusted x86_64 ISA / XCR0 boot glue
  into a machine-code-verified precondition (`InstallOK`):

  1. Hardware & x86_64 operational semantics (`CpuHwEnv`, `CheckEnvState`, `decodeProgram`,
     `stepInst`, `execCheckEnvBytes`):
     - Models `cpuid` (leaf 0 `maxBasicLeaf`, leaf 1 `ECX` `OSXSAVE` bit 27 / `AVX` bit 28,
       leaf 7 subleaf 0 `EBX` `BMI1` bit 3 / `AVX2` bit 5 / `BMI2` bit 8 / `AVX512F` bit 16 /
       `AVX512BW` bit 30), explicitly clobbering `rax, rbx, rcx, rdx` on every `cpuid`!
     - Models `xgetbv` (`XCR0` bits 1..2 for YMM = `0x6`, bits 1..2 + 5..7 for ZMM/opmask = `0xe6`),
       explicitly trapping (`none`, modeling `#UD`) if `xgetbv` is ever executed when
       `CPUID.1:ECX.OSXSAVE[27] == 0`!
     - Models System V AMD64 stack push/pop (`pushq %rbx`, `popq %rbx`, `retq`) and tracks
       all 6 callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) plus `rsp` and `retPc`.

  2. Two exact LLVM 21.1.8-verified standalone PIC x86_64 kernels:
     - `nobleCheckIsaProfileMaskBytes` (160 B): pure 4-arg bitmask checker
       `check_isa_profile_mask(req_mask, leaf1_ecx, leaf7_ebx, xcr0) -> {0, 1}`.
     - `nobleCheckEnvBytes` (225 B): live Ring-3/Ring-0 runnable PIC kernel
       `noble_check_env_x86(req_mask) -> {0, 1}` using real `cpuid` (`0f a2`) and
       OSXSAVE-guarded `xgetbv` (`0f 01 d0`), preserving `rbx` across `cpuid` via
       `pushq %rbx ... popq %rbx`.

  3. Core Exported Theorems (strictly pure Lean axioms ⊆ `["propext", "Classical.choice", "Quot.sound"]`,
     0 `sorryAx`, 0 `bv_decide` / native axioms):
     - `check_isa_profile_mask_sound`
     - `noble_check_env_exec_sound`
     - `check_env_baseline_sound`
     - `check_env_avx2_sound`
     - `check_env_avx512_sound`
     - `check_env_fail_closed_when_xcr0_disabled`
     - `check_env_xgetbv_never_without_osxsave`
     - `check_env_unknown_bits_fail_closed`
     - `check_env_establishes_InstallOK`
     - `check_env_install_ok_iff`
     - Negative controls: `neg_buggy_no_xcr0_check_refuted`, `neg_buggy_rbx_clobber_refuted`,
       `neg_buggy_unguarded_xgetbv_ud_refuted`.
-/

namespace X86_64CheckEnvSem

/-! ============================================================================
    SECTION 1: ISA Profiles, Capability Bitmasks & Hardware Specification
    ============================================================================ -/

/-- Canonical 9-bit capability request masks accepted by `noble_check_env_x86` and
`noble_check_isa_profile_mask_x86`. Any bit `>= 9` fails closed (returns `0`). -/
def REQ_OSXSAVE  : BitVec 64 := 0x001#64  -- leaf 1 ECX bit 27
def REQ_AVX      : BitVec 64 := 0x002#64  -- leaf 1 ECX bit 28
def REQ_AVX2     : BitVec 64 := 0x004#64  -- leaf 7 subleaf 0 EBX bit 5
def REQ_BMI1     : BitVec 64 := 0x008#64  -- leaf 7 subleaf 0 EBX bit 3
def REQ_BMI2     : BitVec 64 := 0x010#64  -- leaf 7 subleaf 0 EBX bit 8
def REQ_AVX512F  : BitVec 64 := 0x020#64  -- leaf 7 subleaf 0 EBX bit 16
def REQ_AVX512BW : BitVec 64 := 0x040#64  -- leaf 7 subleaf 0 EBX bit 30
def REQ_XCR0_YMM : BitVec 64 := 0x080#64  -- (XCR0 & 0x06) == 0x06 (XMM + YMM)
def REQ_XCR0_ZMM : BitVec 64 := 0x100#64  -- (XCR0 & 0xe6) == 0xe6 (XMM + YMM + opmask + ZMM)

/-- Profile masks matching Noble PCC target profiles (`baseline_x86_64`, `avx2_ymm_xcr0`,
`avx512_zmm_xcr0`). -/
def PROFILE_BASELINE : BitVec 64 := 0x000#64
def PROFILE_AVX2     : BitVec 64 := 0x087#64  -- OSXSAVE | AVX | AVX2 | XCR0_YMM
def PROFILE_AVX512   : BitVec 64 := 0x1ff#64  -- OSXSAVE | AVX | AVX2 | BMI1 | BMI2 | AVX512F | AVX512BW | XCR0_YMM | XCR0_ZMM

/-- Target ISA profiles used by `noble-pcc` / NSSA-1.6 verified late-binding (`InstallOK`). -/
inductive IsaProfile where
  | baseline_x86_64
  | avx2_ymm_xcr0
  | avx512_zmm_xcr0
  deriving DecidableEq, Repr

/-- Map each `IsaProfile` to its canonical request bitmask. -/
def isaProfileMask : IsaProfile → BitVec 64
  | .baseline_x86_64 => PROFILE_BASELINE
  | .avx2_ymm_xcr0   => PROFILE_AVX2
  | .avx512_zmm_xcr0 => PROFILE_AVX512

/-- Concrete `CPUID` register result `(eax, ebx, ecx, edx)`. -/
structure CpuIdRegs where
  eax : BitVec 32
  ebx : BitVec 32
  ecx : BitVec 32
  edx : BitVec 32
  deriving DecidableEq, Repr

/-- Hardware ISA environment oracle: `cpuid(leaf, subleaf)` + `XCR0` (lo/hi 32-bit halves). -/
structure CpuHwEnv where
  cpuid  : BitVec 32 → BitVec 32 → CpuIdRegs
  xcr0Lo : BitVec 32
  xcr0Hi : BitVec 32

/-- Extract bit `k` of a 32-bit register as a `Bool`. -/
def bit32 (v : BitVec 32) (k : Nat) : Bool :=
  ((v >>> k) &&& 1#32) == 1#32

/-- Maximum basic CPUID leaf reported by `CPUID(eax=0, ecx=0).eax`. -/
def CpuHwEnv.maxBasicLeaf (hw : CpuHwEnv) : BitVec 32 :=
  (hw.cpuid 0#32 0#32).eax

/-- Effective `CPUID(1,0).ECX` (0 if `maxBasicLeaf < 1`). -/
def CpuHwEnv.leaf1Ecx (hw : CpuHwEnv) : BitVec 32 :=
  if hw.maxBasicLeaf.toNat < 1 then 0#32 else (hw.cpuid 1#32 0#32).ecx

/-- Effective `CPUID(7,0).EBX` (0 if `maxBasicLeaf < 7`). -/
def CpuHwEnv.leaf7Ebx (hw : CpuHwEnv) : BitVec 32 :=
  if hw.maxBasicLeaf.toNat < 7 then 0#32 else (hw.cpuid 7#32 0#32).ebx

/-- Whether `CPUID(1,0).ECX.OSXSAVE[27]` is enabled (required for `xgetbv` not to `#UD`). -/
def CpuHwEnv.hasOsxsave (hw : CpuHwEnv) : Bool :=
  bit32 hw.leaf1Ecx 27

/-- Effective `XCR0[31:0]` observable via `xgetbv(0)` (0 when `OSXSAVE = 0`). -/
def CpuHwEnv.effectiveXcr0Lo (hw : CpuHwEnv) : BitVec 32 :=
  if hw.hasOsxsave then hw.xcr0Lo else 0#32

/-- Pure specification of AVX2 + YMM XCR0 architectural eligibility from `(leaf1Ecx, leaf7Ebx, xcr0)`. -/
def avx2Eligible (leaf1Ecx leaf7Ebx xcr0 : BitVec 32) : Prop :=
  bit32 leaf1Ecx 27 = true ∧
  bit32 leaf1Ecx 28 = true ∧
  bit32 leaf7Ebx 5 = true ∧
  (xcr0 &&& 0x6#32) = 0x6#32

/-- Pure specification of AVX-512 (F + BW + BMI1/2 + AVX2 + ZMM/opmask XCR0) eligibility. -/
def avx512Eligible (leaf1Ecx leaf7Ebx xcr0 : BitVec 32) : Prop :=
  bit32 leaf1Ecx 27 = true ∧
  bit32 leaf1Ecx 28 = true ∧
  bit32 leaf7Ebx 5 = true ∧
  bit32 leaf7Ebx 3 = true ∧
  bit32 leaf7Ebx 8 = true ∧
  bit32 leaf7Ebx 16 = true ∧
  bit32 leaf7Ebx 30 = true ∧
  (xcr0 &&& 0xe6#32) = 0xe6#32

/-- Hardware `InstallOK` precondition connecting `check_env` to PCC kernel installation
(`k1_base_scalar`/`k1_fast_bitmask` on baseline, `k1_avx2_lut` on AVX2,
`resp_index_lf_avx512`/`bytes_eq_avx512` on AVX-512). -/
def InstallOK (hw : CpuHwEnv) : IsaProfile → Prop
  | .baseline_x86_64 => True
  | .avx2_ymm_xcr0   =>
      hw.maxBasicLeaf.toNat ≥ 7 ∧
      avx2Eligible hw.leaf1Ecx hw.leaf7Ebx hw.xcr0Lo
  | .avx512_zmm_xcr0 =>
      hw.maxBasicLeaf.toNat ≥ 7 ∧
      avx512Eligible hw.leaf1Ecx hw.leaf7Ebx hw.xcr0Lo

/-- Pure 9-bit availability mask derived from `(leaf1Ecx, leaf7Ebx, xcr0)`. -/
def availMask32 (leaf1Ecx leaf7Ebx xcr0 : BitVec 32) : BitVec 32 :=
  let b0 := (leaf1Ecx >>> 27) &&& 1#32
  let b1 := ((leaf1Ecx >>> 28) &&& 1#32) <<< 1
  let b2 := ((leaf7Ebx >>> 5) &&& 1#32) <<< 2
  let b3 := ((leaf7Ebx >>> 3) &&& 1#32) <<< 3
  let b4 := ((leaf7Ebx >>> 8) &&& 1#32) <<< 4
  let b5 := ((leaf7Ebx >>> 16) &&& 1#32) <<< 5
  let b6 := ((leaf7Ebx >>> 30) &&& 1#32) <<< 6
  let b7 := if (xcr0 &&& 0x6#32) == 0x6#32 then 0x80#32 else 0#32
  let b8 := if (xcr0 &&& 0xe6#32) == 0xe6#32 then 0x100#32 else 0#32
  ((((((((0#32 ||| b0) ||| b1) ||| b2) ||| b3) ||| b4) ||| b5) ||| b6) ||| b7) ||| b8

/-- Pure specification of `check_isa_profile_mask(req_mask, leaf1_ecx, leaf7_ebx, xcr0)`. -/
def checkIsaProfileMaskSpec (req : BitVec 64) (leaf1Ecx leaf7Ebx xcr0 : BitVec 32) : BitVec 64 :=
  let avail64 : BitVec 64 := BitVec.zeroExtend 64 (availMask32 leaf1Ecx leaf7Ebx xcr0)
  if (avail64 &&& req) == req then 1#64 else 0#64

/-! ============================================================================
    SECTION 2: Pure x86_64 Instruction Set, Linear Decoder & Operational Semantics
    ============================================================================ -/

/-- Minimal x86_64 register identifiers used by the `check_env` ISA guard subset. -/
inductive Reg32 where
  | eax | ebx | ecx | edx | esi | r8d | r9d | r10d | r11d
  deriving DecidableEq, Repr

/-- Exact x86_64 instruction subset required for `check_isa_profile_mask` and `noble_check_env_x86`. -/
inductive CheckEnvInst where
  | pushRbx
  | popRbx
  | ret
  | cpuid
  | xgetbv
  | mov32 (dst src : Reg32)
  | xor32Self (dst : Reg32)
  | movImm32Eax (imm : BitVec 32)
  | shr32EcxImm8 (imm : Nat)
  | shl32EcxImm8 (imm : Nat)
  | and32EcxImm32 (imm : BitVec 32)
  | or32EaxEcx
  | or32EaxImm32 (imm : BitVec 32)
  | cmp32EcxImm32 (imm : BitVec 32)
  | cmp32R8Imm32 (imm : BitVec 32)
  | test32R9Imm32 (imm : BitVec 32)
  | and64RaxRdi
  | cmp64RaxRdi
  | jbRel8 (rel : Int)
  | jeRel8 (rel : Int)
  | jneRel8 (rel : Int)
  deriving DecidableEq, Repr

/-- Decoded instruction entry storing exact byte offset `pc`, instruction length `len`, and AST. -/
structure DecodedInst where
  pc   : Nat
  len  : Nat
  inst : CheckEnvInst
  deriving DecidableEq, Repr

/-- Read an unsigned little-endian 32-bit immediate from 4 bytes. -/
def readU32LE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.ofNat 32
    (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

/-- Sign-extend an 8-bit immediate byte to `BitVec 32`. -/
def signExt8To32 (b : UInt8) : BitVec 32 :=
  if b.toNat < 128 then BitVec.ofNat 32 b.toNat
  else BitVec.ofNat 32 (b.toNat + 0xFFFFFF00)

/-- Sign-extend an 8-bit relative branch displacement to `Int`. -/
def signExt8ToInt (b : UInt8) : Int :=
  if b.toNat < 128 then Int.ofNat b.toNat else Int.ofNat b.toNat - 256

/-- Byte-exact single-instruction decoder consuming from the head of a byte stream.
Returns `(inst, byteLen, remainingBytes)` or `none` on unrecognized/truncated encoding. -/
def decodeHead (bs : List UInt8) : Option (CheckEnvInst × Nat × List UInt8) :=
  match bs with
  | [] => none
  | b0 :: r0 =>
      match b0.toNat with
      | 0x53 => some (.pushRbx, 1, r0)
      | 0x5b => some (.popRbx, 1, r0)
      | 0xc3 => some (.ret, 1, r0)
      | 0x0f =>
          match r0 with
          | b1 :: r1 =>
              if b1.toNat == 0xa2 then some (.cpuid, 2, r1)
              else if b1.toNat == 0x01 then
                match r1 with
                | b2 :: r2 => if b2.toNat == 0xd0 then some (.xgetbv, 3, r2) else none
                | _ => none
              else none
          | _ => none
      | 0x31 =>
          match r0 with
          | b1 :: r1 =>
              if b1.toNat == 0xc0 then some (.xor32Self .eax, 2, r1)
              else if b1.toNat == 0xc9 then some (.xor32Self .ecx, 2, r1)
              else none
          | _ => none
      | 0x45 =>
          match r0 with
          | b1 :: b2 :: r2 =>
              if b1.toNat == 0x31 then
                if b2.toNat == 0xc9 then some (.xor32Self .r9d, 3, r2)
                else if b2.toNat == 0xd2 then some (.xor32Self .r10d, 3, r2)
                else if b2.toNat == 0xdb then some (.xor32Self .r11d, 3, r2)
                else none
              else none
          | _ => none
      | 0x41 =>
          match r0 with
          | b1 :: b2 :: r2 =>
              if b1.toNat == 0x89 then
                if b2.toNat == 0xc0 then some (.mov32 .r8d .eax, 3, r2)
                else if b2.toNat == 0xc9 then some (.mov32 .r9d .ecx, 3, r2)
                else if b2.toNat == 0xda then some (.mov32 .r10d .ebx, 3, r2)
                else if b2.toNat == 0xc3 then some (.mov32 .r11d .eax, 3, r2)
                else if b2.toNat == 0xf1 then some (.mov32 .r9d .esi, 3, r2)
                else if b2.toNat == 0xd2 then some (.mov32 .r10d .edx, 3, r2)
                else if b2.toNat == 0xcb then some (.mov32 .r11d .ecx, 3, r2)
                else none
              else if b1.toNat == 0x83 && b2.toNat == 0xf8 then
                match r2 with
                | imm :: r3 => some (.cmp32R8Imm32 (signExt8To32 imm), 4, r3)
                | _ => none
              else if b1.toNat == 0xf7 && b2.toNat == 0xc1 then
                match r2 with
                | i0 :: i1 :: i2 :: i3 :: r6 => some (.test32R9Imm32 (readU32LE i0 i1 i2 i3), 7, r6)
                | _ => none
              else none
          | _ => none
      | 0x44 =>
          match r0 with
          | b1 :: b2 :: r2 =>
              if b1.toNat == 0x89 then
                if b2.toNat == 0xc9 then some (.mov32 .ecx .r9d, 3, r2)
                else if b2.toNat == 0xd1 then some (.mov32 .ecx .r10d, 3, r2)
                else if b2.toNat == 0xd9 then some (.mov32 .ecx .r11d, 3, r2)
                else none
              else none
          | _ => none
      | 0xb8 =>
          match r0 with
          | i0 :: i1 :: i2 :: i3 :: r4 => some (.movImm32Eax (readU32LE i0 i1 i2 i3), 5, r4)
          | _ => none
      | 0xc1 =>
          match r0 with
          | b1 :: imm :: r2 =>
              if b1.toNat == 0xe9 then some (.shr32EcxImm8 imm.toNat, 3, r2)
              else if b1.toNat == 0xe1 then some (.shl32EcxImm8 imm.toNat, 3, r2)
              else none
          | _ => none
      | 0xd1 =>
          match r0 with
          | b1 :: r1 => if b1.toNat == 0xe1 then some (.shl32EcxImm8 1, 2, r1) else none
          | _ => none
      | 0x83 =>
          match r0 with
          | b1 :: imm :: r2 =>
              if b1.toNat == 0xe1 then some (.and32EcxImm32 (signExt8To32 imm), 3, r2)
              else if b1.toNat == 0xf9 then some (.cmp32EcxImm32 (signExt8To32 imm), 3, r2)
              else none
          | _ => none
      | 0x81 =>
          match r0 with
          | b1 :: i0 :: i1 :: i2 :: i3 :: r5 =>
              if b1.toNat == 0xe1 then some (.and32EcxImm32 (readU32LE i0 i1 i2 i3), 6, r5)
              else if b1.toNat == 0xf9 then some (.cmp32EcxImm32 (readU32LE i0 i1 i2 i3), 6, r5)
              else none
          | _ => none
      | 0x09 =>
          match r0 with
          | b1 :: r1 => if b1.toNat == 0xc8 then some (.or32EaxEcx, 2, r1) else none
          | _ => none
      | 0x0d =>
          match r0 with
          | i0 :: i1 :: i2 :: i3 :: r4 => some (.or32EaxImm32 (readU32LE i0 i1 i2 i3), 5, r4)
          | _ => none
      | 0x48 =>
          match r0 with
          | b1 :: b2 :: r2 =>
              if b1.toNat == 0x21 && b2.toNat == 0xf8 then some (.and64RaxRdi, 3, r2)
              else if b1.toNat == 0x39 && b2.toNat == 0xf8 then some (.cmp64RaxRdi, 3, r2)
              else none
          | _ => none
      | 0x72 =>
          match r0 with
          | rel :: r1 => some (.jbRel8 (signExt8ToInt rel), 2, r1)
          | _ => none
      | 0x74 =>
          match r0 with
          | rel :: r1 => some (.jeRel8 (signExt8ToInt rel), 2, r1)
          | _ => none
      | 0x75 =>
          match r0 with
          | rel :: r1 => some (.jneRel8 (signExt8ToInt rel), 2, r1)
          | _ => none
      | _ => none

/-- Linearly decode an entire byte sequence from offset `pc` into an exact instruction table. -/
def decodeStream : Nat → Nat → List UInt8 → Option (List DecodedInst)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, pc, bs =>
      match decodeHead bs with
      | none => none
      | some (inst, len, rest) =>
          match decodeStream fuel (pc + len) rest with
          | none => none
          | some tail => some ({ pc := pc, len := len, inst := inst } :: tail)

/-- Decode a complete standalone x86_64 kernel byte list starting at offset 0. -/
def decodeProgram (bytes : List UInt8) : Option (List DecodedInst) :=
  decodeStream bytes.length 0 bytes

/-- Look up the decoded instruction at byte offset `pc`. -/
def lookupInst (prog : List DecodedInst) (pc : Nat) : Option (CheckEnvInst × Nat) :=
  match prog with
  | [] => none
  | d :: rest => if d.pc == pc then some (d.inst, d.len) else lookupInst rest pc

/-- Full System V AMD64 machine state for executing `check_env` kernels. -/
structure CheckEnvState where
  pc       : Nat
  halted   : Bool
  retPc    : BitVec 64
  rax      : BitVec 64
  rbx      : BitVec 64
  rcx      : BitVec 64
  rdx      : BitVec 64
  rsi      : BitVec 64
  rdi      : BitVec 64
  rbp      : BitVec 64
  rsp      : BitVec 64
  r8       : BitVec 64
  r9       : BitVec 64
  r10      : BitVec 64
  r11      : BitVec 64
  r12      : BitVec 64
  r13      : BitVec 64
  r14      : BitVec 64
  r15      : BitVec 64
  zf       : Bool
  cf       : Bool
  stackMem : BitVec 64 → BitVec 64
  executedXgetbv : Bool

/-- Initial System V AMD64 entry state at `pc = 0` with caller return address stored at `[rsp0]`. -/
def initCheckEnvState
    (rdi rsi rdx rcx rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStackMem : BitVec 64 → BitVec 64) : CheckEnvState where
  pc := 0
  halted := false
  retPc := 0#64
  rax := 0#64
  rbx := rbx0
  rcx := rcx
  rdx := rdx
  rsi := rsi
  rdi := rdi
  rbp := rbp0
  rsp := rsp0
  r8 := 0#64
  r9 := 0#64
  r10 := 0#64
  r11 := 0#64
  r12 := r12_0
  r13 := r13_0
  r14 := r14_0
  r15 := r15_0
  zf := false
  cf := false
  stackMem := fun a => if a == rsp0 then retAddr else baseStackMem a
  executedXgetbv := false

/-- Read lower 32 bits of a register. -/
def readReg32 (s : CheckEnvState) : Reg32 → BitVec 32
  | .eax  => BitVec.truncate 32 s.rax
  | .ebx  => BitVec.truncate 32 s.rbx
  | .ecx  => BitVec.truncate 32 s.rcx
  | .edx  => BitVec.truncate 32 s.rdx
  | .esi  => BitVec.truncate 32 s.rsi
  | .r8d  => BitVec.truncate 32 s.r8
  | .r9d  => BitVec.truncate 32 s.r9
  | .r10d => BitVec.truncate 32 s.r10
  | .r11d => BitVec.truncate 32 s.r11

/-- Write a 32-bit value to a GPR, zero-extending to 64 bits per x86_64 architecture. -/
def writeReg32 (s : CheckEnvState) (r : Reg32) (v : BitVec 32) : CheckEnvState :=
  let v64 := BitVec.zeroExtend 64 v
  match r with
  | .eax  => { s with rax := v64 }
  | .ebx  => { s with rbx := v64 }
  | .ecx  => { s with rcx := v64 }
  | .edx  => { s with rdx := v64 }
  | .esi  => { s with rsi := v64 }
  | .r8d  => { s with r8  := v64 }
  | .r9d  => { s with r9  := v64 }
  | .r10d => { s with r10 := v64 }
  | .r11d => { s with r11 := v64 }

/-- Compute relative branch target `nextPc + rel`, failing closed if negative. -/
def branchTarget (nextPc : Nat) (rel : Int) : Option Nat :=
  let t : Int := Int.ofNat nextPc + rel
  if t < 0 then none else some t.toNat

/-- Single-instruction architectural semantics over `CpuHwEnv`.
- `cpuid` overwrites `rax, rbx, rcx, rdx` with zero-extended 32-bit results from `hw.cpuid`.
- `xgetbv` returns `none` (architectural `#UD` fault!) unless `rcx[31:0] == 0` AND `hw.hasOsxsave = true`.
- `pushRbx` decrements `rsp` by 8 and stores `rbx` at `[rsp - 8]`.
- `popRbx` loads `rbx` from `[rsp]` and increments `rsp` by 8.
- `ret` loads `retPc` from `[rsp]`, increments `rsp` by 8, and halts cleanly. -/
def stepInst (hw : CpuHwEnv) (s : CheckEnvState) (inst : CheckEnvInst) (len : Nat) :
    Option CheckEnvState :=
  let nextPc := s.pc + len
  match inst with
  | .pushRbx =>
      let newRsp := s.rsp - 8#64
      some { s with
        pc := nextPc,
        rsp := newRsp,
        stackMem := fun a => if a == newRsp then s.rbx else s.stackMem a }
  | .popRbx =>
      let popped := s.stackMem s.rsp
      some { s with
        pc := nextPc,
        rbx := popped,
        rsp := s.rsp + 8#64 }
  | .ret =>
      let target := s.stackMem s.rsp
      some { s with
        pc := nextPc,
        halted := true,
        retPc := target,
        rsp := s.rsp + 8#64 }
  | .cpuid =>
      let res := hw.cpuid (BitVec.truncate 32 s.rax) (BitVec.truncate 32 s.rcx)
      some { s with
        pc := nextPc,
        rax := BitVec.zeroExtend 64 res.eax,
        rbx := BitVec.zeroExtend 64 res.ebx,
        rcx := BitVec.zeroExtend 64 res.ecx,
        rdx := BitVec.zeroExtend 64 res.edx }
  | .xgetbv =>
      if BitVec.truncate 32 s.rcx == 0#32 && hw.hasOsxsave then
        some { s with
          pc := nextPc,
          rax := BitVec.zeroExtend 64 hw.xcr0Lo,
          rdx := BitVec.zeroExtend 64 hw.xcr0Hi,
          executedXgetbv := true }
      else
        none
  | .mov32 dst src =>
      some { writeReg32 s dst (readReg32 s src) with pc := nextPc }
  | .xor32Self dst =>
      some { writeReg32 s dst 0#32 with pc := nextPc, zf := true, cf := false }
  | .movImm32Eax imm =>
      some { s with pc := nextPc, rax := BitVec.zeroExtend 64 imm }
  | .shr32EcxImm8 imm =>
      let v := BitVec.truncate 32 s.rcx >>> (imm % 32)
      some { s with pc := nextPc, rcx := BitVec.zeroExtend 64 v, zf := (v == 0#32) }
  | .shl32EcxImm8 imm =>
      let v := BitVec.truncate 32 s.rcx <<< (imm % 32)
      some { s with pc := nextPc, rcx := BitVec.zeroExtend 64 v, zf := (v == 0#32) }
  | .and32EcxImm32 imm =>
      let v := BitVec.truncate 32 s.rcx &&& imm
      some { s with pc := nextPc, rcx := BitVec.zeroExtend 64 v, zf := (v == 0#32), cf := false }
  | .or32EaxEcx =>
      let v := BitVec.truncate 32 s.rax ||| BitVec.truncate 32 s.rcx
      some { s with pc := nextPc, rax := BitVec.zeroExtend 64 v, zf := (v == 0#32), cf := false }
  | .or32EaxImm32 imm =>
      let v := BitVec.truncate 32 s.rax ||| imm
      some { s with pc := nextPc, rax := BitVec.zeroExtend 64 v, zf := (v == 0#32), cf := false }
  | .cmp32EcxImm32 imm =>
      let lhs := BitVec.truncate 32 s.rcx
      some { s with pc := nextPc, zf := (lhs == imm), cf := (lhs.toNat < imm.toNat) }
  | .cmp32R8Imm32 imm =>
      let lhs := BitVec.truncate 32 s.r8
      some { s with pc := nextPc, zf := (lhs == imm), cf := (lhs.toNat < imm.toNat) }
  | .test32R9Imm32 imm =>
      let v := BitVec.truncate 32 s.r9 &&& imm
      some { s with pc := nextPc, zf := (v == 0#32), cf := false }
  | .and64RaxRdi =>
      let v := s.rax &&& s.rdi
      some { s with pc := nextPc, rax := v, zf := (v == 0#64), cf := false }
  | .cmp64RaxRdi =>
      some { s with pc := nextPc, zf := (s.rax == s.rdi), cf := (s.rax.toNat < s.rdi.toNat) }
  | .jbRel8 rel =>
      if s.cf then
        match branchTarget nextPc rel with
        | some t => some { s with pc := t }
        | none => none
      else some { s with pc := nextPc }
  | .jeRel8 rel =>
      if s.zf then
        match branchTarget nextPc rel with
        | some t => some { s with pc := t }
        | none => none
      else some { s with pc := nextPc }
  | .jneRel8 rel =>
      if !s.zf then
        match branchTarget nextPc rel with
        | some t => some { s with pc := t }
        | none => none
      else some { s with pc := nextPc }

/-- Single step over a decoded instruction table. -/
def stepProg (prog : List DecodedInst) (hw : CpuHwEnv) (s : CheckEnvState) :
    Option CheckEnvState :=
  if s.halted then some s
  else
    match lookupInst prog s.pc with
    | none => none
    | some (inst, len) => stepInst hw s inst len

/-- Fuel-bounded execution over a decoded instruction table. -/
def execProg (prog : List DecodedInst) (hw : CpuHwEnv) :
    Nat → CheckEnvState → Option CheckEnvState
  | 0, s => if s.halted then some s else none
  | fuel + 1, s =>
      if s.halted then some s
      else
        match stepProg prog hw s with
        | none => none
        | some s' => execProg prog hw fuel s'

/-- Top-level byte-level executor: decodes raw x86_64 machine bytes and runs `execProg`. -/
def execCheckEnvBytes (bytes : List UInt8) (hw : CpuHwEnv) (fuel : Nat) (s : CheckEnvState) :
    Option CheckEnvState :=
  match decodeProgram bytes with
  | none => none
  | some prog => execProg prog hw fuel s

/-- System V AMD64 callee-saved register + stack + return-address preservation predicate. -/
def sysvCalleeSavedPreserved (init post : CheckEnvState) (retAddr : BitVec 64) : Prop :=
  post.halted = true ∧
  post.rbx = init.rbx ∧
  post.rbp = init.rbp ∧
  post.r12 = init.r12 ∧
  post.r13 = init.r13 ∧
  post.r14 = init.r14 ∧
  post.r15 = init.r15 ∧
  post.rsp = init.rsp + 8#64 ∧
  post.retPc = retAddr

/-! ============================================================================
    SECTION 3: Exact LLVM 21.1.8-Verified Machine Bytes (Factored Chunks)
    ============================================================================ -/

/-- Shared 54-byte chunk A: `xorl %eax, %eax` + extract OSXSAVE, AVX, AVX2, BMI1 bits. -/
def sharedMaskChunkA : List UInt8 := [
  0x31, 0xc0,
  0x44, 0x89, 0xc9,  0xc1, 0xe9, 0x1b,  0x83, 0xe1, 0x01,  0x09, 0xc8,
  0x44, 0x89, 0xc9,  0xc1, 0xe9, 0x1c,  0x83, 0xe1, 0x01,  0xd1, 0xe1,  0x09, 0xc8,
  0x44, 0x89, 0xd1,  0xc1, 0xe9, 0x05,  0x83, 0xe1, 0x01,  0xc1, 0xe1, 0x02,  0x09, 0xc8,
  0x44, 0x89, 0xd1,  0xc1, 0xe9, 0x03,  0x83, 0xe1, 0x01,  0xc1, 0xe1, 0x03,  0x09, 0xc8
]

/-- Shared 42-byte chunk B: extract BMI2, AVX512F, AVX512BW bits. -/
def sharedMaskChunkB : List UInt8 := [
  0x44, 0x89, 0xd1,  0xc1, 0xe9, 0x08,  0x83, 0xe1, 0x01,  0xc1, 0xe1, 0x04,  0x09, 0xc8,
  0x44, 0x89, 0xd1,  0xc1, 0xe9, 0x10,  0x83, 0xe1, 0x01,  0xc1, 0xe1, 0x05,  0x09, 0xc8,
  0x44, 0x89, 0xd1,  0xc1, 0xe9, 0x1e,  0x83, 0xe1, 0x01,  0xc1, 0xe1, 0x06,  0x09, 0xc8
]

/-- Shared 38-byte chunk C: check `XCR0_YMM (0x06)` and `XCR0_ZMM (0xe6)`. -/
def sharedMaskChunkC : List UInt8 := [
  0x44, 0x89, 0xd9,  0x83, 0xe1, 0x06,  0x83, 0xf9, 0x06,  0x75, 0x05,  0x0d, 0x80, 0x00, 0x00, 0x00,
  0x44, 0x89, 0xd9,  0x81, 0xe1, 0xe6, 0x00, 0x00, 0x00,  0x81, 0xf9, 0xe6, 0x00, 0x00, 0x00,
  0x75, 0x05,  0x0d, 0x00, 0x01, 0x00, 0x00
]

/-- 9-byte prologue for `noble_check_isa_profile_mask_x86`. -/
def maskPrologueBytes : List UInt8 := [
  0x41, 0x89, 0xf1,  -- movl %esi, %r9d
  0x41, 0x89, 0xd2,  -- movl %edx, %r10d
  0x41, 0x89, 0xcb   -- movl %ecx, %r11d
]

/-- 17-byte epilogue for `noble_check_isa_profile_mask_x86`. -/
def maskEpilogueBytes : List UInt8 := [
  0x48, 0x21, 0xf8,              -- andq %rdi, %rax
  0x48, 0x39, 0xf8,              -- cmpq %rdi, %rax
  0x74, 0x03,                    -- je +3
  0x31, 0xc0,                    -- xorl %eax, %eax
  0xc3,                          -- retq
  0xb8, 0x01, 0x00, 0x00, 0x00,  -- movl $1, %eax
  0xc3                           -- retq
]

/-- 37-byte probe part 1 for `noble_check_env_x86`: `pushq %rbx`, `cpuid(0,0)`, `cpuid(1,0)`. -/
def envProbeChunkA : List UInt8 := [
  0x53,
  0x31, 0xc0,  0x31, 0xc9,  0x0f, 0xa2,  0x41, 0x89, 0xc0,
  0x45, 0x31, 0xc9,  0x45, 0x31, 0xd2,  0x45, 0x31, 0xdb,
  0x41, 0x83, 0xf8, 0x01,  0x72, 0x2f,
  0xb8, 0x01, 0x00, 0x00, 0x00,  0x31, 0xc9,  0x0f, 0xa2,  0x41, 0x89, 0xc9
]

/-- 35-byte probe part 2 for `noble_check_env_x86`: guarded `cpuid(7,0)` + OSXSAVE-guarded `xgetbv(0)`. -/
def envProbeChunkB : List UInt8 := [
  0x41, 0x83, 0xf8, 0x07,  0x72, 0x0c,
  0xb8, 0x07, 0x00, 0x00, 0x00,  0x31, 0xc9,  0x0f, 0xa2,  0x41, 0x89, 0xda,
  0x41, 0xf7, 0xc1, 0x00, 0x00, 0x00, 0x08,  0x74, 0x08,
  0x31, 0xc9,  0x0f, 0x01, 0xd0,  0x41, 0x89, 0xc3
]

/-- 19-byte epilogue for `noble_check_env_x86` (`popq %rbx; retq` on both paths). -/
def envEpilogueBytes : List UInt8 := [
  0x48, 0x21, 0xf8,
  0x48, 0x39, 0xf8,
  0x74, 0x04,
  0x31, 0xc0,
  0x5b,
  0xc3,
  0xb8, 0x01, 0x00, 0x00, 0x00,
  0x5b,
  0xc3
]

/-- Exact 160-byte PIC x86_64 machine code for `noble_check_isa_profile_mask_x86`. -/
def nobleCheckIsaProfileMaskBytes : List UInt8 :=
  maskPrologueBytes ++ (sharedMaskChunkA ++ (sharedMaskChunkB ++ (sharedMaskChunkC ++ maskEpilogueBytes)))

/-- Exact 225-byte live Ring-3/Ring-0 runnable PIC x86_64 machine code for `noble_check_env_x86`. -/
def nobleCheckEnvBytes : List UInt8 :=
  envProbeChunkA ++ (envProbeChunkB ++ (sharedMaskChunkA ++ (sharedMaskChunkB ++ (sharedMaskChunkC ++ envEpilogueBytes))))

private theorem len_maskPrologue : maskPrologueBytes.length = 9 := by decide
private theorem len_sharedMaskA : sharedMaskChunkA.length = 54 := by decide
private theorem len_sharedMaskB : sharedMaskChunkB.length = 42 := by decide
private theorem len_sharedMaskC : sharedMaskChunkC.length = 38 := by decide
private theorem len_maskEpilogue : maskEpilogueBytes.length = 17 := by decide
private theorem len_envProbeA : envProbeChunkA.length = 37 := by decide
private theorem len_envProbeB : envProbeChunkB.length = 35 := by decide
private theorem len_envEpilogue : envEpilogueBytes.length = 19 := by decide

theorem nobleCheckIsaProfileMaskBytes_length : nobleCheckIsaProfileMaskBytes.length = 160 := by
  unfold nobleCheckIsaProfileMaskBytes
  simp only [List.length_append, len_maskPrologue, len_sharedMaskA, len_sharedMaskB,
    len_sharedMaskC, len_maskEpilogue]

theorem nobleCheckEnvBytes_length : nobleCheckEnvBytes.length = 225 := by
  unfold nobleCheckEnvBytes
  simp only [List.length_append, len_envProbeA, len_envProbeB, len_sharedMaskA,
    len_sharedMaskB, len_sharedMaskC, len_envEpilogue]

/-! ============================================================================
    SECTION 4: Compositional Chunk Decoding (Zero Timeout, Tiny 8 MB Stack!)
    ============================================================================ -/

private theorem decodeHead_append {bs rest tail : List UInt8} {inst : CheckEnvInst} {len : Nat}
    (h : decodeHead bs = some (inst, len, rest)) :
    decodeHead (bs ++ tail) = some (inst, len, rest ++ tail) := by
  cases bs with
  | nil => cases h
  | cons b0 r0 =>
      simp only [List.cons_append, decodeHead] at h ⊢
      repeat' (first
        | rfl
        | cases h
        | (injection h with h1; injection h1 with hi h2; injection h2 with hl hr;
           subst hi; subst hl; subst hr; simp_all)
        | (split at h; all_goals try simp only [List.cons_append] at h ⊢))
      all_goals simp_all

private theorem decodeHead_len_eq {bs rest : List UInt8} {inst : CheckEnvInst} {len : Nat}
    (h : decodeHead bs = some (inst, len, rest)) :
    bs.length = len + rest.length := by
  cases bs with
  | nil => cases h
  | cons b0 r0 =>
      simp only [decodeHead] at h
      repeat (first
        | (injection h with h1; injection h1 with _ h2; injection h2 with hl hr; subst hl; subst hr; simp; omega)
        | cases h
        | split at h)

private theorem decodeStream_fuel_mono {f1 f2 pc : Nat} {bs : List UInt8} {d : List DecodedInst}
    (h : decodeStream f1 pc bs = some d) (hle : f1 ≤ f2) :
    decodeStream f2 pc bs = some d := by
  induction f1 generalizing f2 pc bs d with
  | zero =>
      cases bs with
      | nil => simp [decodeStream] at h ⊢; exact h
      | cons _ _ => simp [decodeStream] at h
  | succ k ih =>
      cases f2 with
      | zero => omega
      | succ m =>
          cases bs with
          | nil => simp [decodeStream] at h ⊢; exact h
          | cons b rest =>
              unfold decodeStream at h ⊢
              split at h
              · cases h
              · rename_i inst len rem _
                split at h
                · cases h
                · rename_i tail ht
                  rw [ih ht (by omega)]
                  exact h

/-- Compositional chunk-decoding theorem: if `c1` decodes to `d1` and `c2` decodes to `d2`,
then `c1 ++ c2` decodes cleanly to `d1 ++ d2`! -/
private theorem decodeStream_append_chunk {f1 f2 pc : Nat} {c1 c2 : List UInt8} {d1 d2 : List DecodedInst}
    (h1 : decodeStream f1 pc c1 = some d1)
    (h2 : decodeStream f2 (pc + c1.length) c2 = some d2) :
    decodeStream (f1 + f2) pc (c1 ++ c2) = some (d1 ++ d2) := by
  induction f1 generalizing pc c1 d1 with
  | zero =>
      cases c1 with
      | nil =>
          simp only [List.length_nil, Nat.add_zero, Nat.zero_add, List.nil_append] at h1 h2 ⊢
          simp only [decodeStream, Option.some.injEq] at h1
          subst h1
          exact h2
      | cons _ _ => simp [decodeStream] at h1
  | succ k ih =>
      cases c1 with
      | nil =>
          simp only [List.length_nil, Nat.add_zero, List.nil_append] at h1 h2 ⊢
          simp only [decodeStream, Option.some.injEq] at h1
          subst h1
          exact decodeStream_fuel_mono h2 (by omega)
      | cons b rest =>
          unfold decodeStream at h1
          split at h1
          · cases h1
          · rename_i inst len rem hh
            split at h1
            · cases h1
            · rename_i tail ht
              injection h1 with hd1; subst hd1
              have hlen : (b :: rest).length = len + rem.length := decodeHead_len_eq hh
              have hhApp : decodeHead ((b :: rest) ++ c2) = some (inst, len, rem ++ c2) :=
                decodeHead_append hh
              have hpcEq : pc + (b :: rest).length = (pc + len) + rem.length := by omega
              rw [hpcEq] at h2
              have hrec := ih ht h2
              rw [Nat.succ_add]
              simp only [List.cons_append] at hhApp ⊢
              unfold decodeStream
              rw [hhApp]
              dsimp only
              rw [hrec]

/-- Decoded chunks for `nobleCheckIsaProfileMaskBytes` and `nobleCheckEnvBytes`. -/
def maskProgPro : List DecodedInst := [
  ⟨0x00, 3, .mov32 .r9d .esi⟩,
  ⟨0x03, 3, .mov32 .r10d .edx⟩,
  ⟨0x06, 3, .mov32 .r11d .ecx⟩
]

def sharedMaskProgA (base : Nat) : List DecodedInst := [
  ⟨base + 0x00, 2, .xor32Self .eax⟩,
  ⟨base + 0x02, 3, .mov32 .ecx .r9d⟩,
  ⟨base + 0x05, 3, .shr32EcxImm8 27⟩,
  ⟨base + 0x08, 3, .and32EcxImm32 1#32⟩,
  ⟨base + 0x0b, 2, .or32EaxEcx⟩,
  ⟨base + 0x0d, 3, .mov32 .ecx .r9d⟩,
  ⟨base + 0x10, 3, .shr32EcxImm8 28⟩,
  ⟨base + 0x13, 3, .and32EcxImm32 1#32⟩,
  ⟨base + 0x16, 2, .shl32EcxImm8 1⟩,
  ⟨base + 0x18, 2, .or32EaxEcx⟩,
  ⟨base + 0x1a, 3, .mov32 .ecx .r10d⟩,
  ⟨base + 0x1d, 3, .shr32EcxImm8 5⟩,
  ⟨base + 0x20, 3, .and32EcxImm32 1#32⟩,
  ⟨base + 0x23, 3, .shl32EcxImm8 2⟩,
  ⟨base + 0x26, 2, .or32EaxEcx⟩,
  ⟨base + 0x28, 3, .mov32 .ecx .r10d⟩,
  ⟨base + 0x2b, 3, .shr32EcxImm8 3⟩,
  ⟨base + 0x2e, 3, .and32EcxImm32 1#32⟩,
  ⟨base + 0x31, 3, .shl32EcxImm8 3⟩,
  ⟨base + 0x34, 2, .or32EaxEcx⟩
]

def sharedMaskProgB (base : Nat) : List DecodedInst := [
  ⟨base + 0x00, 3, .mov32 .ecx .r10d⟩,
  ⟨base + 0x03, 3, .shr32EcxImm8 8⟩,
  ⟨base + 0x06, 3, .and32EcxImm32 1#32⟩,
  ⟨base + 0x09, 3, .shl32EcxImm8 4⟩,
  ⟨base + 0x0c, 2, .or32EaxEcx⟩,
  ⟨base + 0x0e, 3, .mov32 .ecx .r10d⟩,
  ⟨base + 0x11, 3, .shr32EcxImm8 16⟩,
  ⟨base + 0x14, 3, .and32EcxImm32 1#32⟩,
  ⟨base + 0x17, 3, .shl32EcxImm8 5⟩,
  ⟨base + 0x1a, 2, .or32EaxEcx⟩,
  ⟨base + 0x1c, 3, .mov32 .ecx .r10d⟩,
  ⟨base + 0x1f, 3, .shr32EcxImm8 30⟩,
  ⟨base + 0x22, 3, .and32EcxImm32 1#32⟩,
  ⟨base + 0x25, 3, .shl32EcxImm8 6⟩,
  ⟨base + 0x28, 2, .or32EaxEcx⟩
]

def sharedMaskProgC (base : Nat) : List DecodedInst := [
  ⟨base + 0x00, 3, .mov32 .ecx .r11d⟩,
  ⟨base + 0x03, 3, .and32EcxImm32 0x6#32⟩,
  ⟨base + 0x06, 3, .cmp32EcxImm32 0x6#32⟩,
  ⟨base + 0x09, 2, .jneRel8 5⟩,
  ⟨base + 0x0b, 5, .or32EaxImm32 0x80#32⟩,
  ⟨base + 0x10, 3, .mov32 .ecx .r11d⟩,
  ⟨base + 0x13, 6, .and32EcxImm32 0xe6#32⟩,
  ⟨base + 0x19, 6, .cmp32EcxImm32 0xe6#32⟩,
  ⟨base + 0x1f, 2, .jneRel8 5⟩,
  ⟨base + 0x21, 5, .or32EaxImm32 0x100#32⟩
]

def maskProgEpi : List DecodedInst := [
  ⟨0x8f, 3, .and64RaxRdi⟩,
  ⟨0x92, 3, .cmp64RaxRdi⟩,
  ⟨0x95, 2, .jeRel8 3⟩,
  ⟨0x97, 2, .xor32Self .eax⟩,
  ⟨0x99, 1, .ret⟩,
  ⟨0x9a, 5, .movImm32Eax 1#32⟩,
  ⟨0x9f, 1, .ret⟩
]

def envProgProbeA : List DecodedInst := [
  ⟨0x00, 1, .pushRbx⟩,
  ⟨0x01, 2, .xor32Self .eax⟩,
  ⟨0x03, 2, .xor32Self .ecx⟩,
  ⟨0x05, 2, .cpuid⟩,
  ⟨0x07, 3, .mov32 .r8d .eax⟩,
  ⟨0x0a, 3, .xor32Self .r9d⟩,
  ⟨0x0d, 3, .xor32Self .r10d⟩,
  ⟨0x10, 3, .xor32Self .r11d⟩,
  ⟨0x13, 4, .cmp32R8Imm32 1#32⟩,
  ⟨0x17, 2, .jbRel8 0x2f⟩,
  ⟨0x19, 5, .movImm32Eax 1#32⟩,
  ⟨0x1e, 2, .xor32Self .ecx⟩,
  ⟨0x20, 2, .cpuid⟩,
  ⟨0x22, 3, .mov32 .r9d .ecx⟩
]

def envProgProbeB : List DecodedInst := [
  ⟨0x25, 4, .cmp32R8Imm32 7#32⟩,
  ⟨0x29, 2, .jbRel8 0x0c⟩,
  ⟨0x2b, 5, .movImm32Eax 7#32⟩,
  ⟨0x30, 2, .xor32Self .ecx⟩,
  ⟨0x32, 2, .cpuid⟩,
  ⟨0x34, 3, .mov32 .r10d .ebx⟩,
  ⟨0x37, 7, .test32R9Imm32 0x08000000#32⟩,
  ⟨0x3e, 2, .jeRel8 0x08⟩,
  ⟨0x40, 2, .xor32Self .ecx⟩,
  ⟨0x42, 3, .xgetbv⟩,
  ⟨0x45, 3, .mov32 .r11d .eax⟩
]

def envProgEpi : List DecodedInst := [
  ⟨0xce, 3, .and64RaxRdi⟩,
  ⟨0xd1, 3, .cmp64RaxRdi⟩,
  ⟨0xd4, 2, .jeRel8 4⟩,
  ⟨0xd6, 2, .xor32Self .eax⟩,
  ⟨0xd8, 1, .popRbx⟩,
  ⟨0xd9, 1, .ret⟩,
  ⟨0xda, 5, .movImm32Eax 1#32⟩,
  ⟨0xdf, 1, .popRbx⟩,
  ⟨0xe0, 1, .ret⟩
]

def maskProg : List DecodedInst :=
  maskProgPro ++ (sharedMaskProgA 0x09 ++ (sharedMaskProgB 0x3f ++ (sharedMaskProgC 0x69 ++ maskProgEpi)))

def envProg : List DecodedInst :=
  envProgProbeA ++ (envProgProbeB ++ (sharedMaskProgA 0x48 ++ (sharedMaskProgB 0x7e ++ (sharedMaskProgC 0xa8 ++ envProgEpi))))

private theorem dec_maskPro_exact : decodeStream 3 0x00 maskPrologueBytes = some maskProgPro := by decide
private theorem dec_maskA_exact : decodeStream 20 0x09 sharedMaskChunkA = some (sharedMaskProgA 0x09) := by decide
private theorem dec_maskB_exact : decodeStream 15 0x3f sharedMaskChunkB = some (sharedMaskProgB 0x3f) := by decide
private theorem dec_maskC_exact : decodeStream 10 0x69 sharedMaskChunkC = some (sharedMaskProgC 0x69) := by decide
private theorem dec_maskEpi_exact : decodeStream 7 0x8f maskEpilogueBytes = some maskProgEpi := by decide

private theorem dec_envProbeA_exact : decodeStream 14 0x00 envProbeChunkA = some envProgProbeA := by decide
private theorem dec_envProbeB_exact : decodeStream 11 0x25 envProbeChunkB = some envProgProbeB := by decide
private theorem dec_envA_exact : decodeStream 20 0x48 sharedMaskChunkA = some (sharedMaskProgA 0x48) := by decide
private theorem dec_envB_exact : decodeStream 15 0x7e sharedMaskChunkB = some (sharedMaskProgB 0x7e) := by decide
private theorem dec_envC_exact : decodeStream 10 0xa8 sharedMaskChunkC = some (sharedMaskProgC 0xa8) := by decide
private theorem dec_envEpi_exact : decodeStream 9 0xce envEpilogueBytes = some envProgEpi := by decide

theorem decode_nobleCheckIsaProfileMaskBytes :
    decodeProgram nobleCheckIsaProfileMaskBytes = some maskProg := by
  unfold decodeProgram
  rw [nobleCheckIsaProfileMaskBytes_length]
  unfold nobleCheckIsaProfileMaskBytes maskProg
  have hCE := decodeStream_append_chunk dec_maskC_exact (by simpa [len_sharedMaskC] using dec_maskEpi_exact)
  have hBCE := decodeStream_append_chunk dec_maskB_exact (by simpa [len_sharedMaskB] using hCE)
  have hABCE := decodeStream_append_chunk dec_maskA_exact (by simpa [len_sharedMaskA] using hBCE)
  have hAll := decodeStream_append_chunk dec_maskPro_exact (by simpa [len_maskPrologue] using hABCE)
  exact decodeStream_fuel_mono hAll (by omega)

theorem decode_nobleCheckEnvBytes :
    decodeProgram nobleCheckEnvBytes = some envProg := by
  unfold decodeProgram
  rw [nobleCheckEnvBytes_length]
  unfold nobleCheckEnvBytes envProg
  have hCE := decodeStream_append_chunk dec_envC_exact (by simpa [len_sharedMaskC] using dec_envEpi_exact)
  have hBCE := decodeStream_append_chunk dec_envB_exact (by simpa [len_sharedMaskB] using hCE)
  have hABCE := decodeStream_append_chunk dec_envA_exact (by simpa [len_sharedMaskA] using hBCE)
  have hP2 := decodeStream_append_chunk dec_envProbeB_exact (by simpa [len_envProbeB] using hABCE)
  have hAll := decodeStream_append_chunk dec_envProbeA_exact (by simpa [len_envProbeA] using hP2)
  exact decodeStream_fuel_mono hAll (by omega)

/-! ============================================================================
    SECTION 5: Pure Bit-Level Algebra Lemmas (Zero `bv_decide`, Tiny Stack)
    ============================================================================ -/

private theorem bv32_mask1_cases (v : BitVec 32) (k : Nat) :
    ((v >>> k) &&& 1#32) = if bit32 v k then 1#32 else 0#32 := by
  unfold bit32
  have hle : ((v >>> k) &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and]
    exact Nat.le_trans Nat.and_le_right (by decide)
  cases h : ((v >>> k) &&& 1#32 == 1#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : ((v >>> k) &&& 1#32) ≠ 1#32 := by
      intro heq; rw [heq] at h; cases h
    apply BitVec.eq_of_toNat_eq
    have hneNat : ((v >>> k) &&& 1#32).toNat ≠ 1 := by
      intro heq; apply hne; apply BitVec.eq_of_toNat_eq; exact heq
    simp only [BitVec.toNat_ofNat]
    omega
  · simp only [↓reduceIte]
    exact eq_of_beq h

private theorem pack9_nat_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool) :
    (BitVec.zeroExtend 64
      ((((((((0#32
        ||| (if c0 then 1#32 else 0#32))
        ||| ((if c1 then 1#32 else 0#32) <<< 1))
        ||| ((if c2 then 1#32 else 0#32) <<< 2))
        ||| ((if c3 then 1#32 else 0#32) <<< 3))
        ||| ((if c4 then 1#32 else 0#32) <<< 4))
        ||| ((if c5 then 1#32 else 0#32) <<< 5))
        ||| ((if c6 then 1#32 else 0#32) <<< 6))
        ||| (if c7 then 0x80#32 else 0#32)
        ||| (if c8 then 0x100#32 else 0#32))) =
    BitVec.ofNat 64
      (c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat + 16 * c4.toNat +
       32 * c5.toNat + 64 * c6.toNat + 128 * c7.toNat + 256 * c8.toNat) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
  cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;> decide

private theorem availMask64_as_pack9 (l1 l7 xcr0 : BitVec 32) :
    BitVec.zeroExtend 64 (availMask32 l1 l7 xcr0) =
    BitVec.ofNat 64
      ((bit32 l1 27).toNat +
       2 * (bit32 l1 28).toNat +
       4 * (bit32 l7 5).toNat +
       8 * (bit32 l7 3).toNat +
       16 * (bit32 l7 8).toNat +
       32 * (bit32 l7 16).toNat +
       64 * (bit32 l7 30).toNat +
       128 * ((xcr0 &&& 0x6#32) == 0x6#32).toNat +
       256 * ((xcr0 &&& 0xe6#32) == 0xe6#32).toNat) := by
  unfold availMask32
  rw [bv32_mask1_cases l1 27, bv32_mask1_cases l1 28,
      bv32_mask1_cases l7 5, bv32_mask1_cases l7 3,
      bv32_mask1_cases l7 8, bv32_mask1_cases l7 16,
      bv32_mask1_cases l7 30]
  exact pack9_nat_eq _ _ _ _ _ _ _ _ _

private theorem pack9_and_avx2_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool) :
    ((BitVec.ofNat 64
        (c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat + 16 * c4.toNat +
         32 * c5.toNat + 64 * c6.toNat + 128 * c7.toNat + 256 * c8.toNat) &&& PROFILE_AVX2)
      == PROFILE_AVX2) = (c0 && c1 && c2 && c7) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
  cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;> decide

private theorem pack9_and_avx512_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool) :
    ((BitVec.ofNat 64
        (c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat + 16 * c4.toNat +
         32 * c5.toNat + 64 * c6.toNat + 128 * c7.toNat + 256 * c8.toNat) &&& PROFILE_AVX512)
      == PROFILE_AVX512) = (c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
  cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;> decide

private theorem xcr0_zmm_implies_ymm (xcr0 : BitVec 32)
    (h : (xcr0 &&& 0xe6#32) = 0xe6#32) : (xcr0 &&& 0x6#32) = 0x6#32 := by
  have h1 : (xcr0 &&& 0xe6#32) &&& 0x6#32 = 0xe6#32 &&& 0x6#32 := congrArg (· &&& 0x6#32) h
  have h2 : (0xe6#32 &&& 0x6#32 : BitVec 32) = 0x6#32 := by decide
  rw [BitVec.and_assoc, h2] at h1
  exact h1

private theorem availMask32_lt_512 (l1 l7 xcr0 : BitVec 32) :
    (BitVec.zeroExtend 64 (availMask32 l1 l7 xcr0)).toNat < 512 := by
  rw [availMask64_as_pack9]
  simp only [BitVec.toNat_ofNat]
  have h0 : (bit32 l1 27).toNat ≤ 1 := by cases bit32 l1 27 <;> decide
  have h1 : (bit32 l1 28).toNat ≤ 1 := by cases bit32 l1 28 <;> decide
  have h2 : (bit32 l7 5).toNat ≤ 1 := by cases bit32 l7 5 <;> decide
  have h3 : (bit32 l7 3).toNat ≤ 1 := by cases bit32 l7 3 <;> decide
  have h4 : (bit32 l7 8).toNat ≤ 1 := by cases bit32 l7 8 <;> decide
  have h5 : (bit32 l7 16).toNat ≤ 1 := by cases bit32 l7 16 <;> decide
  have h6 : (bit32 l7 30).toNat ≤ 1 := by cases bit32 l7 30 <;> decide
  have h7 : ((xcr0 &&& 0x6#32) == 0x6#32).toNat ≤ 1 := by cases ((xcr0 &&& 0x6#32) == 0x6#32) <;> decide
  have h8 : ((xcr0 &&& 0xe6#32) == 0xe6#32).toNat ≤ 1 := by cases ((xcr0 &&& 0xe6#32) == 0xe6#32) <;> decide
  omega

private theorem getLsbD_one_ne_zero {i : Nat} (hne : i ≠ 0) :
    (1#32 : BitVec 32).getLsbD i = false := by
  cases i with
  | zero => contradiction
  | succ n =>
      rw [BitVec.getLsbD_ofNat]
      have htb : Nat.testBit 1 (n + 1) = false := by
        rw [Nat.testBit_succ]
        exact Nat.zero_testBit n
      rw [htb, Bool.and_false]

private theorem getLsbD_bit27_ne {i : Nat} (hne : i ≠ 27) :
    (0x08000000#32 : BitVec 32).getLsbD i = false := by
  have hpow : (0x08000000#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 27) := by decide
  rw [hpow, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  have hdec : decide (27 = i) = false := decide_eq_false (Ne.symm hne)
  rw [hdec, Bool.and_false]

private theorem bit32_27_eq_getLsbD (v : BitVec 32) :
    bit32 v 27 = v.getLsbD 27 := by
  unfold bit32
  have hEq : ((v >>> 27) &&& 1#32) = if v.getLsbD 27 then 1#32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    cases hb : v.getLsbD 27
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
      by_cases hi0 : i = 0
      · subst hi0; simpa [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD] using hb
      · rw [getLsbD_one_ne_zero hi0, Bool.and_false]
    · simp only [↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0; simpa [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD] using hb
      · rw [getLsbD_one_ne_zero hi0, Bool.and_false]
  rw [hEq]
  cases v.getLsbD 27 <;> rfl

private theorem test32_bit27_eq_osxsave (v : BitVec 32) :
    ((v &&& 0x08000000#32) == 0#32) = !(bit32 v 27) := by
  rw [bit32_27_eq_getLsbD]
  have hEq : (v &&& 0x08000000#32) = if v.getLsbD 27 then 0x08000000#32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h27 : i = 27
    · subst h27
      have hmask : (0x08000000#32 : BitVec 32).getLsbD 27 = true := by decide
      cases hb : v.getLsbD 27
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.false_and]
      · simp only [↓reduceIte, hmask, Bool.true_and]
    · have hm := getLsbD_bit27_ne h27
      cases hb : v.getLsbD 27 <;> simp [hm]
  rw [hEq]
  cases v.getLsbD 27 <;> rfl

private theorem bit32_zero_false (k : Nat) : bit32 0#32 k = false := by
  unfold bit32
  have : ((0#32 >>> k) &&& 1#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [this]; rfl

private theorem trunc32_zeroExtend64 (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  have h1 : v.toNat % 2 ^ 64 = v.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt hlt]

private theorem sub8_add8 (x : BitVec 64) : (x - 8#64) + 8#64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt
  omega

private theorem sub8_ne_self (x : BitVec 64) : (x == x - 8#64) = false := by
  apply beq_false_of_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  have hx := x.isLt
  omega

/-! ============================================================================
    SECTION 6: Lookup Lemmas & Compositional Execution of Both Kernels
    ============================================================================ -/

private theorem execProg_fuel_mono (prog : List DecodedInst) (hw : CpuHwEnv) {k k' : Nat}
    {s post : CheckEnvState}
    (h : execProg prog hw k s = some post) (hle : k ≤ k') :
    execProg prog hw k' s = some post := by
  induction k generalizing k' s with
  | zero =>
      unfold execProg at h
      split at h
      · rename_i hhalt
        injection h with hs; subst hs
        cases k' with
        | zero => unfold execProg; simp only [hhalt, ↓reduceIte]
        | succ m => unfold execProg; simp only [hhalt, ↓reduceIte]
      · cases h
  | succ k ih =>
      cases k' with
      | zero => omega
      | succ m =>
          unfold execProg at h ⊢
          split at h
          · rename_i hhalt; simp only [hhalt, ↓reduceIte]; exact h
          · rename_i hnhalt; simp only [hnhalt]
            cases hst : stepProg prog hw s with
            | none => rw [hst] at h; cases h
            | some s' => rw [hst] at h; exact ih h (by omega)

/-- Concrete branch-target lemmas so `simp only` never has to symbolically reduce `Int.toNat`. -/
private theorem bt_74_5 : branchTarget 0x74 5 = some 0x79 := by decide
private theorem bt_8a_5 : branchTarget 0x8a 5 = some 0x8f := by decide
private theorem bt_97_3 : branchTarget 0x97 3 = some 0x9a := by decide
private theorem bt_19_2f : branchTarget 0x19 0x2f = some 0x48 := by decide
private theorem bt_2b_0c : branchTarget 0x2b 0x0c = some 0x37 := by decide
private theorem bt_40_08 : branchTarget 0x40 0x08 = some 0x48 := by decide
private theorem bt_b3_5 : branchTarget 0xb3 5 = some 0xb8 := by decide
private theorem bt_c9_5 : branchTarget 0xc9 5 = some 0xce := by decide
private theorem bt_d6_4 : branchTarget 0xd6 4 = some 0xda := by decide

/-- Lookup lemmas for `maskProg`. -/
private theorem mlk_00 : lookupInst maskProg 0x00 = some (.mov32 .r9d .esi, 3) := by decide
private theorem mlk_03 : lookupInst maskProg 0x03 = some (.mov32 .r10d .edx, 3) := by decide
private theorem mlk_06 : lookupInst maskProg 0x06 = some (.mov32 .r11d .ecx, 3) := by decide
private theorem mlk_09 : lookupInst maskProg 0x09 = some (.xor32Self .eax, 2) := by decide
private theorem mlk_0b : lookupInst maskProg 0x0b = some (.mov32 .ecx .r9d, 3) := by decide
private theorem mlk_0e : lookupInst maskProg 0x0e = some (.shr32EcxImm8 27, 3) := by decide
private theorem mlk_11 : lookupInst maskProg 0x11 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem mlk_14 : lookupInst maskProg 0x14 = some (.or32EaxEcx, 2) := by decide
private theorem mlk_16 : lookupInst maskProg 0x16 = some (.mov32 .ecx .r9d, 3) := by decide
private theorem mlk_19 : lookupInst maskProg 0x19 = some (.shr32EcxImm8 28, 3) := by decide
private theorem mlk_1c : lookupInst maskProg 0x1c = some (.and32EcxImm32 1#32, 3) := by decide
private theorem mlk_1f : lookupInst maskProg 0x1f = some (.shl32EcxImm8 1, 2) := by decide
private theorem mlk_21 : lookupInst maskProg 0x21 = some (.or32EaxEcx, 2) := by decide
private theorem mlk_23 : lookupInst maskProg 0x23 = some (.mov32 .ecx .r10d, 3) := by decide
private theorem mlk_26 : lookupInst maskProg 0x26 = some (.shr32EcxImm8 5, 3) := by decide
private theorem mlk_29 : lookupInst maskProg 0x29 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem mlk_2c : lookupInst maskProg 0x2c = some (.shl32EcxImm8 2, 3) := by decide
private theorem mlk_2f : lookupInst maskProg 0x2f = some (.or32EaxEcx, 2) := by decide
private theorem mlk_31 : lookupInst maskProg 0x31 = some (.mov32 .ecx .r10d, 3) := by decide
private theorem mlk_34 : lookupInst maskProg 0x34 = some (.shr32EcxImm8 3, 3) := by decide
private theorem mlk_37 : lookupInst maskProg 0x37 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem mlk_3a : lookupInst maskProg 0x3a = some (.shl32EcxImm8 3, 3) := by decide
private theorem mlk_3d : lookupInst maskProg 0x3d = some (.or32EaxEcx, 2) := by decide
private theorem mlk_3f : lookupInst maskProg 0x3f = some (.mov32 .ecx .r10d, 3) := by decide
private theorem mlk_42 : lookupInst maskProg 0x42 = some (.shr32EcxImm8 8, 3) := by decide
private theorem mlk_45 : lookupInst maskProg 0x45 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem mlk_48 : lookupInst maskProg 0x48 = some (.shl32EcxImm8 4, 3) := by decide
private theorem mlk_4b : lookupInst maskProg 0x4b = some (.or32EaxEcx, 2) := by decide
private theorem mlk_4d : lookupInst maskProg 0x4d = some (.mov32 .ecx .r10d, 3) := by decide
private theorem mlk_50 : lookupInst maskProg 0x50 = some (.shr32EcxImm8 16, 3) := by decide
private theorem mlk_53 : lookupInst maskProg 0x53 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem mlk_56 : lookupInst maskProg 0x56 = some (.shl32EcxImm8 5, 3) := by decide
private theorem mlk_59 : lookupInst maskProg 0x59 = some (.or32EaxEcx, 2) := by decide
private theorem mlk_5b : lookupInst maskProg 0x5b = some (.mov32 .ecx .r10d, 3) := by decide
private theorem mlk_5e : lookupInst maskProg 0x5e = some (.shr32EcxImm8 30, 3) := by decide
private theorem mlk_61 : lookupInst maskProg 0x61 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem mlk_64 : lookupInst maskProg 0x64 = some (.shl32EcxImm8 6, 3) := by decide
private theorem mlk_67 : lookupInst maskProg 0x67 = some (.or32EaxEcx, 2) := by decide
private theorem mlk_69 : lookupInst maskProg 0x69 = some (.mov32 .ecx .r11d, 3) := by decide
private theorem mlk_6c : lookupInst maskProg 0x6c = some (.and32EcxImm32 0x6#32, 3) := by decide
private theorem mlk_6f : lookupInst maskProg 0x6f = some (.cmp32EcxImm32 0x6#32, 3) := by decide
private theorem mlk_72 : lookupInst maskProg 0x72 = some (.jneRel8 5, 2) := by decide
private theorem mlk_74 : lookupInst maskProg 0x74 = some (.or32EaxImm32 0x80#32, 5) := by decide
private theorem mlk_79 : lookupInst maskProg 0x79 = some (.mov32 .ecx .r11d, 3) := by decide
private theorem mlk_7c : lookupInst maskProg 0x7c = some (.and32EcxImm32 0xe6#32, 6) := by decide
private theorem mlk_82 : lookupInst maskProg 0x82 = some (.cmp32EcxImm32 0xe6#32, 6) := by decide
private theorem mlk_88 : lookupInst maskProg 0x88 = some (.jneRel8 5, 2) := by decide
private theorem mlk_8a : lookupInst maskProg 0x8a = some (.or32EaxImm32 0x100#32, 5) := by decide
private theorem mlk_8f : lookupInst maskProg 0x8f = some (.and64RaxRdi, 3) := by decide
private theorem mlk_92 : lookupInst maskProg 0x92 = some (.cmp64RaxRdi, 3) := by decide
private theorem mlk_95 : lookupInst maskProg 0x95 = some (.jeRel8 3, 2) := by decide
private theorem mlk_97 : lookupInst maskProg 0x97 = some (.xor32Self .eax, 2) := by decide
private theorem mlk_99 : lookupInst maskProg 0x99 = some (.ret, 1) := by decide
private theorem mlk_9a : lookupInst maskProg 0x9a = some (.movImm32Eax 1#32, 5) := by decide
private theorem mlk_9f : lookupInst maskProg 0x9f = some (.ret, 1) := by decide

/-- Lookup lemmas for `envProg`. -/
private theorem elk_00 : lookupInst envProg 0x00 = some (.pushRbx, 1) := by decide
private theorem elk_01 : lookupInst envProg 0x01 = some (.xor32Self .eax, 2) := by decide
private theorem elk_03 : lookupInst envProg 0x03 = some (.xor32Self .ecx, 2) := by decide
private theorem elk_05 : lookupInst envProg 0x05 = some (.cpuid, 2) := by decide
private theorem elk_07 : lookupInst envProg 0x07 = some (.mov32 .r8d .eax, 3) := by decide
private theorem elk_0a : lookupInst envProg 0x0a = some (.xor32Self .r9d, 3) := by decide
private theorem elk_0d : lookupInst envProg 0x0d = some (.xor32Self .r10d, 3) := by decide
private theorem elk_10 : lookupInst envProg 0x10 = some (.xor32Self .r11d, 3) := by decide
private theorem elk_13 : lookupInst envProg 0x13 = some (.cmp32R8Imm32 1#32, 4) := by decide
private theorem elk_17 : lookupInst envProg 0x17 = some (.jbRel8 0x2f, 2) := by decide
private theorem elk_19 : lookupInst envProg 0x19 = some (.movImm32Eax 1#32, 5) := by decide
private theorem elk_1e : lookupInst envProg 0x1e = some (.xor32Self .ecx, 2) := by decide
private theorem elk_20 : lookupInst envProg 0x20 = some (.cpuid, 2) := by decide
private theorem elk_22 : lookupInst envProg 0x22 = some (.mov32 .r9d .ecx, 3) := by decide
private theorem elk_25 : lookupInst envProg 0x25 = some (.cmp32R8Imm32 7#32, 4) := by decide
private theorem elk_29 : lookupInst envProg 0x29 = some (.jbRel8 0x0c, 2) := by decide
private theorem elk_2b : lookupInst envProg 0x2b = some (.movImm32Eax 7#32, 5) := by decide
private theorem elk_30 : lookupInst envProg 0x30 = some (.xor32Self .ecx, 2) := by decide
private theorem elk_32 : lookupInst envProg 0x32 = some (.cpuid, 2) := by decide
private theorem elk_34 : lookupInst envProg 0x34 = some (.mov32 .r10d .ebx, 3) := by decide
private theorem elk_37 : lookupInst envProg 0x37 = some (.test32R9Imm32 0x08000000#32, 7) := by decide
private theorem elk_3e : lookupInst envProg 0x3e = some (.jeRel8 0x08, 2) := by decide
private theorem elk_40 : lookupInst envProg 0x40 = some (.xor32Self .ecx, 2) := by decide
private theorem elk_42 : lookupInst envProg 0x42 = some (.xgetbv, 3) := by decide
private theorem elk_45 : lookupInst envProg 0x45 = some (.mov32 .r11d .eax, 3) := by decide
private theorem elk_48 : lookupInst envProg 0x48 = some (.xor32Self .eax, 2) := by decide
private theorem elk_4a : lookupInst envProg 0x4a = some (.mov32 .ecx .r9d, 3) := by decide
private theorem elk_4d : lookupInst envProg 0x4d = some (.shr32EcxImm8 27, 3) := by decide
private theorem elk_50 : lookupInst envProg 0x50 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem elk_53 : lookupInst envProg 0x53 = some (.or32EaxEcx, 2) := by decide
private theorem elk_55 : lookupInst envProg 0x55 = some (.mov32 .ecx .r9d, 3) := by decide
private theorem elk_58 : lookupInst envProg 0x58 = some (.shr32EcxImm8 28, 3) := by decide
private theorem elk_5b : lookupInst envProg 0x5b = some (.and32EcxImm32 1#32, 3) := by decide
private theorem elk_5e : lookupInst envProg 0x5e = some (.shl32EcxImm8 1, 2) := by decide
private theorem elk_60 : lookupInst envProg 0x60 = some (.or32EaxEcx, 2) := by decide
private theorem elk_62 : lookupInst envProg 0x62 = some (.mov32 .ecx .r10d, 3) := by decide
private theorem elk_65 : lookupInst envProg 0x65 = some (.shr32EcxImm8 5, 3) := by decide
private theorem elk_68 : lookupInst envProg 0x68 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem elk_6b : lookupInst envProg 0x6b = some (.shl32EcxImm8 2, 3) := by decide
private theorem elk_6e : lookupInst envProg 0x6e = some (.or32EaxEcx, 2) := by decide
private theorem elk_70 : lookupInst envProg 0x70 = some (.mov32 .ecx .r10d, 3) := by decide
private theorem elk_73 : lookupInst envProg 0x73 = some (.shr32EcxImm8 3, 3) := by decide
private theorem elk_76 : lookupInst envProg 0x76 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem elk_79 : lookupInst envProg 0x79 = some (.shl32EcxImm8 3, 3) := by decide
private theorem elk_7c : lookupInst envProg 0x7c = some (.or32EaxEcx, 2) := by decide
private theorem elk_7e : lookupInst envProg 0x7e = some (.mov32 .ecx .r10d, 3) := by decide
private theorem elk_81 : lookupInst envProg 0x81 = some (.shr32EcxImm8 8, 3) := by decide
private theorem elk_84 : lookupInst envProg 0x84 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem elk_87 : lookupInst envProg 0x87 = some (.shl32EcxImm8 4, 3) := by decide
private theorem elk_8a : lookupInst envProg 0x8a = some (.or32EaxEcx, 2) := by decide
private theorem elk_8c : lookupInst envProg 0x8c = some (.mov32 .ecx .r10d, 3) := by decide
private theorem elk_8f : lookupInst envProg 0x8f = some (.shr32EcxImm8 16, 3) := by decide
private theorem elk_92 : lookupInst envProg 0x92 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem elk_95 : lookupInst envProg 0x95 = some (.shl32EcxImm8 5, 3) := by decide
private theorem elk_98 : lookupInst envProg 0x98 = some (.or32EaxEcx, 2) := by decide
private theorem elk_9a : lookupInst envProg 0x9a = some (.mov32 .ecx .r10d, 3) := by decide
private theorem elk_9d : lookupInst envProg 0x9d = some (.shr32EcxImm8 30, 3) := by decide
private theorem elk_a0 : lookupInst envProg 0xa0 = some (.and32EcxImm32 1#32, 3) := by decide
private theorem elk_a3 : lookupInst envProg 0xa3 = some (.shl32EcxImm8 6, 3) := by decide
private theorem elk_a6 : lookupInst envProg 0xa6 = some (.or32EaxEcx, 2) := by decide
private theorem elk_a8 : lookupInst envProg 0xa8 = some (.mov32 .ecx .r11d, 3) := by decide
private theorem elk_ab : lookupInst envProg 0xab = some (.and32EcxImm32 0x6#32, 3) := by decide
private theorem elk_ae : lookupInst envProg 0xae = some (.cmp32EcxImm32 0x6#32, 3) := by decide
private theorem elk_b1 : lookupInst envProg 0xb1 = some (.jneRel8 5, 2) := by decide
private theorem elk_b3 : lookupInst envProg 0xb3 = some (.or32EaxImm32 0x80#32, 5) := by decide
private theorem elk_b8 : lookupInst envProg 0xb8 = some (.mov32 .ecx .r11d, 3) := by decide
private theorem elk_bb : lookupInst envProg 0xbb = some (.and32EcxImm32 0xe6#32, 6) := by decide
private theorem elk_c1 : lookupInst envProg 0xc1 = some (.cmp32EcxImm32 0xe6#32, 6) := by decide
private theorem elk_c7 : lookupInst envProg 0xc7 = some (.jneRel8 5, 2) := by decide
private theorem elk_c9 : lookupInst envProg 0xc9 = some (.or32EaxImm32 0x100#32, 5) := by decide
private theorem elk_ce : lookupInst envProg 0xce = some (.and64RaxRdi, 3) := by decide
private theorem elk_d1 : lookupInst envProg 0xd1 = some (.cmp64RaxRdi, 3) := by decide
private theorem elk_d4 : lookupInst envProg 0xd4 = some (.jeRel8 4, 2) := by decide
private theorem elk_d6 : lookupInst envProg 0xd6 = some (.xor32Self .eax, 2) := by decide
private theorem elk_d8 : lookupInst envProg 0xd8 = some (.popRbx, 1) := by decide
private theorem elk_d9 : lookupInst envProg 0xd9 = some (.ret, 1) := by decide
private theorem elk_da : lookupInst envProg 0xda = some (.movImm32Eax 1#32, 5) := by decide
private theorem elk_df : lookupInst envProg 0xdf = some (.popRbx, 1) := by decide
private theorem elk_e0 : lookupInst envProg 0xe0 = some (.ret, 1) := by decide

/-- Execute `maskProg` from `pc = 0x09` to `0x69` (35 straight-line CPUID-bit instructions). -/
private theorem mask_eval_cpuid_bits (hw : CpuHwEnv) (s : CheckEnvState) (fuel : Nat)
    (hpc : s.pc = 0x09) (hnh : s.halted = false) :
    let l1 := BitVec.truncate 32 s.r9
    let l7 := BitVec.truncate 32 s.r10
    let acc : BitVec 32 :=
      (((((((0#32
        ||| ((l1 >>> 27) &&& 1#32))
        ||| (((l1 >>> 28) &&& 1#32) <<< 1))
        ||| (((l7 >>> 5) &&& 1#32) <<< 2))
        ||| (((l7 >>> 3) &&& 1#32) <<< 3))
        ||| (((l7 >>> 8) &&& 1#32) <<< 4))
        ||| (((l7 >>> 16) &&& 1#32) <<< 5))
        ||| (((l7 >>> 30) &&& 1#32) <<< 6))
    ∃ s1 : CheckEnvState,
      execProg maskProg hw (fuel + 35) s = execProg maskProg hw fuel s1 ∧
      s1.pc = 0x69 ∧ s1.halted = false ∧
      s1.rax = BitVec.zeroExtend 64 acc ∧
      s1.rdi = s.rdi ∧ s1.r9 = s.r9 ∧ s1.r10 = s.r10 ∧ s1.r11 = s.r11 ∧
      s1.rbx = s.rbx ∧ s1.rbp = s.rbp ∧ s1.r12 = s.r12 ∧ s1.r13 = s.r13 ∧
      s1.r14 = s.r14 ∧ s1.r15 = s.r15 ∧ s1.rsp = s.rsp ∧ s1.stackMem = s.stackMem := by
  cases s
  simp only at hpc hnh
  subst hpc; subst hnh
  dsimp only
  simp only [execProg, stepProg,
    mlk_09, mlk_0b, mlk_0e, mlk_11, mlk_14,
    mlk_16, mlk_19, mlk_1c, mlk_1f, mlk_21,
    mlk_23, mlk_26, mlk_29, mlk_2c, mlk_2f,
    mlk_31, mlk_34, mlk_37, mlk_3a, mlk_3d,
    mlk_3f, mlk_42, mlk_45, mlk_48, mlk_4b,
    mlk_4d, mlk_50, mlk_53, mlk_56, mlk_59,
    mlk_5b, mlk_5e, mlk_61, mlk_64, mlk_67,
    stepInst, readReg32, writeReg32, trunc32_zeroExtend64,
    Nat.reduceAdd, Nat.reduceMod, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Execute `maskProg` from `pc = 0x69` to `ret` (at most 20 steps). -/
private theorem mask_eval_xcr0_and_ret (hw : CpuHwEnv) (s : CheckEnvState)
    (l1 l7 xcr0 : BitVec 32)
    (hpc : s.pc = 0x69) (hnh : s.halted = false)
    (hr11 : BitVec.truncate 32 s.r11 = xcr0)
    (hrax : s.rax = BitVec.zeroExtend 64
      (((((((0#32
        ||| ((l1 >>> 27) &&& 1#32))
        ||| (((l1 >>> 28) &&& 1#32) <<< 1))
        ||| (((l7 >>> 5) &&& 1#32) <<< 2))
        ||| (((l7 >>> 3) &&& 1#32) <<< 3))
        ||| (((l7 >>> 8) &&& 1#32) <<< 4))
        ||| (((l7 >>> 16) &&& 1#32) <<< 5))
        ||| (((l7 >>> 30) &&& 1#32) <<< 6))) :
    ∃ post : CheckEnvState,
      execProg maskProg hw 20 s = some post ∧
      post.halted = true ∧
      post.rax = checkIsaProfileMaskSpec s.rdi l1 l7 xcr0 ∧
      post.rbx = s.rbx ∧ post.rbp = s.rbp ∧
      post.r12 = s.r12 ∧ post.r13 = s.r13 ∧
      post.r14 = s.r14 ∧ post.r15 = s.r15 ∧
      post.rsp = s.rsp + 8#64 ∧ post.retPc = s.stackMem s.rsp := by
  cases s
  simp only at hpc hnh hr11 hrax
  subst hpc; subst hnh; subst hrax
  unfold checkIsaProfileMaskSpec availMask32
  dsimp only
  cases hy : ((xcr0 &&& 0x6#32) == 0x6#32) <;>
  cases hz : ((xcr0 &&& 0xe6#32) == 0xe6#32)
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
    cases hm : ((BitVec.zeroExtend 64 _ &&& _) == _)
    all_goals
      simp only [execProg, stepProg,
        mlk_69, mlk_6c, mlk_6f, mlk_72, mlk_74,
        mlk_79, mlk_7c, mlk_82, mlk_88, mlk_8a,
        mlk_8f, mlk_92, mlk_95, mlk_97, mlk_99,
        mlk_9a, mlk_9f,
        stepInst, readReg32, writeReg32, bt_74_5, bt_8a_5, bt_97_3,
        trunc32_zeroExtend64, hr11, hy, hz, hm,
        Nat.reduceAdd, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 1 (`check_isa_profile_mask_sound`)**:
Exact 160-byte `nobleCheckIsaProfileMaskBytes` executes in `<= 58` steps for ANY
`(req, leaf1_ecx, leaf7_ebx, xcr0)`, returns `checkIsaProfileMaskSpec req leaf1_ecx leaf7_ebx xcr0`,
and preserves all System V AMD64 callee-saved registers (`rbx, rbp, r12..r15`), `rsp`, and `retPc`. -/
theorem check_isa_profile_mask_sound
    (hw : CpuHwEnv)
    (req : BitVec 64) (l1 l7 xcr0 : BitVec 32)
    (rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    let init := initCheckEnvState req
      (BitVec.zeroExtend 64 l1) (BitVec.zeroExtend 64 l7) (BitVec.zeroExtend 64 xcr0)
      rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ post : CheckEnvState,
      execCheckEnvBytes nobleCheckIsaProfileMaskBytes hw 58 init = some post ∧
      post.rax = checkIsaProfileMaskSpec req l1 l7 xcr0 ∧
      sysvCalleeSavedPreserved init post retAddr := by
  intro init
  unfold execCheckEnvBytes
  rw [decode_nobleCheckIsaProfileMaskBytes]
  dsimp only
  have hpro : ∀ fuel : Nat, ∃ s0 : CheckEnvState,
      execProg maskProg hw (fuel + 3) init = execProg maskProg hw fuel s0 ∧
      s0.pc = 0x09 ∧ s0.halted = false ∧
      s0.rdi = req ∧
      BitVec.truncate 32 s0.r9 = l1 ∧
      BitVec.truncate 32 s0.r10 = l7 ∧
      BitVec.truncate 32 s0.r11 = xcr0 ∧
      s0.rbx = rbx0 ∧ s0.rbp = rbp0 ∧ s0.r12 = r12_0 ∧ s0.r13 = r13_0 ∧
      s0.r14 = r14_0 ∧ s0.r15 = r15_0 ∧ s0.rsp = rsp0 ∧ s0.stackMem = init.stackMem := by
    intro fuel
    simp only [init, initCheckEnvState, execProg, stepProg,
      mlk_00, mlk_03, mlk_06, stepInst, readReg32, writeReg32,
      trunc32_zeroExtend64, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl,
      trunc32_zeroExtend64 l1, trunc32_zeroExtend64 l7, trunc32_zeroExtend64 xcr0,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hpro 55 with ⟨s0, h0, hpc0, hnh0, hrdi0, hr9, hr10, hr11, hrbx0, hrbp0, hr12, hr13, hr14, hr15, hrsp0, hsm0⟩
  rcases mask_eval_cpuid_bits hw s0 20 hpc0 hnh0 with
    ⟨s1, h1, hpc1, hnh1, hrax1, hrdi1, _, _, hr11_1, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1, hr15_1, hrsp1, hsm1⟩
  have hr11_1' : BitVec.truncate 32 s1.r11 = xcr0 := by rw [hr11_1]; exact hr11
  rw [hr9, hr10] at hrax1
  rcases mask_eval_xcr0_and_ret hw s1 l1 l7 xcr0 hpc1 hnh1 hr11_1' hrax1 with
    ⟨post, h2, hhalt, hraxP, hrbxP, hrbpP, hr12P, hr13P, hr14P, hr15P, hrspP, hretP⟩
  refine ⟨post, ?_, ?_, ?_⟩
  · rw [h0, h1, h2]
  · rw [hraxP, hrdi1, hrdi0]
  · refine ⟨hhalt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrbxP, hrbx1, hrbx0]; rfl
    · rw [hrbpP, hrbp1, hrbp0]; rfl
    · rw [hr12P, hr12_1, hr12]; rfl
    · rw [hr13P, hr13_1, hr13]; rfl
    · rw [hr14P, hr14_1, hr14]; rfl
    · rw [hr15P, hr15_1, hr15]; rfl
    · rw [hrspP, hrsp1, hrsp0]; rfl
    · rw [hretP, hsm1, hsm0, hrsp1, hrsp0]
      simp [init, initCheckEnvState]

/-! ============================================================================
    SECTION 7: Execution Proof of Live `noble_check_env_x86` (225 B, `cpuid` + `xgetbv`)
    ============================================================================ -/

/-- Phase 1 of `envProg` (`pc = 0x00 .. 0x48`):
`pushq %rbx`, probes `cpuid(0,0)`, guarded `cpuid(1,0)`, guarded `cpuid(7,0)`, and
OSXSAVE-guarded `xgetbv(0)`, arriving at `pc = 0x48` in `k ≤ 25` steps. -/
private theorem env_probe_phase (hw : CpuHwEnv)
    (req rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) (fuel : Nat) :
    let init := initCheckEnvState req 0#64 0#64 0#64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ (k : Nat) (s1 : CheckEnvState),
      k ≤ 25 ∧
      execProg envProg hw (fuel + k) init = execProg envProg hw fuel s1 ∧
      s1.pc = 0x48 ∧ s1.halted = false ∧
      s1.rdi = req ∧
      BitVec.truncate 32 s1.r9 = hw.leaf1Ecx ∧
      BitVec.truncate 32 s1.r10 = hw.leaf7Ebx ∧
      BitVec.truncate 32 s1.r11 = hw.effectiveXcr0Lo ∧
      s1.executedXgetbv = hw.hasOsxsave ∧
      s1.rbp = rbp0 ∧ s1.r12 = r12_0 ∧ s1.r13 = r13_0 ∧
      s1.r14 = r14_0 ∧ s1.r15 = r15_0 ∧
      s1.rsp = rsp0 - 8#64 ∧
      s1.stackMem (rsp0 - 8#64) = rbx0 ∧
      s1.stackMem rsp0 = retAddr := by
  intro init
  have hsubne : (rsp0 == rsp0 - 8#64) = false := sub8_ne_self rsp0
  unfold CpuHwEnv.effectiveXcr0Lo
  unfold CpuHwEnv.hasOsxsave
  unfold CpuHwEnv.leaf1Ecx CpuHwEnv.leaf7Ebx
  unfold CpuHwEnv.maxBasicLeaf
  by_cases hlt1 : (hw.cpuid 0#32 0#32).eax.toNat < 1
  · have hlt7 : (hw.cpuid 0#32 0#32).eax.toNat < 7 := by omega
    have hdec1 : decide ((hw.cpuid 0#32 0#32).eax.toNat < 1) = true := decide_eq_true hlt1
    refine ⟨10, ?_⟩
    simp only [init, initCheckEnvState, execProg, stepProg,
      elk_00, elk_01, elk_03, elk_05, elk_07,
      elk_0a, elk_0d, elk_10, elk_13, elk_17,
      stepInst, readReg32, writeReg32, bt_19_2f, trunc32_zeroExtend64,
      BitVec.toNat_ofNat, Nat.reduceAdd, hdec1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, by omega, rfl, rfl, rfl, rfl,
      by simp only [trunc32_zeroExtend64, hlt1, ↓reduceIte],
      by simp only [trunc32_zeroExtend64, hlt7, ↓reduceIte],
      by simp only [trunc32_zeroExtend64, hlt1, ↓reduceIte, bit32_zero_false, Bool.false_eq_true],
      by simp only [hlt1, ↓reduceIte, bit32_zero_false],
      rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [hsubne]⟩
  · have hdec1 : decide ((hw.cpuid 0#32 0#32).eax.toNat < 1) = false := decide_eq_false hlt1
    by_cases hlt7 : (hw.cpuid 0#32 0#32).eax.toNat < 7
    · have hdec7 : decide ((hw.cpuid 0#32 0#32).eax.toNat < 7) = true := decide_eq_true hlt7
      cases hos : bit32 (hw.cpuid 1#32 0#32).ecx 27
      · have htest : (((hw.cpuid 1#32 0#32).ecx &&& 0x08000000#32) == 0#32) = true := by
          rw [test32_bit27_eq_osxsave, hos]; rfl
        refine ⟨18, ?_⟩
        simp only [init, initCheckEnvState, execProg, stepProg,
          elk_00, elk_01, elk_03, elk_05, elk_07,
          elk_0a, elk_0d, elk_10, elk_13, elk_17,
          elk_19, elk_1e, elk_20, elk_22, elk_25, elk_29,
          elk_37, elk_3e,
          stepInst, readReg32, writeReg32, bt_2b_0c, bt_40_08, trunc32_zeroExtend64,
          BitVec.toNat_ofNat, Nat.reduceAdd, hdec1, hdec7, htest, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, by omega, rfl, rfl, rfl, rfl,
          by simp only [trunc32_zeroExtend64, hlt1, ↓reduceIte],
          by simp only [trunc32_zeroExtend64, hlt7, ↓reduceIte],
          by simp only [trunc32_zeroExtend64, hlt1, hos, ↓reduceIte, Bool.false_eq_true],
          by simp only [hlt1, hos, ↓reduceIte],
          rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [hsubne]⟩
      · have htest : (((hw.cpuid 1#32 0#32).ecx &&& 0x08000000#32) == 0#32) = false := by
          rw [test32_bit27_eq_osxsave, hos]; rfl
        have hosHw : hw.hasOsxsave = true := by
          unfold CpuHwEnv.hasOsxsave CpuHwEnv.leaf1Ecx CpuHwEnv.maxBasicLeaf
          simp only [hlt1, ↓reduceIte]; exact hos
        refine ⟨21, ?_⟩
        simp only [init, initCheckEnvState, execProg, stepProg,
          elk_00, elk_01, elk_03, elk_05, elk_07,
          elk_0a, elk_0d, elk_10, elk_13, elk_17,
          elk_19, elk_1e, elk_20, elk_22, elk_25, elk_29,
          elk_37, elk_3e, elk_40, elk_42, elk_45,
          stepInst, readReg32, writeReg32, bt_2b_0c, trunc32_zeroExtend64,
          BitVec.toNat_ofNat, Nat.reduceAdd, hdec1, hdec7, htest, hosHw, beq_self_eq_true,
          Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, by omega, rfl, rfl, rfl, rfl,
          by simp only [trunc32_zeroExtend64, hlt1, ↓reduceIte],
          by simp only [trunc32_zeroExtend64, hlt7, ↓reduceIte],
          by simp only [trunc32_zeroExtend64, hlt1, hos, ↓reduceIte],
          by simp only [hlt1, hos, ↓reduceIte],
          rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [hsubne]⟩
    · have hdec7 : decide ((hw.cpuid 0#32 0#32).eax.toNat < 7) = false := decide_eq_false hlt7
      cases hos : bit32 (hw.cpuid 1#32 0#32).ecx 27
      · have htest : (((hw.cpuid 1#32 0#32).ecx &&& 0x08000000#32) == 0#32) = true := by
          rw [test32_bit27_eq_osxsave, hos]; rfl
        refine ⟨22, ?_⟩
        simp only [init, initCheckEnvState, execProg, stepProg,
          elk_00, elk_01, elk_03, elk_05, elk_07,
          elk_0a, elk_0d, elk_10, elk_13, elk_17,
          elk_19, elk_1e, elk_20, elk_22, elk_25, elk_29,
          elk_2b, elk_30, elk_32, elk_34,
          elk_37, elk_3e,
          stepInst, readReg32, writeReg32, bt_40_08, trunc32_zeroExtend64,
          BitVec.toNat_ofNat, Nat.reduceAdd, hdec1, hdec7, htest, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, by omega, rfl, rfl, rfl, rfl,
          by simp only [trunc32_zeroExtend64, hlt1, ↓reduceIte],
          by simp only [trunc32_zeroExtend64, hlt7, ↓reduceIte],
          by simp only [trunc32_zeroExtend64, hlt1, hos, ↓reduceIte, Bool.false_eq_true],
          by simp only [hlt1, hos, ↓reduceIte],
          rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [hsubne]⟩
      · have htest : (((hw.cpuid 1#32 0#32).ecx &&& 0x08000000#32) == 0#32) = false := by
          rw [test32_bit27_eq_osxsave, hos]; rfl
        have hosHw : hw.hasOsxsave = true := by
          unfold CpuHwEnv.hasOsxsave CpuHwEnv.leaf1Ecx CpuHwEnv.maxBasicLeaf
          simp only [hlt1, ↓reduceIte]; exact hos
        refine ⟨25, ?_⟩
        simp only [init, initCheckEnvState, execProg, stepProg,
          elk_00, elk_01, elk_03, elk_05, elk_07,
          elk_0a, elk_0d, elk_10, elk_13, elk_17,
          elk_19, elk_1e, elk_20, elk_22, elk_25, elk_29,
          elk_2b, elk_30, elk_32, elk_34,
          elk_37, elk_3e, elk_40, elk_42, elk_45,
          stepInst, readReg32, writeReg32, trunc32_zeroExtend64,
          BitVec.toNat_ofNat, Nat.reduceAdd, hdec1, hdec7, htest, hosHw, beq_self_eq_true,
          Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, by omega, rfl, rfl, rfl, rfl,
          by simp only [trunc32_zeroExtend64, hlt1, ↓reduceIte],
          by simp only [trunc32_zeroExtend64, hlt7, ↓reduceIte],
          by simp only [trunc32_zeroExtend64, hlt1, hos, ↓reduceIte],
          by simp only [hlt1, hos, ↓reduceIte],
          rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [hsubne]⟩

/-- Phase 2 of `envProg` (`pc = 0x48 .. 0xa8`): 7 CPUID capability bits (35 steps). -/
private theorem env_eval_cpuid_bits (hw : CpuHwEnv) (s : CheckEnvState) (fuel : Nat)
    (hpc : s.pc = 0x48) (hnh : s.halted = false) :
    let l1 := BitVec.truncate 32 s.r9
    let l7 := BitVec.truncate 32 s.r10
    let acc : BitVec 32 :=
      (((((((0#32
        ||| ((l1 >>> 27) &&& 1#32))
        ||| (((l1 >>> 28) &&& 1#32) <<< 1))
        ||| (((l7 >>> 5) &&& 1#32) <<< 2))
        ||| (((l7 >>> 3) &&& 1#32) <<< 3))
        ||| (((l7 >>> 8) &&& 1#32) <<< 4))
        ||| (((l7 >>> 16) &&& 1#32) <<< 5))
        ||| (((l7 >>> 30) &&& 1#32) <<< 6))
    ∃ s1 : CheckEnvState,
      execProg envProg hw (fuel + 35) s = execProg envProg hw fuel s1 ∧
      s1.pc = 0xa8 ∧ s1.halted = false ∧
      s1.rax = BitVec.zeroExtend 64 acc ∧
      s1.rdi = s.rdi ∧ s1.r9 = s.r9 ∧ s1.r10 = s.r10 ∧ s1.r11 = s.r11 ∧
      s1.rbp = s.rbp ∧ s1.r12 = s.r12 ∧ s1.r13 = s.r13 ∧
      s1.r14 = s.r14 ∧ s1.r15 = s.r15 ∧ s1.rsp = s.rsp ∧
      s1.stackMem = s.stackMem ∧ s1.executedXgetbv = s.executedXgetbv := by
  cases s
  simp only at hpc hnh
  subst hpc; subst hnh
  dsimp only
  simp only [execProg, stepProg,
    elk_48, elk_4a, elk_4d, elk_50, elk_53,
    elk_55, elk_58, elk_5b, elk_5e, elk_60,
    elk_62, elk_65, elk_68, elk_6b, elk_6e,
    elk_70, elk_73, elk_76, elk_79, elk_7c,
    elk_7e, elk_81, elk_84, elk_87, elk_8a,
    elk_8c, elk_8f, elk_92, elk_95, elk_98,
    elk_9a, elk_9d, elk_a0, elk_a3, elk_a6,
    stepInst, readReg32, writeReg32, trunc32_zeroExtend64,
    Nat.reduceAdd, Nat.reduceMod, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Phase 3 of `envProg` (`pc = 0xa8 .. ret`): XCR0 YMM/ZMM bits, final compare,
`popq %rbx`, and `retq` (at most 22 steps). -/
private theorem env_eval_xcr0_pop_ret (hw : CpuHwEnv) (s : CheckEnvState)
    (l1 l7 xcr0 : BitVec 32)
    (hpc : s.pc = 0xa8) (hnh : s.halted = false)
    (hr11 : BitVec.truncate 32 s.r11 = xcr0)
    (hrax : s.rax = BitVec.zeroExtend 64
      (((((((0#32
        ||| ((l1 >>> 27) &&& 1#32))
        ||| (((l1 >>> 28) &&& 1#32) <<< 1))
        ||| (((l7 >>> 5) &&& 1#32) <<< 2))
        ||| (((l7 >>> 3) &&& 1#32) <<< 3))
        ||| (((l7 >>> 8) &&& 1#32) <<< 4))
        ||| (((l7 >>> 16) &&& 1#32) <<< 5))
        ||| (((l7 >>> 30) &&& 1#32) <<< 6))) :
    ∃ post : CheckEnvState,
      execProg envProg hw 22 s = some post ∧
      post.halted = true ∧
      post.rax = checkIsaProfileMaskSpec s.rdi l1 l7 xcr0 ∧
      post.rbx = s.stackMem s.rsp ∧
      post.rbp = s.rbp ∧
      post.r12 = s.r12 ∧ post.r13 = s.r13 ∧
      post.r14 = s.r14 ∧ post.r15 = s.r15 ∧
      post.rsp = (s.rsp + 8#64) + 8#64 ∧
      post.retPc = s.stackMem (s.rsp + 8#64) ∧
      post.executedXgetbv = s.executedXgetbv := by
  cases s
  simp only at hpc hnh hr11 hrax
  subst hpc; subst hnh; subst hrax
  unfold checkIsaProfileMaskSpec availMask32
  dsimp only
  cases hy : ((xcr0 &&& 0x6#32) == 0x6#32) <;>
  cases hz : ((xcr0 &&& 0xe6#32) == 0xe6#32)
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
    cases hm : ((BitVec.zeroExtend 64 _ &&& _) == _)
    all_goals
      simp only [execProg, stepProg,
        elk_a8, elk_ab, elk_ae, elk_b1, elk_b3,
        elk_b8, elk_bb, elk_c1, elk_c7, elk_c9,
        elk_ce, elk_d1, elk_d4, elk_d6, elk_d8, elk_d9,
        elk_da, elk_df, elk_e0,
        stepInst, readReg32, writeReg32, bt_b3_5, bt_c9_5, bt_d6_4,
        trunc32_zeroExtend64, hr11, hy, hz, hm,
        Nat.reduceAdd, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Master Execution Theorem (`noble_check_env_exec_sound`)**:
For ANY hardware `hw : CpuHwEnv` and ANY request bitmask `req : BitVec 64`,
225-byte `nobleCheckEnvBytes` executes without faulting in `<= 96` steps, returns
`checkIsaProfileMaskSpec req hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo`,
executes `xgetbv` iff `hw.hasOsxsave = true`, and preserves ALL System V AMD64
callee-saved registers (`rbx` across `cpuid`!, `rbp`, `r12..r15`), `rsp`, and `retPc`. -/
theorem noble_check_env_exec_sound
    (hw : CpuHwEnv)
    (req rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    let init := initCheckEnvState req 0#64 0#64 0#64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ post : CheckEnvState,
      execCheckEnvBytes nobleCheckEnvBytes hw 96 init = some post ∧
      post.rax = checkIsaProfileMaskSpec req hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo ∧
      post.executedXgetbv = hw.hasOsxsave ∧
      sysvCalleeSavedPreserved init post retAddr := by
  intro init
  unfold execCheckEnvBytes
  rw [decode_nobleCheckEnvBytes]
  dsimp only
  rcases env_probe_phase hw req rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack 57 with
    ⟨k, s1, hkle, hkexec, hpc1, hnh1, hrdi1, hr9_1, hr10_1, hr11_1, hxget1,
     hrbp1, hr12_1, hr13_1, hr14_1, hr15_1, hrsp1, hsmRbx, hsmRet⟩
  rcases env_eval_cpuid_bits hw s1 22 hpc1 hnh1 with
    ⟨s2, h2exec, hpc2, hnh2, hrax2, hrdi2, _, _, hr11_2,
     hrbp2, hr12_2, hr13_2, hr14_2, hr15_2, hrsp2, hsm2, hxget2⟩
  have hr11_2' : BitVec.truncate 32 s2.r11 = hw.effectiveXcr0Lo := by rw [hr11_2]; exact hr11_1
  rw [hr9_1, hr10_1] at hrax2
  rcases env_eval_xcr0_pop_ret hw s2 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo hpc2 hnh2 hr11_2' hrax2 with
    ⟨post, h3exec, hhalt, hraxP, hrbxP, hrbpP, hr12P, hr13P, hr14P, hr15P, hrspP, hretP, hxgetP⟩
  have hcomb : execProg envProg hw (57 + k) init = some post := by
    rw [hkexec, h2exec, h3exec]
  have h96 : execProg envProg hw 96 init = some post :=
    execProg_fuel_mono envProg hw hcomb (by omega)
  refine ⟨post, h96, ?_, ?_, ?_⟩
  · rw [hraxP, hrdi2, hrdi1]
  · rw [hxgetP, hxget2, hxget1]
  · refine ⟨hhalt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrbxP, hsm2, hrsp2, hrsp1]; exact hsmRbx
    · rw [hrbpP, hrbp2, hrbp1]; rfl
    · rw [hr12P, hr12_2, hr12_1]; rfl
    · rw [hr13P, hr13_2, hr13_1]; rfl
    · rw [hr14P, hr14_2, hr14_1]; rfl
    · rw [hr15P, hr15_2, hr15_1]; rfl
    · rw [hrspP, hrsp2, hrsp1, sub8_add8]; rfl
    · rw [hretP, hsm2, hrsp2, hrsp1, sub8_add8]; exact hsmRet

/-! ============================================================================
    SECTION 8: Required Headline Theorems & `InstallOK` Connection
    ============================================================================ -/

private theorem check_spec_avx2_eq_one_iff (l1 l7 xcr0 : BitVec 32) :
    checkIsaProfileMaskSpec PROFILE_AVX2 l1 l7 xcr0 = 1#64 ↔ avx2Eligible l1 l7 xcr0 := by
  unfold checkIsaProfileMaskSpec avx2Eligible
  dsimp only
  rw [availMask64_as_pack9, pack9_and_avx2_iff]
  constructor
  · intro h
    cases hc : (bit32 l1 27 && bit32 l1 28 && bit32 l7 5 && ((xcr0 &&& 0x6#32) == 0x6#32))
    · rw [hc] at h; simp at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  · rintro ⟨h0, h1, h2, h7⟩
    have hb7 : ((xcr0 &&& 0x6#32) == 0x6#32) = true := beq_iff_eq.mpr h7
    simp [h0, h1, h2, hb7]

private theorem check_spec_avx512_eq_one_iff (l1 l7 xcr0 : BitVec 32) :
    checkIsaProfileMaskSpec PROFILE_AVX512 l1 l7 xcr0 = 1#64 ↔ avx512Eligible l1 l7 xcr0 := by
  unfold checkIsaProfileMaskSpec avx512Eligible
  dsimp only
  rw [availMask64_as_pack9, pack9_and_avx512_iff]
  constructor
  · intro h
    cases hc : (bit32 l1 27 && bit32 l1 28 && bit32 l7 5 && bit32 l7 3 &&
                bit32 l7 8 && bit32 l7 16 && bit32 l7 30 &&
                ((xcr0 &&& 0x6#32) == 0x6#32) && ((xcr0 &&& 0xe6#32) == 0xe6#32))
    · rw [hc] at h; simp at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.2,
             hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.2⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩
    have h7 : (xcr0 &&& 0x6#32) = 0x6#32 := xcr0_zmm_implies_ymm xcr0 h8
    have hb7 : ((xcr0 &&& 0x6#32) == 0x6#32) = true := beq_iff_eq.mpr h7
    have hb8 : ((xcr0 &&& 0xe6#32) == 0xe6#32) = true := beq_iff_eq.mpr h8
    simp [h0, h1, h2, h3, h4, h5, h6, hb7, hb8]

/-- **Theorem 2 (`check_env_baseline_sound`)**:
For `PROFILE_BASELINE = 0`, `noble_check_env_x86` ALWAYS returns `1#64` on ANY x86_64 hardware
environment (even `maxBasicLeaf = 0`, `OSXSAVE = 0`) and preserves all System V callee-saved registers. -/
theorem check_env_baseline_sound
    (hw : CpuHwEnv)
    (rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    let init := initCheckEnvState PROFILE_BASELINE 0#64 0#64 0#64
      rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ post : CheckEnvState,
      execCheckEnvBytes nobleCheckEnvBytes hw 96 init = some post ∧
      post.rax = 1#64 ∧
      sysvCalleeSavedPreserved init post retAddr := by
  intro init
  rcases noble_check_env_exec_sound hw PROFILE_BASELINE rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
    ⟨post, hex, hrax, _, hsysv⟩
  refine ⟨post, hex, ?_, hsysv⟩
  rw [hrax]
  unfold checkIsaProfileMaskSpec PROFILE_BASELINE
  simp

/-- **Theorem 3 (`check_env_avx2_sound`)**:
Live 225-byte `nobleCheckEnvBytes` with `req = PROFILE_AVX2`:
- halts cleanly in `<= 96` steps without faulting,
- preserves ALL System V AMD64 callee-saved registers (`rbx` across `cpuid`!, `rbp`, `r12..r15`), `rsp`, and `retPc`,
- returns `post.rax = 1#64` **if and only if**
  `OSXSAVE = 1 ∧ AVX = 1 ∧ AVX2 = 1 ∧ (XCR0 & 0x6 == 0x6)`. -/
theorem check_env_avx2_sound
    (hw : CpuHwEnv)
    (rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    let init := initCheckEnvState PROFILE_AVX2 0#64 0#64 0#64
      rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ post : CheckEnvState,
      execCheckEnvBytes nobleCheckEnvBytes hw 96 init = some post ∧
      sysvCalleeSavedPreserved init post retAddr ∧
      (post.rax = 1#64 ↔
        bit32 hw.leaf1Ecx 27 = true ∧
        bit32 hw.leaf1Ecx 28 = true ∧
        bit32 hw.leaf7Ebx 5 = true ∧
        (hw.xcr0Lo &&& 0x6#32) = 0x6#32) := by
  intro init
  rcases noble_check_env_exec_sound hw PROFILE_AVX2 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
    ⟨post, hex, hrax, _, hsysv⟩
  refine ⟨post, hex, hsysv, ?_⟩
  rw [hrax, check_spec_avx2_eq_one_iff]
  unfold avx2Eligible CpuHwEnv.effectiveXcr0Lo CpuHwEnv.hasOsxsave
  constructor
  · rintro ⟨h0, h1, h2, h7⟩
    rw [h0] at h7; simp only [↓reduceIte] at h7
    exact ⟨h0, h1, h2, h7⟩
  · rintro ⟨h0, h1, h2, h7⟩
    refine ⟨h0, h1, h2, ?_⟩
    rw [h0]; simp only [↓reduceIte]; exact h7

/-- **Theorem 4 (`check_env_avx512_sound`)**:
Live 225-byte `nobleCheckEnvBytes` with `req = PROFILE_AVX512`:
- halts cleanly in `<= 96` steps without faulting,
- preserves ALL System V AMD64 callee-saved registers (`rbx` across `cpuid`!, `rbp`, `r12..r15`), `rsp`, and `retPc`,
- returns `post.rax = 1#64` **if and only if**
  `OSXSAVE = 1 ∧ AVX = 1 ∧ AVX2 = 1 ∧ BMI1 = 1 ∧ BMI2 = 1 ∧ AVX512F = 1 ∧ AVX512BW = 1 ∧ (XCR0 & 0xe6 == 0xe6)`. -/
theorem check_env_avx512_sound
    (hw : CpuHwEnv)
    (rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    let init := initCheckEnvState PROFILE_AVX512 0#64 0#64 0#64
      rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ post : CheckEnvState,
      execCheckEnvBytes nobleCheckEnvBytes hw 96 init = some post ∧
      sysvCalleeSavedPreserved init post retAddr ∧
      (post.rax = 1#64 ↔
        bit32 hw.leaf1Ecx 27 = true ∧
        bit32 hw.leaf1Ecx 28 = true ∧
        bit32 hw.leaf7Ebx 5 = true ∧
        bit32 hw.leaf7Ebx 3 = true ∧
        bit32 hw.leaf7Ebx 8 = true ∧
        bit32 hw.leaf7Ebx 16 = true ∧
        bit32 hw.leaf7Ebx 30 = true ∧
        (hw.xcr0Lo &&& 0xe6#32) = 0xe6#32) := by
  intro init
  rcases noble_check_env_exec_sound hw PROFILE_AVX512 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
    ⟨post, hex, hrax, _, hsysv⟩
  refine ⟨post, hex, hsysv, ?_⟩
  rw [hrax, check_spec_avx512_eq_one_iff]
  unfold avx512Eligible CpuHwEnv.effectiveXcr0Lo CpuHwEnv.hasOsxsave
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩
    rw [h0] at h8; simp only [↓reduceIte] at h8
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩
    refine ⟨h0, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [h0]; simp only [↓reduceIte]; exact h8

/-- **Theorem 5 (`check_env_fail_closed_when_xcr0_disabled`)**:
Fail-closed OS-state guard:
- If YMM OS state is disabled (`(XCR0 & 0x6) ≠ 0x6`), then `noble_check_env_x86` MUST return `0#64`
  for BOTH `PROFILE_AVX2` and `PROFILE_AVX512` — even if `CPUID` advertises every AVX2/AVX-512 bit!
- If ZMM/opmask OS state is disabled (`(XCR0 & 0xe6) ≠ 0xe6`), then `noble_check_env_x86` MUST return
  `0#64` for `PROFILE_AVX512` — even if `CPUID` advertises all AVX-512 bits! -/
theorem check_env_fail_closed_when_xcr0_disabled
    (hw : CpuHwEnv)
    (rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    ((hw.xcr0Lo &&& 0x6#32) ≠ 0x6#32 →
      (∃ pAvx2 : CheckEnvState,
        execCheckEnvBytes nobleCheckEnvBytes hw 96
          (initCheckEnvState PROFILE_AVX2 0#64 0#64 0#64
            rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack) = some pAvx2 ∧
        pAvx2.rax = 0#64) ∧
      (∃ p512 : CheckEnvState,
        execCheckEnvBytes nobleCheckEnvBytes hw 96
          (initCheckEnvState PROFILE_AVX512 0#64 0#64 0#64
            rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack) = some p512 ∧
        p512.rax = 0#64)) ∧
    ((hw.xcr0Lo &&& 0xe6#32) ≠ 0xe6#32 →
      ∃ p512 : CheckEnvState,
        execCheckEnvBytes nobleCheckEnvBytes hw 96
          (initCheckEnvState PROFILE_AVX512 0#64 0#64 0#64
            rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack) = some p512 ∧
        p512.rax = 0#64) := by
  have h512Fail : (hw.xcr0Lo &&& 0xe6#32) ≠ 0xe6#32 →
      ∃ p512 : CheckEnvState,
        execCheckEnvBytes nobleCheckEnvBytes hw 96
          (initCheckEnvState PROFILE_AVX512 0#64 0#64 0#64
            rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack) = some p512 ∧
        p512.rax = 0#64 := by
    intro hne
    rcases noble_check_env_exec_sound hw PROFILE_AVX512 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
      ⟨p512, hex, hrax, _, _⟩
    refine ⟨p512, hex, ?_⟩
    rw [hrax]
    unfold checkIsaProfileMaskSpec
    dsimp only
    cases hc : ((BitVec.zeroExtend 64 (availMask32 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo) &&& PROFILE_AVX512) == PROFILE_AVX512)
    · rfl
    · exfalso
      have hone : checkIsaProfileMaskSpec PROFILE_AVX512 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo = 1#64 := by
        unfold checkIsaProfileMaskSpec; dsimp only; rw [hc]; rfl
      have helig := (check_spec_avx512_eq_one_iff hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo).mp hone
      rcases helig with ⟨h0, _, _, _, _, _, _, h8⟩
      unfold CpuHwEnv.effectiveXcr0Lo CpuHwEnv.hasOsxsave at h8
      rw [h0] at h8; simp only [↓reduceIte] at h8
      exact hne h8
  refine ⟨?_, h512Fail⟩
  intro hneYmm
  constructor
  · rcases noble_check_env_exec_sound hw PROFILE_AVX2 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
      ⟨pAvx2, hex, hrax, _, _⟩
    refine ⟨pAvx2, hex, ?_⟩
    rw [hrax]
    unfold checkIsaProfileMaskSpec
    dsimp only
    cases hc : ((BitVec.zeroExtend 64 (availMask32 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo) &&& PROFILE_AVX2) == PROFILE_AVX2)
    · rfl
    · exfalso
      have hone : checkIsaProfileMaskSpec PROFILE_AVX2 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo = 1#64 := by
        unfold checkIsaProfileMaskSpec; dsimp only; rw [hc]; rfl
      have helig := (check_spec_avx2_eq_one_iff hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo).mp hone
      rcases helig with ⟨h0, _, _, h7⟩
      unfold CpuHwEnv.effectiveXcr0Lo CpuHwEnv.hasOsxsave at h7
      rw [h0] at h7; simp only [↓reduceIte] at h7
      exact hneYmm h7
  · apply h512Fail
    intro heqZmm
    exact hneYmm (xcr0_zmm_implies_ymm hw.xcr0Lo heqZmm)

/-- **Theorem 6 (`check_env_xgetbv_never_without_osxsave`)**:
Architectural `#UD` safety: whenever `CPUID(1,0).ECX.OSXSAVE[27] == 0` (including CPUs with
`maxBasicLeaf = 0`), `nobleCheckEnvBytes` NEVER executes `xgetbv` (`post.executedXgetbv = false`). -/
theorem check_env_xgetbv_never_without_osxsave
    (hw : CpuHwEnv) (hno : hw.hasOsxsave = false)
    (req rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    let init := initCheckEnvState req 0#64 0#64 0#64
      rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ post : CheckEnvState,
      execCheckEnvBytes nobleCheckEnvBytes hw 96 init = some post ∧
      post.executedXgetbv = false := by
  intro init
  rcases noble_check_env_exec_sound hw req rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
    ⟨post, hex, _, hxget, _⟩
  exact ⟨post, hex, by rw [hxget, hno]⟩

/-- **Theorem 7 (`check_env_unknown_bits_fail_closed`)**:
Any request bitmask setting an unknown/reserved capability bit (`req.toNat ≥ 512`) fails closed
and returns `0#64` on EVERY hardware environment. -/
theorem check_env_unknown_bits_fail_closed
    (hw : CpuHwEnv) (req : BitVec 64) (hunk : req.toNat ≥ 512)
    (rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    let init := initCheckEnvState req 0#64 0#64 0#64
      rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ post : CheckEnvState,
      execCheckEnvBytes nobleCheckEnvBytes hw 96 init = some post ∧
      post.rax = 0#64 := by
  intro init
  rcases noble_check_env_exec_sound hw req rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
    ⟨post, hex, hrax, _, _⟩
  refine ⟨post, hex, ?_⟩
  rw [hrax]
  unfold checkIsaProfileMaskSpec
  dsimp only
  have hlt : (BitVec.zeroExtend 64 (availMask32 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo)).toNat < 512 :=
    availMask32_lt_512 _ _ _
  have hne : (BitVec.zeroExtend 64 (availMask32 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo) &&& req) ≠ req := by
    intro heq
    have hle : (BitVec.zeroExtend 64 (availMask32 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo) &&& req).toNat ≤
        (BitVec.zeroExtend 64 (availMask32 hw.leaf1Ecx hw.leaf7Ebx hw.effectiveXcr0Lo)).toNat := by
      rw [BitVec.toNat_and]
      exact Nat.and_le_left
    rw [heq] at hle
    omega
  rw [beq_false_of_ne hne]
  rfl

/-- **Theorem 8 (`check_env_establishes_InstallOK`)**:
Direct PCC bridge from verified boot/ISA guard to `InstallOK`:
For ANY `profile : IsaProfile` (`baseline_x86_64`, `avx2_ymm_xcr0`, `avx512_zmm_xcr0`) and ANY
hardware environment `hw`, if `nobleCheckEnvBytes` executes and returns `post.rax = 1#64`, then
`InstallOK hw profile` holds (establishing the exact hardware eligibility precondition required to
install `k1_base_scalar` / `k1_avx2_lut` / `resp_index_lf_avx512` / `bytes_eq_avx512`!). -/
theorem check_env_establishes_InstallOK
    (hw : CpuHwEnv) (profile : IsaProfile)
    (rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64)
    (post : CheckEnvState)
    (hex : execCheckEnvBytes nobleCheckEnvBytes hw 96
      (initCheckEnvState (isaProfileMask profile) 0#64 0#64 0#64
        rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack) = some post)
    (hok : post.rax = 1#64) :
    InstallOK hw profile := by
  cases profile with
  | baseline_x86_64 => trivial
  | avx2_ymm_xcr0 =>
      simp only [isaProfileMask] at hex
      rcases check_env_avx2_sound hw rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
        ⟨p', hex', _, hiff⟩
      rw [hex] at hex'
      injection hex' with hpeq; subst hpeq
      rcases hiff.mp hok with ⟨h0, h1, h2, h7⟩
      have hge7 : hw.maxBasicLeaf.toNat ≥ 7 := by
        by_cases hlt7 : hw.maxBasicLeaf.toNat < 7
        · exfalso
          unfold CpuHwEnv.leaf7Ebx at h2
          simp only [hlt7, ↓reduceIte, bit32_zero_false] at h2
          cases h2
        · omega
      exact ⟨hge7, h0, h1, h2, h7⟩
  | avx512_zmm_xcr0 =>
      simp only [isaProfileMask] at hex
      rcases check_env_avx512_sound hw rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
        ⟨p', hex', _, hiff⟩
      rw [hex] at hex'
      injection hex' with hpeq; subst hpeq
      rcases hiff.mp hok with ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩
      have hge7 : hw.maxBasicLeaf.toNat ≥ 7 := by
        by_cases hlt7 : hw.maxBasicLeaf.toNat < 7
        · exfalso
          unfold CpuHwEnv.leaf7Ebx at h2
          simp only [hlt7, ↓reduceIte, bit32_zero_false] at h2
          cases h2
        · omega
      exact ⟨hge7, h0, h1, h2, h3, h4, h5, h6, h8⟩

/-- **Theorem 9 (`check_env_install_ok_iff`)**:
Complete bi-implication: `nobleCheckEnvBytes` returns `1#64` iff `InstallOK hw profile` holds,
AND preserves all System V AMD64 callee-saved registers. -/
theorem check_env_install_ok_iff
    (hw : CpuHwEnv) (profile : IsaProfile)
    (rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr : BitVec 64)
    (baseStack : BitVec 64 → BitVec 64) :
    let init := initCheckEnvState (isaProfileMask profile) 0#64 0#64 0#64
      rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack
    ∃ post : CheckEnvState,
      execCheckEnvBytes nobleCheckEnvBytes hw 96 init = some post ∧
      sysvCalleeSavedPreserved init post retAddr ∧
      (post.rax = 1#64 ↔ InstallOK hw profile) := by
  intro init
  cases profile with
  | baseline_x86_64 =>
      rcases check_env_baseline_sound hw rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
        ⟨post, hex, hrax, hsysv⟩
      exact ⟨post, hex, hsysv, ⟨fun _ => trivial, fun _ => hrax⟩⟩
  | avx2_ymm_xcr0 =>
      rcases check_env_avx2_sound hw rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
        ⟨post, hex, hsysv, hiff⟩
      refine ⟨post, hex, hsysv, ?_⟩
      constructor
      · intro hok
        exact check_env_establishes_InstallOK hw .avx2_ymm_xcr0
          rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack post hex hok
      · rintro ⟨_, h0, h1, h2, h7⟩
        exact hiff.mpr ⟨h0, h1, h2, h7⟩
  | avx512_zmm_xcr0 =>
      rcases check_env_avx512_sound hw rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack with
        ⟨post, hex, hsysv, hiff⟩
      refine ⟨post, hex, hsysv, ?_⟩
      constructor
      · intro hok
        exact check_env_establishes_InstallOK hw .avx512_zmm_xcr0
          rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rsp0 retAddr baseStack post hex hok
      · rintro ⟨_, h0, h1, h2, h3, h4, h5, h6, h8⟩
        exact hiff.mpr ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩

/-! ============================================================================
    SECTION 9: Fail-Closed Negative Controls (Buggy Boot Guards Refuted!)
    ============================================================================ -/

/-- Synthetic adversarial hardware: CPUID advertises full AVX-512 + AVX2 + OSXSAVE,
but OS left `XCR0 = 0x2` (SSE-only — YMM and ZMM states disabled!). -/
def sseOnlyXcr0Hw : CpuHwEnv where
  cpuid := fun leaf _ =>
    if leaf == 0#32 then { eax := 0x10#32, ebx := 0x68747541#32, ecx := 0#32, edx := 0#32 }
    else if leaf == 1#32 then { eax := 0#32, ebx := 0#32, ecx := 0x18000000#32, edx := 0#32 }
    else if leaf == 7#32 then { eax := 0#32, ebx := 0x40010128#32, ecx := 0#32, edx := 0#32 }
    else { eax := 0#32, ebx := 0#32, ecx := 0#32, edx := 0#32 }
  xcr0Lo := 0x2#32
  xcr0Hi := 0x0#32

/-- Synthetic legacy hardware: `OSXSAVE = 0` (`CPUID(1,0).ECX = 0`), so `xgetbv` raises `#UD`! -/
def noOsxsaveHw : CpuHwEnv where
  cpuid := fun leaf _ =>
    if leaf == 0#32 then { eax := 0x07#32, ebx := 0x68747541#32, ecx := 0#32, edx := 0#32 }
    else { eax := 0#32, ebx := 0#32, ecx := 0#32, edx := 0#32 }
  xcr0Lo := 0x0#32
  xcr0Hi := 0x0#32

/-- Buggy guard #1: ignores `XCR0` completely (returns `1` based on CPUID only). -/
def buggyNoXcr0CheckBytes : List UInt8 := [
  0xb8, 0x01, 0x00, 0x00, 0x00,  -- movl $1, %eax
  0xc3                            -- retq
]

private theorem dec_buggy1 : decodeProgram buggyNoXcr0CheckBytes =
    some [⟨0, 5, .movImm32Eax 1#32⟩, ⟨5, 1, .ret⟩] := by decide

/-- **Negative Control 1 (`neg_buggy_no_xcr0_check_refuted`)**:
A guard that returns `1` without checking `XCR0` is mathematically refuted because on
`sseOnlyXcr0Hw` (where CPUID advertises AVX2/AVX-512 but `XCR0 = 0x2`), `InstallOK` is FALSE! -/
theorem neg_buggy_no_xcr0_check_refuted :
    ¬ (∀ hw : CpuHwEnv, ∀ post : CheckEnvState,
        execCheckEnvBytes buggyNoXcr0CheckBytes hw 10
          (initCheckEnvState PROFILE_AVX2 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0x7FFF0008#64 0x400000#64 (fun _ => 0#64)) = some post →
        post.rax = 1#64 → InstallOK hw .avx2_ymm_xcr0) := by
  intro hall
  have hex : ∃ post : CheckEnvState,
      execCheckEnvBytes buggyNoXcr0CheckBytes sseOnlyXcr0Hw 10
        (initCheckEnvState PROFILE_AVX2 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0x7FFF0008#64 0x400000#64 (fun _ => 0#64)) = some post ∧
      post.rax = 1#64 := by
    unfold execCheckEnvBytes
    rw [dec_buggy1]
    simp only [execProg, stepProg, lookupInst, stepInst, initCheckEnvState,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  rcases hex with ⟨post, hrun, hrax⟩
  have hok := hall sseOnlyXcr0Hw post hrun hrax
  rcases hok with ⟨_, _, _, _, hxcr⟩
  have hne : (sseOnlyXcr0Hw.xcr0Lo &&& 0x6#32) ≠ 0x6#32 := by decide
  exact hne hxcr

/-- Buggy guard #2: executes `cpuid` WITHOUT saving/restoring callee-saved `rbx`! -/
def buggyRbxClobberBytes : List UInt8 := [
  0x31, 0xc0,  -- xorl %eax, %eax
  0x31, 0xc9,  -- xorl %ecx, %ecx
  0x0f, 0xa2,  -- cpuid  (clobbers rbx with "Auth" = 0x68747541!)
  0x31, 0xc0,  -- xorl %eax, %eax
  0xc3         -- retq
]

private theorem dec_buggy2 : decodeProgram buggyRbxClobberBytes =
    some [⟨0, 2, .xor32Self .eax⟩, ⟨2, 2, .xor32Self .ecx⟩, ⟨4, 2, .cpuid⟩,
          ⟨6, 2, .xor32Self .eax⟩, ⟨8, 1, .ret⟩] := by decide

/-- **Negative Control 2 (`neg_buggy_rbx_clobber_refuted`)**:
Omitting `pushq %rbx` / `popq %rbx` around `cpuid` violates System V AMD64 callee-saved
register preservation (`rbx` is overwritten with `0x68747541` != `0x1122334455667788`)! -/
theorem neg_buggy_rbx_clobber_refuted :
    ¬ (∀ hw : CpuHwEnv, ∀ rbx0 : BitVec 64,
        let init := initCheckEnvState PROFILE_AVX2 0#64 0#64 0#64
          rbx0 0#64 0#64 0#64 0#64 0#64 0x7FFF0008#64 0x400000#64 (fun _ => 0#64)
        ∃ post : CheckEnvState,
          execCheckEnvBytes buggyRbxClobberBytes hw 10 init = some post ∧
          sysvCalleeSavedPreserved init post 0x400000#64) := by
  intro hall
  rcases hall sseOnlyXcr0Hw 0x1122334455667788#64 with ⟨post, hex, hsysv⟩
  have hrun : ∃ p' : CheckEnvState,
      execCheckEnvBytes buggyRbxClobberBytes sseOnlyXcr0Hw 10
        (initCheckEnvState PROFILE_AVX2 0#64 0#64 0#64
          0x1122334455667788#64 0#64 0#64 0#64 0#64 0#64 0x7FFF0008#64 0x400000#64 (fun _ => 0#64)) = some p' ∧
      p'.rbx = 0x68747541#64 := by
    unfold execCheckEnvBytes
    rw [dec_buggy2]
    simp only [execProg, stepProg, lookupInst, stepInst, writeReg32,
      initCheckEnvState, sseOnlyXcr0Hw, trunc32_zeroExtend64,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  rcases hrun with ⟨p', hex', hrbx'⟩
  rw [hex'] at hex
  injection hex with hpeq; subst hpeq
  have hrbx := hsysv.2.1
  dsimp only [initCheckEnvState] at hrbx
  rw [hrbx'] at hrbx
  have hne : (0x68747541#64 : BitVec 64) ≠ 0x1122334455667788#64 := by decide
  exact hne hrbx

/-- Buggy guard #3: executes `xgetbv` WITHOUT checking `OSXSAVE` first! -/
def buggyUnguardedXgetbvBytes : List UInt8 := [
  0x31, 0xc9,        -- xorl %ecx, %ecx
  0x0f, 0x01, 0xd0,  -- xgetbv  (#UD when OSXSAVE = 0!)
  0xc3               -- retq
]

private theorem dec_buggy3 : decodeProgram buggyUnguardedXgetbvBytes =
    some [⟨0, 2, .xor32Self .ecx⟩, ⟨2, 3, .xgetbv⟩, ⟨5, 1, .ret⟩] := by decide

/-- **Negative Control 3 (`neg_buggy_unguarded_xgetbv_ud_refuted`)**:
Executing `xgetbv` without guarding on `CPUID.1:ECX.OSXSAVE[27]` faults (`none`, modeling `#UD`)
on `noOsxsaveHw`! -/
theorem neg_buggy_unguarded_xgetbv_ud_refuted :
    execCheckEnvBytes buggyUnguardedXgetbvBytes noOsxsaveHw 10
      (initCheckEnvState PROFILE_AVX2 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0x7FFF0008#64 0x400000#64 (fun _ => 0#64)) = none := by
  unfold execCheckEnvBytes
  rw [dec_buggy3]
  have hno : noOsxsaveHw.hasOsxsave = false := by decide
  simp only [execProg, stepProg, lookupInst, stepInst, writeReg32, initCheckEnvState,
    trunc32_zeroExtend64, hno, Bool.and_false, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  rfl

/-! ============================================================================
    SECTION 10: Pure-Kernel Axiom Audit
    ============================================================================ -/

#print axioms nobleCheckIsaProfileMaskBytes_length
#print axioms nobleCheckEnvBytes_length
#print axioms decode_nobleCheckIsaProfileMaskBytes
#print axioms decode_nobleCheckEnvBytes
#print axioms check_isa_profile_mask_sound
#print axioms noble_check_env_exec_sound
#print axioms check_env_baseline_sound
#print axioms check_env_avx2_sound
#print axioms check_env_avx512_sound
#print axioms check_env_fail_closed_when_xcr0_disabled
#print axioms check_env_xgetbv_never_without_osxsave
#print axioms check_env_unknown_bits_fail_closed
#print axioms check_env_establishes_InstallOK
#print axioms check_env_install_ok_iff
#print axioms neg_buggy_no_xcr0_check_refuted
#print axioms neg_buggy_rbx_clobber_refuted
#print axioms neg_buggy_unguarded_xgetbv_ud_refuted

end X86_64CheckEnvSem
